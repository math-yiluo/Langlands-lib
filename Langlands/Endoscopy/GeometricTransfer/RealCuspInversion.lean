import Langlands.Endoscopy.GeometricTransfer.RealCuspExtension
import Langlands.Endoscopy.SimultaneousTransfer.FiniteBlock
import Langlands.Endoscopy.SimultaneousTransfer.FilteredInjectivity
import Langlands.Endoscopy.SimultaneousTransfer.FilteredCuspidal
import Langlands.Endoscopy.SimultaneousTransfer.FilteredImage
import Langlands.Endoscopy.SimultaneousTransfer.ProjectionInjective

/-! # Elliptic inversion on real cuspidal families -/

noncomputable section
open Filter Set
open scoped Topology ContDiff
namespace Langlands.Endoscopy.GeometricTransfer.RealCusp

open SimultaneousTransfer RealRoot

universe u v w t
variable (D : Diagram.{u,v,w}) (m : D.Rows)

/-- Regular elliptic coordinates, with one finite inversion matrix for each
 fibre. The weight transports evaluation from a representative to the given
 point of the disjoint union of regular elliptic tori. -/
structure Coordinates where
  Fibre : Type t
  I : Fibre → Type t
  J : Fibre → Type t
  [fi : ∀ a, Fintype (I a)]
  [fj : ∀ a, Fintype (J a)]
  matrix : ∀ a, FiniteBlock (I a) (J a)
  row : ∀ a, J a → D.Regular m
  P : Type t
  orbit : P → D.source.Index
  loc : P → Σ a, I a
  weight : P → ℂˣ
  rep : (Σ a, I a) → P
  loc_rep : ∀ i, loc (rep i) = i
  weight_rep : ∀ i, weight (rep i) = 1
  relate : P → P → ℂˣ → Prop
  transport : ∀ p q a, relate p q a → loc q = loc p ∧ weight q = a * weight p

attribute [instance] Coordinates.fi Coordinates.fj

variable {D m}
namespace Coordinates
variable (C : Coordinates.{u,v,w,t} D m)

def values (y : D.Elliptic) (a : C.Fibre) (j : C.J a) : ℂ := D.regularEval m (C.row a j) y

def column (x : D.source.Q) (a : C.Fibre) (i : C.I a) : ℂ :=
  D.source.eval (C.orbit (C.rep ⟨a, i⟩)) x

def recover (y : D.Elliptic) (i : Σ a, C.I a) : ℂ :=
  (C.matrix i.1).backward (C.values y i.1) i.2

/-- The inverse elliptic sum at a regular point. -/
def inverse (y : D.Elliptic) (p : C.P) : ℂ := (C.weight p : ℂ) * C.recover y (C.loc p)

theorem inverse_rep (y : D.Elliptic) (i : Σ a, C.I a) : C.inverse y (C.rep i) = C.recover y i := by
  rw [inverse, C.weight_rep, C.loc_rep, Units.val_one, one_mul]

def Covariant (φ : C.P → ℂ) : Prop := ∀ p q a, C.relate p q a → φ q = (a : ℂ) * φ p

theorem inverse_covariant (y : D.Elliptic) : C.Covariant (C.inverse y) := by
  intro p q a h
  obtain ⟨hl, hw⟩ := C.transport _ _ _ h
  rw [inverse, inverse, hl, hw, Units.val_mul, mul_assoc]

/-- Compactness of support is evaluated in the ambient torus spaces, which
 include the singular points. -/
structure Tori where
  X : Type t
  Y : Type t
  [tx : TopologicalSpace X]
  [ty : TopologicalSpace Y]
  source : C.P → X
  target : ∀ a, C.J a → Y
  proper : ∀ K : Set Y, IsCompact K → ∃ U : Set X, IsCompact U ∧ ∀ p : C.P,
    ∀ j : C.J (C.loc p).1, target (C.loc p).1 j ∈ K → source p ∈ U

attribute [instance] Tori.tx Tori.ty

namespace Tori
variable {C} (B : C.Tori)

def Bounded (φ : C.P → ℂ) : Prop := ∃ U : Set B.X, IsCompact U ∧ ∀ p, φ p ≠ 0 → B.source p ∈ U

def StableBounded (y : D.Elliptic) : Prop := ∃ K : Set B.Y, IsCompact K ∧
  ∀ a j, C.values y a j ≠ 0 → B.target a j ∈ K

theorem inverse_bounded {y : D.Elliptic} (hy : B.StableBounded y) : B.Bounded (C.inverse y) := by
  obtain ⟨K, hk, hy⟩ := hy
  obtain ⟨U, hu, hb⟩ := B.proper K hk
  refine ⟨U, hu, ?_⟩
  intro p hp
  by_contra he
  apply hp
  unfold inverse recover FiniteBlock.backward
  have hzero (j : C.J (C.loc p).1) : C.values y (C.loc p).1 j = 0 := by
    by_contra hj
    exact he (hb p j (hy _ _ hj))
  simp only [hzero, mul_zero, Finset.sum_const_zero]

end Tori

/-- Exponential coordinates around one semisimple point, including a
 local enumeration of all lifts of each regular point. -/
structure Patch where
  E : Type t
  [norm : NormedAddCommGroup E]
  [space : NormedSpace ℝ E]
  R : Set E
  point : R → C.P
  sign : E → ℂ
  count : ℕ
  branch : Fin count → Branch.{t,t} E
  chart : ∀ k, (branch k).Chart R sign
  constant : ℂ
  stable : ∀ k, D.Elliptic → (branch k).Target → ℂ
  enumerate : ∀ᶠ x in 𝓝 (0 : E), ∀ hx : x ∈ R,
    let p := point ⟨x, hx⟩
    let a := (C.loc p).1
    ∃ σ : C.J a ≃ Fin count, ∀ j,
      (C.weight p : ℂ) * (C.matrix a).inverseCoeff (C.loc p).2 j =
        constant * ((branch (σ j)).factor x)⁻¹ ∧
      ∀ y ∈ D.cuspidalTarget, C.values y a j = stable (σ j) y ((branch (σ j)).lift x)

attribute [instance] Patch.norm Patch.space

namespace Patch
variable {C} (P : C.Patch)

def pull (φ : C.P → ℂ) (x : P.E) : ℂ := by
  classical
  exact if h : x ∈ P.R then φ (P.point ⟨x, h⟩) else 0

def Regular (φ : C.P → ℂ) : Prop := SmoothAlong P.R (fun x => P.sign x * P.pull φ x)

def StableRegular (y : D.Elliptic) : Prop := ∀ k, SmoothAlong (P.branch k).targetRegular
  (fun t => (P.branch k).targetSign t * P.stable k y t)

theorem formula {y : D.Elliptic} (hy : y ∈ D.cuspidalTarget) :
    ∀ᶠ x in 𝓝 (0 : P.E), x ∈ P.R → P.pull (C.inverse y) x =
      inverseSum P.branch P.constant (fun k => P.stable k y) x := by
  classical
  filter_upwards [P.enumerate] with x h hx
  obtain ⟨σ, he⟩ := h hx
  let p := P.point ⟨x, hx⟩
  rw [pull, dite_eq_left hx, inverse, recover, FiniteBlock.backward, inverseSum,
    Finset.mul_sum, Finset.mul_sum]
  refine Fintype.sum_equiv σ _ _ ?_
  intro j
  rw [← mul_assoc, (he j).1, (he j).2 y hy, mul_assoc]

theorem inverse_regular {y : D.Elliptic} (hy : y ∈ D.cuspidalTarget) (hs : P.StableRegular y) :
    P.Regular (C.inverse y) :=
  smooth_inverseSum P.branch P.constant P.chart (fun k => P.stable k y) hs (P.formula hy)

end Patch

/-- The source range criterion on the elliptic tori and the necessary
 conditions on stable functions, before inversion. -/
structure Descent (B : C.Tori) (patches : Set C.Patch) : Prop where
  stableSupport : ∀ y ∈ D.cuspidalTarget, B.StableBounded y
  stableRegular : ∀ y ∈ D.cuspidalTarget, ∀ P ∈ patches, P.StableRegular y
  source : ∀ φ, B.Bounded φ → C.Covariant φ → (∀ P ∈ patches, P.Regular φ) →
    ∃ x ∈ D.cuspidal, ∀ p, D.source.eval (C.orbit p) x = φ p
  sourceDetect : ∀ x ∈ D.cuspidal, (∀ p, D.source.eval (C.orbit p) x = 0) → x = 0
  sourceTransport : ∀ x ∈ D.cuspidal, ∀ p,
    D.source.eval (C.orbit p) x = (C.weight p : ℂ) * C.column x (C.loc p).1 (C.loc p).2
  targetDetect : ∀ y ∈ D.cuspidalTarget, ∀ z ∈ D.cuspidalTarget, C.values y = C.values z → y = z

/-- The forward transfer formula restricted to elliptic rows on cuspidal tests. -/
def Rows : Prop := ∀ f, D.source.classOf f ∈ D.cuspidal → ∀ a j,
  D.regularRow m (C.row a j) f = (C.matrix a).forward (C.column (D.source.classOf f) a) j

variable {C} {B : C.Tori} {patches : Set C.Patch} (h : C.Descent B patches)
    (hr : C.Rows) {T : D.source.Q →ₗ[ℂ] D.Elliptic} (ht : D.Transfers m T)

include hr ht in
theorem forward {x : D.source.Q} (hx : x ∈ D.cuspidal) (a : C.Fibre) :
    C.values (T x) a = (C.matrix a).forward (C.column x a) := by
  obtain ⟨f, rfl⟩ := D.source.kernel.mkQ_surjective x
  funext j
  exact (ht (C.row a j).1 f (C.row a j).2).trans (hr f hx a j)

include h hr ht in
theorem detect (x : D.source.Q) (hx : x ∈ D.cuspidal) (hz : T x = 0) : x = 0 := by
  apply h.sourceDetect x hx
  intro p
  have he (a : C.Fibre) : (C.matrix a).forward (C.column x a) = 0 := by
    rw [← forward hr ht hx a, hz]
    funext j
    exact map_zero _
  have hc (a : C.Fibre) : C.column x a = 0 :=
    (C.matrix a).left.injective ((he a).trans (map_zero _).symm)
  rw [h.sourceTransport x hx p, hc]
  exact mul_zero _

include h hr ht in
theorem lift (hc : ∀ x ∈ D.cuspidal, T x ∈ D.cuspidalTarget) :
    D.cuspidalTarget ≤ D.cuspidal.map T := by
  intro y hy
  obtain ⟨x, hx, he⟩ := h.source (C.inverse y) (B.inverse_bounded (h.stableSupport y hy))
    (C.inverse_covariant y) (fun P hP => P.inverse_regular hy (h.stableRegular y hy P hP))
  refine ⟨x, hx, h.targetDetect _ (hc x hx) _ hy ?_⟩
  funext a
  have eq : C.column x a = (C.matrix a).backward (C.values y a) := by
    funext i
    exact (he _).trans (C.inverse_rep y ⟨a, i⟩)
  rw [forward hr ht hx a, eq]
  exact (C.matrix a).equiv.apply_symm_apply _

variable {L : Layers D} {U : D.source.Q →ₗ[ℂ] D.Extended} (comp : L.Comparison T U)

include comp in
theorem maps_cuspidal (x : D.source.Q) (hx : x ∈ D.cuspidal) : T x ∈ D.cuspidalTarget := by
  rw [← comp.top x]
  apply L.forgetLevis_mem_cuspidalTarget (comp.mem_simultaneous x)
  intro p i hi _
  have hp : D.constant p x = 0 := LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hx p)
  rw [comp.levi x p i hi, hp, map_zero]

include h hr ht comp in
theorem image (covered : D.Covered) (hs : L.SourceGrading) (hl : L.TargetLeading)
    (hp : L.ProperDetection) (hq : L.ProperLifting) :
    Function.Injective D.projection ∧ D.Image T := by
  have hc := lift h hr ht (maps_cuspidal comp)
  exact ⟨projectionInjective D covered,
    filteredInjectivity D L covered hs hp T U comp (detect h hr ht),
    filteredImage D L hs hl hq T U comp hc,
    filteredCuspidal D L T U comp hc⟩

end Coordinates
end Langlands.Endoscopy.GeometricTransfer.RealCusp
