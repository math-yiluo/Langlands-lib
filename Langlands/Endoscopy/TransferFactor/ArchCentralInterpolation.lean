import Langlands.Endoscopy.TransferFactor.ArchCentralConorm
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Simultaneous interpolation at rational conorms -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj ContDiff Manifold Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.TransferFactor.ArchCentral

section Interpolation
variable {X Y R : Type*} {E : X → R → ℂ} {d : X → ℂ}

/-- A common finite linear combination of rows recovers the distribution on
any given finite list of tests. -/
def Interpolates (E : X → R → ℂ) (d : X → ℂ) : Prop :=
  ∀ s : Finset X, ∃ c : R →₀ ℂ, ∀ x ∈ s, Finsupp.linearCombination ℂ (E x) c = d x

namespace Interpolates

theorem precomp (h : Interpolates E d) (f : Y → X) :
    Interpolates (E ∘ f) (d ∘ f) := by
  classical
  intro s
  obtain ⟨c, hc⟩ := h (s.image f)
  exact ⟨c, fun y hy => hc _ (Finset.mem_image_of_mem f hy)⟩

theorem eq (h : Interpolates E d) {x y : X} (he : E x = E y) : d x = d y := by
  classical
  obtain ⟨c, hc⟩ := h {x,y}
  rw [← hc x (by simp), ← hc y (by simp), he]

/-- A common limiting expansion implies exact finite interpolation. Only
the restriction to finitely many samples needs to have closed range. -/
theorem of_tendsto {B : Type*} {l : Filter B} [NeBot l] (c : B → R →₀ ℂ)
    (h : ∀ x, Tendsto (fun b => Finsupp.linearCombination ℂ (E x) (c b)) l (𝓝 (d x))) :
    Interpolates E d := by
  intro s
  let L : (R →₀ ℂ) →ₗ[ℂ] (s → ℂ) :=
    LinearMap.pi fun x : s => Finsupp.linearCombination ℂ (E x.val)
  have ht : Tendsto (fun b => L (c b)) l (𝓝 (fun x : s => d x.val)) :=
    tendsto_pi_nhds.mpr fun x => h x.val
  have hm := (LinearMap.range L).closed_of_finiteDimensional.mem_of_tendsto ht
    (Eventually.of_forall fun b => LinearMap.mem_range_self L (c b))
  obtain ⟨v, hv⟩ := hm
  exact ⟨v, fun x hx => congrFun hv ⟨x, hx⟩⟩

/-- The interpolating combinations form a net that is eventually exact on
every individual test. -/
theorem eventually_exact (h : Interpolates E d) :
    ∃ c : Finset X → R →₀ ℂ, ∀ x, ∀ᶠ s in atTop,
      Finsupp.linearCombination ℂ (E x) (c s) = d x := by
  classical
  choose c hc using h
  refine ⟨c, fun x => (eventually_ge_atTop ({x} : Finset X)).mono fun s hs => ?_⟩
  exact hc s x (hs (Finset.mem_singleton_self x))

/-- A criterion in terms of the finite linear relations between the rows of
different tests. No vector space structure on the parameter set is needed. -/
theorem iff_relations : Interpolates E d ↔
    ∀ (s : Finset X) (a : s → ℂ), (∀ r, ∑ x : s, a x * E x.val r = 0) →
      ∑ x : s, a x * d x.val = 0 := by
  classical
  constructor
  · intro h s a ha
    obtain ⟨c, hc⟩ := h s
    calc
      _ = ∑ x : s, a x * Finsupp.linearCombination ℂ (E x.val) c :=
        Finset.sum_congr rfl fun x _ => by rw [hc _ x.property]
      _ = 0 := by
        simp only [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun r _ => ?_
        simp_rw [mul_left_comm _ (c r), ← Finset.mul_sum, ha, mul_zero]
  · intro h s
    let L : (R →₀ ℂ) →ₗ[ℂ] (s → ℂ) :=
      LinearMap.pi fun x : s => Finsupp.linearCombination ℂ (E x.val)
    suffices (fun x : s => d x.val) ∈ LinearMap.range L by
      obtain ⟨v, hv⟩ := this
      exact ⟨v, fun x hx => congrFun hv ⟨x, hx⟩⟩
    by_contra hn
    obtain ⟨f, hf, hL⟩ := Submodule.exists_le_ker_of_notMem hn
    let a : s → ℂ := fun x => f (fun y => if x = y then 1 else 0)
    have eval (z : s → ℂ) : f z = ∑ x, a x * z x := by
      rw [LinearMap.pi_apply_eq_sum_univ]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    apply hf
    rw [eval]
    apply h s a
    intro r
    have hz := LinearMap.mem_ker.mp (hL (LinearMap.mem_range_self L (Finsupp.single r 1)))
    rw [eval] at hz
    simpa only [L, LinearMap.pi_apply, Finsupp.linearCombination_single, one_smul] using hz

theorem of_linear (B : (R → ℂ) →ₗ[ℂ] ℂ) (h : ∀ x, B (E x) = d x) :
    Interpolates E d := by
  apply iff_relations.mpr
  intro s a ha
  have hz : ∑ x : s, a x • E x.val = 0 := by
    funext r
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using ha r
  simpa only [map_sum, map_smul, h, smul_eq_mul, map_zero] using congrArg B hz

end Interpolates
end Interpolation

open Langlands.Analysis GroupScheme SimultaneousTransfer Transfer.Archimedean
open GeometricTransfer GeometricTransfer.ArchIntegrals Stabilization.TwistedElliptic
open Global Centralizer GaloisH1 StableIndexCount OrbitalAverage
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

universe u v w
attribute [local instance] Chart.ga Chart.ha Chart.ja Chart.gx Chart.hx Chart.jx
  Chart.gt Chart.ht Chart.jt Chart.vg Chart.vs Chart.wg Chart.ws Chart.gc Chart.gl Chart.jc Chart.jl

namespace Coordinates

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {D : TwistedInnerForm θ L}
  {A : EllipticEndoscopy L} {ha : EndoscopicAutomorphismStatement.{u}}
  {I : Type w} [Fintype I] {K : I → Type v} [∀ i, RCLike (K i)]
  (P : ∀ i, Local (positiveTwistedCentre θ) (K i))

abbrev Sources := ∀ i, ManifoldTestFunction 𝓘(ℝ, (P i).C.V) (rationalPoints (P i).C.G)
abbrev Targets := ∀ i, auxiliaryTests (P i).C.S (P i).C.W
abbrev Rows := ∀ i, (P i).Row

/-- All products of the local transfer sums, using the raw discriminant convention. -/
def sourceRows (f : Sources P) (r : Rows P) : ℂ :=
  ∏ i, transferSum (P i).C.N (P i).C.D (P i).C.b (r i).δ.val (r i).R (f i)

/-- The corresponding products of regular stable orbital integrals. -/
def targetRows (g : Targets P) (r : Rows P) : ℂ :=
  ∏ i, stableOrbitalIntegral (P i).C.S (r i).δ.val (r i).T (g i)

theorem rows_eq {f : Sources P} {g : Targets P}
    (h : ∀ i, Matches (P i).C.N (P i).C.D (P i).C.S (P i).C.b (f i) (g i)) :
    targetRows P g = sourceRows P f := by
  funext r
  exact Finset.prod_congr rfl fun i _ => ((h i).2 (r i).δ).2.2 (r i).R (r i).T

variable {P} {m : A.Measures D ha} (e : Coordinates P m)

/-- For each linked pair, one combination of strong rows evaluates the special
and the stable orbitals on any two finite lists of local test families. -/
def JointInterpolation : Prop :=
  ∀ (U : AdmissibleTriple D) (q : A.M.FPoints D), U.A.Links A D U.point q →
    ∀ r : A.OrbitalData D q, Interpolates
      (Sum.elim (sourceRows P) (targetRows P))
      (Sum.elim (fun f => U.pair.orbital (e.source f)) (fun g => r.orbital (e.target g)))

/-- The stable orbital at every linked conorm respects all finite linear
relations detected by products of the local regular stable rows. -/
def StableInterpolation : Prop :=
  ∀ (U : AdmissibleTriple D) (q : A.M.FPoints D), U.A.Links A D U.point q →
    ∀ r : A.OrbitalData D q,
      Interpolates (targetRows P) (fun g => r.orbital (e.target g))

theorem pureMatching_of_joint (h : e.JointInterpolation) : e.PureMatching := by
  intro f g hfg U q link r
  exact (h U q link r).eq (x := Sum.inr g) (y := Sum.inl f) (rows_eq P hfg)

theorem stable_of_joint (h : e.JointInterpolation) : e.StableInterpolation := by
  intro U q link r
  exact (h U q link r).precomp Sum.inr

/-- Local existence is needed only for the converse. It allows all the
source samples to be replaced by matching targets before interpolation. -/
theorem joint_iff
    (hex : ∀ i (f : ManifoldTestFunction 𝓘(ℝ, (P i).C.V) (rationalPoints (P i).C.G)),
      ∃ g : auxiliaryTests (P i).C.S (P i).C.W,
        Matches (P i).C.N (P i).C.D (P i).C.S (P i).C.b f g) :
    e.JointInterpolation ↔ e.PureMatching ∧ e.StableInterpolation := by
  refine ⟨fun h => ⟨e.pureMatching_of_joint h, e.stable_of_joint h⟩, ?_⟩
  rintro ⟨hp, hs⟩ U q link r
  choose t ht using hex
  let lift : Sources P ⊕ Targets P → Targets P := Sum.elim (fun f i => t i (f i)) id
  have hE : targetRows P ∘ lift = Sum.elim (sourceRows P) (targetRows P) := by
    funext x
    cases x with
    | inl f => exact rows_eq P (f := f) (g := lift (.inl f)) (fun i => ht i (f i))
    | inr _ => rfl
  have hd : (fun g => r.orbital (e.target g)) ∘ lift =
      Sum.elim (fun f => U.pair.orbital (e.source f)) (fun g => r.orbital (e.target g)) := by
    funext x
    cases x with
    | inl f => exact hp f (lift (.inl f)) (fun i => ht i (f i)) U q link r
    | inr _ => rfl
  rw [← hE, ← hd]
  exact (hs U q link r).precomp lift

end Coordinates
end Langlands.Endoscopy.TransferFactor.ArchCentral
