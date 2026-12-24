import Langlands.Stabilization.Geometric.LeviOrbitMeasure
import Langlands.Stabilization.Geometric.Descent.DescendantHeight
import Langlands.Stabilization.Geometric.LeviProductSupport

/-! # Families of orbit integrals at fixed local heights -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.TraceFormula MeasureTheory
open scoped Classical CategoryTheory.MonObj

universe u t s

namespace Langlands.Stabilization.Geometric

open GeometricTests OrbitalLift
attribute [local instance] Component.pointTopology partTopology orbitMeasurableSpace

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {V : Finset (Place F)} {ζ : W.Character}
    {T : GeometricTests ζ V}

namespace OrbitalLift

variable {j : M.Indices V} {x : W.domain V j} (m : QuotientMeasure x)

/-- Pull a height-domain test back to the centralizer quotient at a lift. -/
def pull (T : GeometricTests ζ V) (x : W.domain V j) :
    T.space →ₗ[ℂ] (OrbitSpace x → ℂ) where
  toFun f := twistedOrbitFunction (MonoidHom.id _) x (fun y => f.val ⟨j,y⟩)
  map_add' f g := by funext q; exact Quotient.inductionOn q fun _ => rfl
  map_smul' c f := by funext q; exact Quotient.inductionOn q fun _ => rfl

/-- Tests with an absolutely convergent orbital integral. -/
def convergent (T : GeometricTests ζ V) (m : QuotientMeasure x) : Submodule ℂ T.space where
  carrier := {f | Integrable (pull T x f) m.ν}
  zero_mem' := by simp
  add_mem' {f g} hf hg := by
    change Integrable (pull T x (f + g)) m.ν
    rw [map_add]
    exact Integrable.add hf hg
  smul_mem' c f hf := by
    change Integrable (pull T x (c • f)) m.ν
    rw [map_smul]
    exact Integrable.smul c hf

/-- Integration on its domain of convergence. -/
def integrate (T : GeometricTests ζ V) (m : QuotientMeasure x) :
    convergent T m →ₗ[ℂ] ℂ where
  toFun f := value m f.val
  map_add' f g := by
    change (∫ q, pull T x (f.val + g.val) q ∂m.ν) = _
    rw [map_add]
    exact integral_add f.property g.property
  map_smul' c f := by
    change (∫ q, pull T x (c • f.val) q ∂m.ν) = _
    rw [map_smul]
    exact integral_smul c (pull T x f.val)

/-- An algebraic extension used only on integrable tests. -/
def extendedIntegral (T : GeometricTests ζ V) (m : QuotientMeasure x) : T.space →ₗ[ℂ] ℂ :=
  (integrate T m).exists_extend.choose

theorem extendedIntegral_eq (f : T.space) (hf : Integrable (pull T x f) m.ν) :
    extendedIntegral T m f = value m f :=
  DFunLike.congr_fun (integrate T m).exists_extend.choose_spec ⟨f,hf⟩

end OrbitalLift

/-- Families of local lifts varying independently within fixed local height
fibres modulo the central torus, with quotient measures and normalization ratios. -/
structure HeightOrbits (W : GlobalCentralTorus M) {V : Finset (Place F)} (X : V → Type t) where
  i : M.Index
  base : W.domain V (M.indices V i)
  y : ∀ w : V, X w → M.factorPoints i w.val
  level : ∀ w a, W.quotientHeight i (M.localHeight i w.val (y w a)).toAdd =
    W.quotientHeight i (M.localHeight i w.val (base.val w)).toAdd
  m : ∀ w a, QuotientMeasure (y w a)
  ratio : ∀ w, X w → ℂˣ

namespace HeightOrbits

variable {X : V → Type t} (B : HeightOrbits W X)
    (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V) (a : ∀ w, X w)

include hV in
theorem mem_domain : (fun w => B.y w (a w)) ∈ W.domain V (M.indices V B.i) := by
  have hb : B.base.val ∈ W.componentDomain V B.i :=
    (congrArg (fun U => B.base.val ∈ U) (W.domain_indices hV B.i)).mp B.base.property
  rw [W.domain_indices hV]
  apply (W.mem_componentDomain_iff B.i V _).mpr
  replace hb := (W.mem_componentDomain_iff B.i V _).mp hb
  let g : M.ComponentPoints V (M.indices V B.i) := fun w => B.y w (a w)
  change W.quotientHeight B.i (M.height V B.i g).toAdd = 0
  rw [M.height_eq_sumHeight] at hb ⊢
  unfold sumHeight at hb ⊢
  rw [map_sum] at hb ⊢
  refine Eq.trans ?_ hb
  exact Finset.sum_congr rfl fun w _ => B.level w (a w)

/-- A tuple of the local lifts assembled in the central height domain. -/
def point : W.domain V (M.indices V B.i) := ⟨fun w => B.y w (a w), B.mem_domain hV a⟩

/-- The product measure for this tuple. -/
def measure : QuotientMeasure (B.point hV a) :=
  productMeasure hV _ (fun w => B.m w (a w))

/-- Normalized orbital values, extended linearly off the convergence subspaces. -/
def values (T : GeometricTests ζ V) : T.space →ₗ[ℂ] ((∀ w, X w) → ℂ) :=
  LinearMap.pi fun z => (∏ w, (B.ratio w (z w) : ℂ))⁻¹ •
    extendedIntegral T (B.measure T.arch z)

/-- A product of local test functions represents the restriction of a global
test on the indicated component. -/
def Represents (f : T.space) (r : ∀ w : V, M.factorPoints B.i w.val → ℂ) : Prop :=
  ∀ g : W.domain V (M.indices V B.i), f.val ⟨_,g⟩ = ∏ w, r w (g.val w)

variable {a} {f : T.space} {r : ∀ w : V, M.factorPoints B.i w.val → ℂ}

theorem converges (hr : B.Represents f r)
    (h : ∀ w, Integrable (twistedOrbitFunction (MonoidHom.id _) (B.y w (a w)) (r w))
      (B.m w (a w)).ν) : f ∈ convergent T (B.measure T.arch a) := by
  change Integrable (twistedOrbitFunction (MonoidHom.id _) (B.point T.arch a)
    (fun y => f.val ⟨_,y⟩)) _
  rw [funext hr]
  exact integrable_product T.arch (B.point T.arch a) (fun w => B.m w (a w)) r h

theorem product_value (hr : B.Represents f r)
    (h : ∀ w, Integrable (twistedOrbitFunction (MonoidHom.id _) (B.y w (a w)) (r w))
      (B.m w (a w)).ν) (z : V → ℂ)
    (hz : ∀ w, orbitalIntegral (B.y w (a w)) (B.m w (a w)).ν (r w) =
      (B.ratio w (a w) : ℂ) * z w) :
    B.values T f a = ∏ w, z w := by
  have hc := B.converges hr h
  change (∏ w, (B.ratio w (a w) : ℂ))⁻¹ * extendedIntegral T (B.measure T.arch a) f = _
  rw [extendedIntegral_eq _ f hc, value, funext hr]
  refine (congrArg ((∏ w, (B.ratio w (a w) : ℂ))⁻¹ * ·)
    (orbitalIntegral_product T.arch (B.point T.arch a) (fun w => B.m w (a w)) r)).trans ?_
  change (∏ w, (B.ratio w (a w) : ℂ))⁻¹ *
    (∏ w, orbitalIntegral (B.y w (a w)) (B.m w (a w)).ν (r w)) = _
  simp_rw [hz]
  rw [Finset.prod_mul_distrib, inv_mul_cancel_left₀]
  exact Finset.prod_ne_zero_iff.mpr fun w _ => Units.ne_zero _

/-- Compatible measure ratios identify these values on the entire test space. -/
theorem values_eq_invariant {D : DistributionBasis ζ V T} {c : ζ.OrbitalClass V}
    (hc : D.OrbitalRatio c (B.measure T.arch a) (∏ w, B.ratio w (a w))) (g : T.space) :
    B.values T g a = D.invariant (D.orbital c) g := by
  change (∏ w, (B.ratio w (a w) : ℂ))⁻¹ * extendedIntegral T (B.measure T.arch a) g = _
  rw [extendedIntegral_eq _ g (hc.integrable g), hc.value_eq, Units.coe_prod,
    inv_mul_cancel_left₀]
  exact Finset.prod_ne_zero_iff.mpr fun w _ => Units.ne_zero _

end HeightOrbits

end Langlands.Stabilization.Geometric
