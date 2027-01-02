import Langlands.Stabilization.Geometric.AuxiliaryProductTests
import Langlands.Stabilization.Geometric.LeviFullEpsilon

/-! # Measured orbital products on the auxiliary group -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.TraceFormula MeasureTheory
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Stabilization.Ordinary.TestRestrictions
open scoped Classical CategoryTheory.MonObj

universe u w t r k e y
namespace Langlands.Stabilization.Geometric.LeviMeasuredPlaces

open GeometricTests OrbitalLift Ordinary.RationalTest
attribute [local instance] Component.pointTopology partTopology orbitMeasurableSpace
  component_group component_hausdorff component_locallyCompact place_secondCountable
  place_locallyCompact component_secondCountable

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {V : Finset (Place F)} {ζ : W.Character} {K : ArchCompact W V}
    (D : LeviMeasuredPlaces.{u,w} ζ K) (s : Finset V)
    (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    (q : ∀ i, (D.places.tests i).Index)

/-- Orbital values on unrestricted tuples of local arguments. -/
def auxiliaryValues : D.places.auxiliaryFunctions s →ₗ[ℂ] ((∀ i, (D.places.tests i).Index) → ℂ) :=
  LeviEpsilon.regular D.places.tests D.places.embed D.places.faithful s
    (fun v => projectedAt W v.val) D.places.ordinary

theorem auxiliary_integral (f : D.places.auxiliaryFunctions s) :
    Integrable (D.fullPull q f.val) (D.fullMeasure q).ν ∧
      (∫ z, D.fullPull q f.val z ∂(D.fullMeasure q).ν) = D.auxiliaryValues s f q := by
  induction f using LeviEpsilon.functions_induction D.places.tests D.places.embed s
      (fun v => projectedAt W v.val) D.places.ordinary with
  | prod f v g _ _ hf =>
    unfold auxiliaryValues
    rw [LeviEpsilon.regular_product _ _ _ _ _ _ f g hf]
    exact D.full_product q f.val g hf
  | zero => simp
  | add f g hf hg =>
    rw [Submodule.coe_add, map_add, map_add, Pi.add_apply, ← hf.2, ← hg.2]
    exact ⟨hf.1.add hg.1, integral_add hf.1 hg.1⟩
  | smul c f hf =>
    rw [Submodule.coe_smul_of_tower, map_smul, map_smul, Pi.smul_apply, ← hf.2]
    exact ⟨hf.1.smul c, integral_smul c _⟩

/-- The same value is obtained on the central height domain with the
product quotient measure whenever the tuple belongs to that domain. -/
theorem auxiliary_integral_restrict (hq : D.tuple q ∈ W.domain V (D.components q))
    (f : D.places.auxiliaryFunctions s) :
    let t := D.lift q hq
    let m := productMeasure hV t (D.measures q hq)
    let g := fun y : W.domain V (D.components q) => f.val ⟨D.components q, y.val⟩
    Integrable (twistedOrbitFunction (MonoidHom.id _) t g) m.ν ∧
      orbitalIntegral t m.ν g = D.auxiliaryValues s f q := by
  have h := (D.row q hq).integral D.places.faithful s (fun v => projectedAt W v.val)
    D.places.ordinary hV f
  rw [Finset.prod_const_one, Units.val_one, one_mul, LeviEpsilon.distribution_regular] at h
  exact h

/-- The full function with its integrability and almost compactness proofs. -/
def auxiliaryTest (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V) :
    D.places.auxiliaryFunctions s →ₗ[ℂ] D.fullSpace :=
  (D.places.auxiliaryFunctions s).subtype.codRestrict _ fun f =>
    ⟨D.places.auxiliary_almostCompact s hV f, fun p => (D.auxiliary_integral s p f).1⟩

variable {I : V → Type t} (d : ∀ i, I i → (D.places.tests i).Index →₀ ℂ) (frame : HaarFrame.{u})

def auxiliaryRowClass (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V) (frame : HaarFrame.{u}) :
    D.places.auxiliaryFunctions s →ₗ[ℂ] (D.fullRows d frame).Q :=
  (D.fullRows d frame).classOf.comp (D.auxiliaryTest s hV)

def auxiliaryRowValues : D.places.auxiliaryFunctions s →ₗ[ℂ] ((∀ i, I i) → ℂ) :=
  LeviEpsilon.regular (D.localRows d) D.places.embed D.places.faithful s
    (fun v => projectedAt W v.val) D.places.ordinary

theorem auxiliaryRowValues_eq (f : D.places.auxiliaryFunctions s) :
    D.auxiliaryRowValues s d f = tensorRows d (D.auxiliaryValues s f) := by
  induction f using LeviEpsilon.functions_induction D.places.tests D.places.embed s
      (fun v => projectedAt W v.val) D.places.ordinary with
  | prod f v g _ _ hf =>
    refine (LeviEpsilon.regular_product (D.localRows d) D.places.embed D.places.faithful
      s (fun v => projectedAt W v.val) D.places.ordinary f g hf).trans ?_
    unfold auxiliaryValues
    rw [LeviEpsilon.regular_product D.places.tests _ _ _ _ _ f g hf]
    exact (tensorRows_product d (fun i x => (D.places.tests i).orbital x (g i))).symm
  | zero => rw [map_zero, map_zero, map_zero]
  | add _ _ hf hg => rw [map_add, map_add, map_add, hf, hg]
  | smul _ _ hf => rw [map_smul, map_smul, map_smul, hf]

theorem auxiliaryRowClass_values (f : D.places.auxiliaryFunctions s) :
    regularValues (D.fullRows d frame) (D.auxiliaryRowClass s d hV frame f) =
      D.auxiliaryRowValues s d f := by
  rw [D.auxiliaryRowValues_eq]
  have he : regularValues (D.fullTests frame)
      ((D.fullTests frame).classOf (D.auxiliaryTest s hV f)) = D.auxiliaryValues s f :=
    funext fun p => (D.auxiliary_integral s p f).2
  exact congrArg (tensorRows d) he

/-- One local row class is represented by a test satisfying all the
projected support estimates for this place. -/
def rowSupported (i : V) (x : (D.localRows d i).Q) : Prop :=
  ∃ f : (D.localRows d i).Test, D.places.embed i f ∈ projectedAt W i ∧
    (D.localRows d i).classOf f = x

variable {H : V → Type r} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
    {T : Type k} [AddCommGroup T] [Module ℂ T] {U : V → Type e} [∀ i, Nonempty (U i)]
    {p : MultilinearMap ℂ H T} (R : ProductEvaluation p U) (J : ∀ i, Submodule ℂ (H i))
    (b : ∀ i, H i →ₗ[ℂ] (D.localRows d i).Q)
    (hb : ∀ i x, D.rowCompact d i (b i x))

include hb in
/-- The class is unique on the whole tensor span. A simultaneous linear
representative is obtained in the space with the support estimates. -/
theorem auxiliary_product (a : ∀ v : s, J v →ₗ[ℂ] (D.localRows d v).Q)
    (ha : ∀ (v : s) x, D.rowSupported d v (a v x)) :
    ∃! L : globalZero p Set.univ J →ₗ[ℂ] (D.fullRows d frame).Q,
      (∃ P : globalZero p Set.univ J →ₗ[ℂ] D.places.auxiliaryFunctions s,
        L = (D.auxiliaryRowClass s d hV frame).comp P) ∧
      (∀ x, regularValues (D.fullRows d frame) (L x) =
        R.epsilon s J (fun v => (regularValues (D.localRows d v)).comp (a v))
          (fun i => (regularValues (D.localRows d i)).comp (b i)) x) ∧
      ∀ (Γ : V → Type y) (N : ∀ i, (D.localRows d i).Q →ₗ[ℂ] (Γ i → ℂ)) x,
        distributionProduct (D.localRows d) N (regularValues (D.fullRows d frame) (L x)) =
          R.epsilon s J (fun v => (N v).comp (a v)) (fun i => (N i).comp (b i)) x := by
  obtain ⟨P, hP, hd⟩ := LeviEpsilon.epsilon (D.localRows d) D.places.embed D.places.faithful
    s (fun v => projectedAt W v.val) D.places.ordinary R J a b
    (fun i x => D.rowCompact_lift d i (hb i x)) ha
  let L := (D.auxiliaryRowClass s d hV frame).comp P
  have he (x) : regularValues (D.fullRows d frame) (L x) = D.auxiliaryRowValues s d (P x) :=
    D.auxiliaryRowClass_values s hV d frame (P x)
  refine ⟨L, ⟨⟨P,rfl⟩, fun x => (he x).trans (hP x), fun Γ N x => ?_⟩, ?_⟩
  · exact (congrArg (distributionProduct (D.localRows d) N) (he x)).trans (hd Γ N x)
  intro L' h
  apply LinearMap.ext
  intro x
  exact regularValues_injective _ ((h.2.1 x).trans ((he x).trans (hP x)).symm)

end Langlands.Stabilization.Geometric.LeviMeasuredPlaces
