import Langlands.Covering.KazhdanPatterson.KPLeviWordComparison

/-! # Orthogonal decomposition of proper Levi traces by simultaneous Hecke parameters -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
namespace Langlands.KazhdanPatterson
open Langlands.Analysis.OperatorIdeals Langlands.Global Langlands.Automorphic
open Langlands.Unramified Langlands.Correspondence KPSphericalCuspidalFamily

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {K : Type} [Field K] [NumberField K] {r : ℕ} {V : Finset (Global.FinitePlace K)}
local notation "Place" => {v // v ∉ V}
local notation "Letter" => Place × Fin (r+2) × Bool
local notation "Parameters" => Place → Eigenvalues (r+1)
variable (Y : {v // v ∉ V} × Fin (r+2) × Bool → H →L[ℂ] H)

/-- Full simultaneous eigenspace for the standard operators and their adjoints. -/
def kpJointHeckeSpace (Y : Letter → H →L[ℂ] H) (z : Parameters) : Submodule ℂ H where
  carrier := {x | ∀ w, Y w x = heckeLetters z w • x}
  zero_mem' := fun _ => by rw [map_zero,smul_zero]
  add_mem' := fun hx hy w => by rw [map_add,hx w,hy w,smul_add]
  smul_mem' := fun a _ hx w => by rw [map_smul,hx w,smul_comm]

private theorem joint_closed (z : Parameters) : IsClosed (kpJointHeckeSpace Y z : Set H) := by
  have he : (kpJointHeckeSpace Y z : Set H) = ⋂ w, {x | Y w x = heckeLetters z w • x} := by
    ext x
    rw [Set.mem_iInter]
    rfl
  rw [he]
  exact isClosed_iInter fun w => isClosed_eq (Y w).continuous
    (continuous_const.smul continuous_id)

variable [CompleteSpace H]

/-- Nonorthogonality forces equality of every standard scalar, hence of the parameters. -/
theorem kpJointHeckeSpace_pairwise
    (ha : ∀ v i, Y (v,i,true) = (Y (v,i,false)).adjoint) :
    Pairwise fun z z' : Parameters => kpJointHeckeSpace Y z ⟂ kpJointHeckeSpace Y z' := by
  intro z z' hne
  refine Submodule.isOrtho_iff_inner_eq.mpr fun x hx y hy => ?_
  change ∀ w, Y w x = heckeLetters z w • x at hx
  change ∀ w, Y w y = heckeLetters z' w • y at hy
  by_contra hxy
  apply hne
  funext v
  apply eq_of_standardHeckeScalar_eq (CompletionPadic.padicField v.val)
  intro i
  have h := (Y (v,i,false)).adjoint_inner_left y x
  rw [← ha, hx, hy] at h
  rw [inner_smul_left, inner_smul_right] at h
  simp only [heckeLetters, Bool.false_eq_true, ite_false, ite_true, starRingEnd_self_apply] at h
  exact mul_right_cancel₀ hxy h

variable [CompactSpace (AdeleQuotient K)]
  {R : ∀ (s : ℕ) (U : Finset (Global.FinitePlace K)), ({v // v ∉ U} → Eigenvalues (s+1)) → Prop}

/-- Generators can repeat a parameter or occur in overlapping realizations. The
orthogonal summands in the trace are indexed by the parameters themselves. -/
theorem KPLeviTraceTerm.of_heckeGenerators
    (ha : ∀ v i, Y (v,i,true) = (Y (v,i,false)).adjoint)
    (I T : H →L[ℂ] H) (ht : IsTraceClass T) (X : Set H)
    (hr : ∀ x, I (T x) ∈ (Submodule.span ℂ X).topologicalClosure)
    (hx : ∀ x ∈ X, ∃ z : Parameters, KPLeviParameter (V := V) R z ∧
      ∀ w, Y w x = heckeLetters z w • x) :
    KPLeviTraceTerm R V r (kpLeviWordTrace (I ∘L T) Y) := by
  let J := {z : Parameters // KPLeviParameter (V := V) R z}
  let M : J → Submodule ℂ H := fun z => kpJointHeckeSpace Y z.val
  have hc : ∀ z : J, CompleteSpace (M z) := fun z => (joint_closed Y z.val).completeSpace_coe
  have hs : Submodule.span ℂ X ≤ ⨆ z, M z := by
    refine Submodule.span_le.mpr fun x h => ?_
    obtain ⟨z,hz,hxz⟩ := hx x h
    exact (le_iSup M ⟨z,hz⟩) (show x ∈ kpJointHeckeSpace Y z from hxz)
  exact ⟨H, inferInstance, inferInstance, inferInstance, J, M, hc, I, T, Y,
    fun z => z.val, rfl, fun _ _ h => kpJointHeckeSpace_pairwise Y ha (fun e => h (Subtype.ext e)),
    ht, fun x => Submodule.topologicalClosure_mono hs (hr x),
    fun _ w _ h => h w, fun z _ => z.property⟩

end Langlands.KazhdanPatterson
