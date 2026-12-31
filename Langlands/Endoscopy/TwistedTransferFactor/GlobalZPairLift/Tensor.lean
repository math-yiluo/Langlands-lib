import Langlands.Endoscopy.TwistedTransferFactor.GlobalZPairLift.Acyclic
import Langlands.Cohomology.Tate.RestrictedProductNorms
import Langlands.Cohomology.Tate.FreeTensorCohomologicalTrivialityProof
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Group.Units

/-! # Norms of continuous pairings with finite free lattices -/

noncomputable section
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct MonoidalCategory

namespace Langlands.Endoscopy.TwistedTransferFactor.GlobalLift

open Tate Tate.RestrictedNorms
set_option backward.isDefEq.respectTransparency false
attribute [-instance] ULift.module
local notation "R₀" => (IntegralScalar : Type)
local notation "Z" => Additive ℂˣ
local instance complexUnitsScalarModule : Module R₀ Z := ULift.module

/-- The character factorization property for endomorphisms of finite powers
preserving the kernel of a discrete coordinate. -/
def Factors {B I : Type} [AddCommGroup B] [TopologicalSpace B] [AddCommGroup I] (d : B →+ I) : Prop :=
  ∀ (ι : Type) [Finite ι] (P : (ι → B) →+ (ι → B)), Continuous P → IsClosed (Set.range P) →
    ∀ n : ℕ, n ≠ 0 → (∀ x ∈ Set.range P, P x = n • x) →
    (∀ x, (∀ i, d (x i) = 0) → ∀ i, d (P x i) = 0) →
    ∀ f : (ι → B) →+ Z, Continuous f → (∀ x, P x = 0 → f x = 0) →
      ∃ t : (ι → B) →+ Z, Continuous t ∧ ∀ x, t (P x) = f x

variable {G : Type} [Group G] [Fintype G]

private theorem kills_norm_kernel (X : Rep.{0} R₀ G) (hx : IsZero (tateCohomology X (-1)))
    (f : X →ₗ[R₀] Z) (hf : ∀ g x, f (X.ρ g x) = f x) (x : X) (h : X.ρ.norm x = 0) :
    f x = 0 := by
  have he : Representation.Coinvariants.mk X.ρ x = 0 := by
    apply coinvariantNorm_injective X hx
    rw [map_zero]
    exact Subtype.ext h
  let l := Representation.Coinvariants.lift X.ρ f (fun g => LinearMap.ext (hf g))
  exact (congrArg l he).trans (map_zero l)

private theorem norm_onto (X : Rep.{0} R₀ G) (hx : IsZero (tateCohomology X 0))
    (x : X) (h : ∀ g, X.ρ g x = x) : ∃ y, X.ρ.norm y = x := by
  obtain ⟨v, hv⟩ := coinvariantNorm_surjective X hx ⟨x, h⟩
  obtain ⟨y, rfl⟩ := Representation.Coinvariants.mk_surjective X.ρ v
  exact ⟨y, congrArg Subtype.val hv⟩

section Coordinates

variable (B D : Rep.{0} R₀ G) [Module.Free R₀ D] [Module.Finite R₀ D]

local notation "J" => Idx R₀ D
local notation "e" => expand R₀ D B
local notation "T" => (B ⊗ D : Rep R₀ G)

section
omit [Fintype G]

private theorem component_tmul (b : B) (x : D) (i : J) :
    e (b ⊗ₜ[R₀] x) i = ((basisX R₀ D).repr x i).down • b := by
  simp only [expand, LinearEquiv.trans_apply, Finsupp.linearEquivFunOnFinite_apply,
    TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply]
  rw [← Int.cast_smul_eq_zsmul R₀]
  rfl

private theorem expand_inverse (v : J → B) :
    (e).symm v = ∑ i, v i ⊗ₜ[R₀] basisX R₀ D i := by
  classical
  simp only [expand, LinearEquiv.symm_trans_apply,
    TensorProduct.equivFinsuppOfBasisRight_symm_apply]
  rw [Finsupp.sum_fintype _ _ (by simp)]
  rfl

omit [Module.Finite R₀ D] [Module.Free R₀ D] in
private theorem action_tmul (g : G) (b : B) (x : D) :
    (T).ρ g (b ⊗ₜ[R₀] x) = B.ρ g b ⊗ₜ[R₀] D.ρ g x :=
  TensorProduct.map_tmul (B.ρ g) (D.ρ g) b x

private def matrix (g : G) : (J → B) →+ (J → B) :=
  (e).toAddEquiv.toAddMonoidHom.comp (((T).ρ g).toAddMonoidHom.comp (e).symm.toAddEquiv.toAddMonoidHom)

private theorem matrix_apply (g : G) (v : J → B) (j : J) :
    matrix B D g v j = ∑ i, ((basisX R₀ D).repr (D.ρ g (basisX R₀ D i)) j).down • B.ρ g (v i) := by
  change e ((T).ρ g ((e).symm v)) j = _
  rw [expand_inverse, map_sum, map_sum, Finset.sum_apply]
  simp only [action_tmul, component_tmul]

end

variable [TopologicalSpace B] [IsTopologicalAddGroup B] [T2Space B]

omit [Fintype G] [T2Space B] in
private theorem continuous_matrix (hc : ∀ g, Continuous (B.ρ g)) (g : G) :
    Continuous (matrix B D g) := by
  apply continuous_pi
  intro j
  simp only [matrix_apply]
  refine continuous_finsetSum _ fun i _ => ?_
  exact ((hc g).comp (show Continuous (fun v : J → B => v i) from continuous_apply i)).const_smul
    (((basisX R₀ D).repr (D.ρ g (basisX R₀ D i)) j).down)

set_option maxHeartbeats 600000 in
/-- An invariant continuous pairing with a lattice factors through the diagonal norm. -/
theorem norm_pairing {I : Type} [AddCommGroup I] (d : B →+ I) (hd : Factors d)
    (hc : ∀ g, Continuous (B.ρ g)) (hu : ∀ g b, d b = 0 → d (B.ρ g b) = 0)
    (hB : IsCohomologicallyTrivial B)
    (f : TensorProduct R₀ B D →ₗ[R₀] Z)
    (hfc : ∀ x, Continuous (fun b : B => f (b ⊗ₜ[R₀] x)))
    (hfi : ∀ g (b : B) (x : D), f (B.ρ g b ⊗ₜ[R₀] D.ρ g x) = f (b ⊗ₜ[R₀] x)) :
    ∃ t : TensorProduct R₀ B D →+ Z, (∀ x, Continuous (fun b : B => t (b ⊗ₜ[R₀] x))) ∧
      ∀ y, t ((T).ρ.norm y) = f y := by
  let : Module.Flat R₀ D := Module.Flat.of_free
  have hz := FreeTensor.tensor_isZero B D hB
  let P := ∑ g, matrix B D g
  have hP (v : J → B) : P v = e ((T).ρ.norm ((e).symm v)) := by
    simp only [P, AddMonoidHom.finsetSum_apply, Representation.norm, LinearMap.sum_apply, map_sum]
    rfl
  have hr : (Set.range P) = ⋂ g, {v | matrix B D g v = v} := by
    ext v
    rw [Set.mem_iInter]
    constructor
    · rintro ⟨y, rfl⟩ g
      change e ((T).ρ g ((e).symm (P y))) = P y
      rw [hP, LinearEquiv.symm_apply_apply, Representation.self_norm_apply]
    · intro hv
      obtain ⟨y, hy⟩ := norm_onto T (hz 0) ((e).symm v) (fun g => (e).injective (by
        rw [LinearEquiv.apply_symm_apply]
        exact hv g))
      exact ⟨e y, by rw [hP, LinearEquiv.symm_apply_apply, hy, LinearEquiv.apply_symm_apply]⟩
  have hp : Continuous P := by
    change Continuous (fun v => (∑ g, matrix B D g) v)
    simp only [AddMonoidHom.finsetSum_apply]
    exact continuous_finsetSum _ (fun g _ => continuous_matrix B D hc g)
  have hcl : IsClosed (Set.range P) := by
    rw [hr]
    exact isClosed_iInter fun g => isClosed_eq (continuous_matrix B D hc g) continuous_id
  have he (v : J → B) (hv : v ∈ Set.range P) : P v = Fintype.card G • v := by
    have hfix : ∀ g, matrix B D g v = v := by
      rw [hr, Set.mem_iInter] at hv
      exact hv
    simp [P, AddMonoidHom.finsetSum_apply, hfix]
  have hdP (v : J → B) (hv : ∀ i, d (v i) = 0) (j : J) : d (P v j) = 0 := by
    simp [P, AddMonoidHom.finsetSum_apply, Finset.sum_apply, matrix_apply, map_sum,
      map_zsmul, fun g i => hu g _ (hv i)]
  let φ := f.toAddMonoidHom.comp (e).symm.toAddEquiv.toAddMonoidHom
  have hφ : Continuous φ := by
    change Continuous (fun v : J → B => f ((e).symm v))
    simp only [expand_inverse, map_sum]
    exact continuous_finsetSum _ fun i _ => (hfc (basisX R₀ D i)).comp (continuous_apply i)
  have hker (v : J → B) (hv : P v = 0) : φ v = 0 := by
    apply kills_norm_kernel T (hz (-1)) f _ ((e).symm v)
    · exact (e).injective ((hP v).symm.trans (hv.trans (map_zero e).symm))
    · intro g y
      induction y using TensorProduct.inductionOn with
      | tmul b x => exact hfi g b x
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  obtain ⟨t, ht, htf⟩ := hd J P hp hcl (Fintype.card G) Fintype.card_ne_zero he hdP φ hφ hker
  refine ⟨t.comp (e).toAddEquiv.toAddMonoidHom, fun x => ht.comp ?_, fun y => ?_⟩
  · change Continuous (fun b : B => e (b ⊗ₜ[R₀] x))
    apply continuous_pi
    intro i
    simp only [component_tmul]
    exact (show Continuous (fun a : B => a) from continuous_id).const_smul
      (((basisX R₀ D).repr x i).down)
  · have hy := htf (e y)
    change t (P (e y)) = f ((e).symm (e y)) at hy
    rw [hP, LinearEquiv.symm_apply_apply] at hy
    exact hy

end Coordinates
end Langlands.Endoscopy.TwistedTransferFactor.GlobalLift
