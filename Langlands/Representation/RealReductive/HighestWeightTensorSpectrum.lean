import Langlands.Algebra.HarishChandra.CartanVermaCenter
import Langlands.Representation.RealReductive.HighestWeightTensorFiltration
import Langlands.Representation.RealReductive.TensorAnnihilatorTransfer

/-! # Central spectra from highest-weight annihilators -/

noncomputable section

set_option autoImplicit false

open UniversalEnvelopingAlgebra
open Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.Algebra.HarishChandra

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]

local notation "U" => UniversalEnvelopingAlgebra ℂ L

/-- The Lie action on the mirror Verma quotient. -/
def highestWeightVermaLieAction (H : LieSubalgebra ℂ L) (X : H) (ν : H →ₗ[ℂ] ℂ) :
    L →ₗ⁅ℂ⁆ Module.End ℂ (U ⧸ vermaIdeal H X (-ν)) :=
  (highestWeightVermaAction H X ν).toLieHom.comp (ι ℂ)

theorem lift_highestWeightVermaLieAction (H : LieSubalgebra ℂ L) (X : H) (ν : H →ₗ[ℂ] ℂ) :
    lift ℂ (highestWeightVermaLieAction H X ν) = highestWeightVermaAction H X ν := by
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro Y
  change lift ℂ (highestWeightVermaLieAction H X ν) (ι ℂ Y) =
    highestWeightVermaAction H X ν (ι ℂ Y)
  rw [lift_ι_apply]
  rfl

/-- The unit of the mirror Verma quotient generates and satisfies the highest-weight
relations. -/
theorem highestWeightVermaLieAction_unit (H : LieSubalgebra ℂ L) (X : H) (ν : H →ₗ[ℂ] ℂ) :
    let d := highestWeightVermaLieAction H X ν
    let m := (vermaIdeal H X (-ν)).mkQ (1 : U)
    (∀ Y ∈ positiveRootSubmodule H X, d Y m = 0) ∧
      (∀ h : H, d h m = ν h • m) ∧ cyclicLieSubmodule d m = ⊤ := by
  let d := highestWeightVermaLieAction H X ν
  let J := vermaIdeal H X (-ν)
  let m := J.mkQ (1 : U)
  change (∀ Y ∈ positiveRootSubmodule H X, d Y m = 0) ∧
    (∀ h : H, d h m = ν h • m) ∧ cyclicLieSubmodule d m = ⊤
  have hd (Y : L) : d Y m = J.mkQ (-ι ℂ Y) := by
    change highestWeightVermaAction H X ν (ι ℂ Y) (J.mkQ 1) = _
    rw [highestWeightVermaAction_apply_mk, one_mul, vermaAntipode_ι, MulOpposite.unop_op]
  refine ⟨?_, ?_, ?_⟩
  · intro Y hY
    rw [hd]
    apply (Submodule.Quotient.mk_eq_zero J).mpr
    apply J.neg_mem
    simpa only [mul_one] using positive_mul_mem_vermaIdeal X (-ν) hY (1 : U)
  · intro h
    have hh : ι ℂ (h : L) - algebraMap ℂ U ((-ν) h) ∈ J := by
      simpa only [mul_one] using cartan_mul_mem_vermaIdeal X (-ν) h (1 : U)
    have he : J.mkQ (ι ℂ (h : L)) = J.mkQ (algebraMap ℂ U ((-ν) h)) := by
      rw [← sub_eq_zero, ← map_sub]
      exact (Submodule.Quotient.mk_eq_zero J).mpr hh
    rw [hd, map_neg, he, Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.neg_apply,
      neg_smul, neg_neg]
  · apply top_unique
    intro q _
    obtain ⟨a, rfl⟩ := J.mkQ_surjective q
    refine ⟨(vermaAntipode a).unop, ?_⟩
    change lift ℂ (highestWeightVermaLieAction H X ν) _ (J.mkQ 1) = J.mkQ a
    rw [lift_highestWeightVermaLieAction, highestWeightVermaAction_apply_mk, one_mul]
    exact congrArg J.mkQ (vermaAntipode_unop_involutive a)

end Langlands.Algebra.HarishChandra

namespace Langlands.RealReductive

open Langlands.Algebra.HarishChandra
open scoped TensorProduct

variable {L M V F I : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup F] [Module ℂ F] {H : LieSubalgebra ℂ L} {X : H}

local notation "U" => UniversalEnvelopingAlgebra ℂ L
local notation "Z" => Subalgebra.center ℂ U

/-- The occurring joint generalized central characters of the tensor action
lie among the weight shifts of a cyclic highest-weight module whose
annihilator kills the first factor. -/
theorem exists_eq_highestWeightCharacter_of_tensor [Fintype I]
    (B : SortedWeightBasis H X) (hab : IsLieAbelian H)
    (dM : L →ₗ⁅ℂ⁆ Module.End ℂ M) (dV : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F) (hker : envelopingAnnihilator dM ≤ envelopingAnnihilator dV)
    (m : M) (ν : H →ₗ[ℂ] ℂ) (hm : ∀ h : H, dM h m = ν h • m)
    (hkill : ∀ Y ∈ positiveRootSubmodule H X, dM Y m = 0)
    (hcyc : cyclicLieSubmodule dM m = ⊤)
    (b : Module.Basis I ℂ F) (η : I → H →ₗ[ℂ] ℂ)
    (hb : ∀ i (h : H), dF h (b i) = η i h • b i)
    (γ : Z →ₐ[ℂ] ℂ) (hγ : generalizedEigenspace (tensorLieAction dV dF) γ ≠ ⊥) :
    ∃ i, γ = B.highestWeightCharacter hab (ν + η i) := by
  classical
  let χ (i : I) := B.highestWeightCharacter hab (ν + η i)
  by_contra h
  have hex (i : I) : ∃ c : Z, γ c ≠ χ i c := by
    by_contra! he
    exact h ⟨i, AlgHom.ext he⟩
  choose c hc using hex
  let z : Z := ∏ i : I, (c i - algebraMap ℂ Z (χ i (c i)))
  have hz (i : I) : χ i z = 0 := by
    dsimp only [z]
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hγz : γ z ≠ 0 := by
    dsimp only [z]
    rw [map_prod]
    intro hzero
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp hzero
    exact hc i (by simpa [sub_eq_zero] using hi)
  let p : Polynomial ℂ := Polynomial.X ^ Fintype.card I
  have hannM : lift ℂ (tensorLieAction dM dF) (Polynomial.aeval (z : U) p) = 0 := by
    rw [← Polynomial.aeval_algHom_apply]
    have hp := aeval_prod_sub_highestWeightCharacter_eq_zero B hab dM dF m ν hm hkill hcyc b η hb z
    change Polynomial.aeval _ (∏ i : I, (Polynomial.X - Polynomial.C (χ i z))) = 0 at hp
    simpa only [hz, Polynomial.C_0, sub_zero, Finset.prod_const, Finset.card_univ, p] using hp
  have hannV := tensorLift_kill_of_envelopingAnnihilator_le dM dV dF hker _ hannM
  dsimp only [p] at hannV
  rw [← Polynomial.aeval_algHom_apply, map_pow, Polynomial.aeval_X] at hannV
  obtain ⟨v, hv, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hγ
  let T := lift ℂ (tensorLieAction dV dF) (z : U)
  have hvzero : v ∈ T.maxGenEigenspace 0 :=
    (T.mem_maxGenEigenspace 0 v).mpr ⟨Fintype.card I, by simp only [zero_smul, sub_zero,
      show T ^ Fintype.card I = 0 from hannV, LinearMap.zero_apply]⟩
  have hvγ : v ∈ T.maxGenEigenspace (γ z) := (Submodule.mem_iInf _).mp hv z
  exact hvne (Submodule.disjoint_def.mp (T.disjoint_genEigenspace hγz ⊤ ⊤) v hvγ hvzero)

/-- A Verma annihilator bound gives the corresponding bound on the central
characters of a tensor product. -/
theorem exists_eq_highestWeightCharacter_of_tensor_of_verma [Fintype I]
    (B : SortedWeightBasis H X) (hab : IsLieAbelian H) (ν : H →ₗ[ℂ] ℂ)
    (dV : L →ₗ⁅ℂ⁆ Module.End ℂ V) (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F)
    (hker : RingHom.ker (highestWeightVermaAction H X ν).toRingHom ≤ envelopingAnnihilator dV)
    (b : Module.Basis I ℂ F) (η : I → H →ₗ[ℂ] ℂ)
    (hb : ∀ i (h : H), dF h (b i) = η i h • b i)
    (γ : Z →ₐ[ℂ] ℂ) (hγ : generalizedEigenspace (tensorLieAction dV dF) γ ≠ ⊥) :
    ∃ i, γ = B.highestWeightCharacter hab (ν + η i) := by
  let dM := highestWeightVermaLieAction H X ν
  let m := (vermaIdeal H X (-ν)).mkQ (1 : U)
  obtain ⟨hkill, hm, hcyc⟩ := highestWeightVermaLieAction_unit H X ν
  have hle : envelopingAnnihilator dM ≤ envelopingAnnihilator dV := by
    simpa only [envelopingAnnihilator, dM, lift_highestWeightVermaLieAction] using hker
  exact exists_eq_highestWeightCharacter_of_tensor B hab dM dV dF hle m ν hm hkill hcyc b η hb γ hγ

end Langlands.RealReductive
