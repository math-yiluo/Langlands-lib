import Langlands.Algebra.HarishChandra.VermaFamilyFaithful
import Langlands.Representation.RealReductive.HighestWeightTensorPolynomial

/-! # The shifted tensor identity for scalar central actions -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.Algebra.HarishChandra UniversalEnvelopingAlgebra
open scoped TensorProduct

variable {L V F : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup F] [Module ℂ F]

local notation "U" => UniversalEnvelopingAlgebra ℂ L
local notation "Z" => Subalgebra.center ℂ U

/-- Evaluate a polynomial over the center by acting on its coefficients in the
first tensor factor and its variable diagonally. -/
def tensorCentralPolynomialAction (dV : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F) (z : Z) (P : Polynomial Z) : Module.End ℂ (V ⊗[ℂ] F) :=
  ∑ i ∈ Finset.range (P.natDegree + 1),
    TensorProduct.map (lift ℂ dV (P.coeff i : U)) LinearMap.id *
      lift ℂ (tensorLieAction dV dF) ((z : U) ^ i)

theorem tensorCentralPolynomialAction_eq_aeval
    (dV : L →ₗ⁅ℂ⁆ Module.End ℂ V) (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F)
    (χ : Z →ₐ[ℂ] ℂ) (hχ : ∀ (c : Z) (v : V), lift ℂ dV (c : U) v = χ c • v)
    (z : Z) (P : Polynomial Z) :
    tensorCentralPolynomialAction dV dF z P =
      Polynomial.aeval (lift ℂ (tensorLieAction dV dF) (z : U)) (P.map χ.toRingHom) := by
  have hdeg : (P.map χ.toRingHom).natDegree < P.natDegree + 1 :=
    Nat.lt_succ_of_le Polynomial.natDegree_map_le
  rw [Polynomial.aeval_eq_sum_range' hdeg]
  unfold tensorCentralPolynomialAction
  apply Finset.sum_congr rfl
  intro i _
  have hcoeff : TensorProduct.map (lift ℂ dV (P.coeff i : U)) (LinearMap.id (M := F)) =
      χ (P.coeff i) • (1 : Module.End ℂ (V ⊗[ℂ] F)) := by
    apply TensorProduct.ext'
    intro v f
    rw [TensorProduct.map_tmul, hχ, LinearMap.id_apply, ← TensorProduct.smul_tmul']
    rfl
  rw [hcoeff, map_pow, Algebra.smul_mul_assoc, one_mul, Polynomial.coeff_map]
  rfl

variable {H : LieSubalgebra ℂ L} {X : H} [FiniteDimensional ℂ L] {I : Type*} [Fintype I]

/-- The shifted annihilating polynomial depends only on the scalar character
of the first factor. -/
theorem aeval_prod_sub_highestWeightCharacter_eq_zero_of_centralAction
    (B : SortedWeightBasis H X) (hC : IsSplitCartan H) (hX : IsRealRegular H X)
    (dV : L →ₗ⁅ℂ⁆ Module.End ℂ V) (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F)
    (ν : H →ₗ[ℂ] ℂ)
    (hν : ∀ (c : Z) (v : V), lift ℂ dV (c : U) v = B.highestWeightCharacter hC.isLieAbelian ν c • v)
    (b : Module.Basis I ℂ F) (η : I → H →ₗ[ℂ] ℂ)
    (hb : ∀ i (h : H), dF h (b i) = η i h • b i)
    (hη : ∀ s : rootReflectionGroup H, ∃ e : Equiv.Perm I, ∀ i, η (e i) = s.1 (η i))
    (z : Z) :
    Polynomial.aeval (lift ℂ (tensorLieAction dV dF) (z : U))
      (∏ i : I, (Polynomial.X -
        Polynomial.C (B.highestWeightCharacter hC.isLieAbelian (ν + η i) z))) = 0 := by
  obtain ⟨P, hP⟩ := exists_centerPolynomial_map_highestWeightCharacter B hC hX η hη z
  rw [← hP ν, ← tensorCentralPolynomialAction_eq_aeval dV dF _ hν]
  unfold tensorCentralPolynomialAction
  refine tensorLift_sum_mul_eq_zero_of_faithful_family (highestWeightVermaLieAction H X)
    ?_ dV dF (Finset.range (P.natDegree + 1)) (fun i => (P.coeff i : U)) (fun i => (z : U) ^ i) ?_
  · intro a ha
    exact eq_zero_of_forall_highestWeightVermaAction_eq_zero hC hX a fun ν' => by
      simpa only [lift_highestWeightVermaLieAction] using ha ν'
  · intro ν'
    let d := highestWeightVermaLieAction H X ν'
    let m := (vermaIdeal H X (-ν')).mkQ (1 : U)
    have hscalar (c : Z) (v : U ⧸ vermaIdeal H X (-ν')) :
        lift ℂ d (c : U) v = B.highestWeightCharacter hC.isLieAbelian ν' c • v := by
      dsimp only [d]
      rw [lift_highestWeightVermaLieAction, highestWeightVermaAction_center hC hX,
        B.highestWeightCharacter_eq_vermaCentralCharacter hC hX]
    change tensorCentralPolynomialAction d dF z P = 0
    rw [tensorCentralPolynomialAction_eq_aeval d dF _ hscalar, hP ν']
    obtain ⟨hkill, hweight, hcyc⟩ := highestWeightVermaLieAction_unit H X ν'
    exact aeval_prod_sub_highestWeightCharacter_eq_zero B hC.isLieAbelian d dF m ν' hweight
      hkill hcyc b η hb z

/-- With a Weyl-stable finite weight family, the shifted highest-weight
characters bound the joint generalized central spectrum. -/
theorem exists_eq_highestWeightCharacter_of_tensor_of_centralAction
    (B : SortedWeightBasis H X) (hC : IsSplitCartan H) (hX : IsRealRegular H X)
    (dV : L →ₗ⁅ℂ⁆ Module.End ℂ V) (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F)
    (ν : H →ₗ[ℂ] ℂ)
    (hν : ∀ (c : Z) (v : V), lift ℂ dV (c : U) v = B.highestWeightCharacter hC.isLieAbelian ν c • v)
    (b : Module.Basis I ℂ F) (η : I → H →ₗ[ℂ] ℂ)
    (hb : ∀ i (h : H), dF h (b i) = η i h • b i)
    (hη : ∀ s : rootReflectionGroup H, ∃ e : Equiv.Perm I, ∀ i, η (e i) = s.1 (η i))
    (γ : Z →ₐ[ℂ] ℂ) (hγ : generalizedEigenspace (tensorLieAction dV dF) γ ≠ ⊥) :
    ∃ i, γ = B.highestWeightCharacter hC.isLieAbelian (ν + η i) := by
  classical
  let χ (i : I) := B.highestWeightCharacter hC.isLieAbelian (ν + η i)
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
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hzero
    exact hc i (by simpa [sub_eq_zero] using hi)
  let T := lift ℂ (tensorLieAction dV dF) (z : U)
  have hann : T ^ Fintype.card I = 0 := by
    have hp := aeval_prod_sub_highestWeightCharacter_eq_zero_of_centralAction B hC hX dV dF
      ν hν b η hb hη z
    change Polynomial.aeval T (∏ i : I, (Polynomial.X - Polynomial.C (χ i z))) = 0 at hp
    simpa only [hz, Polynomial.C_0, sub_zero, Finset.prod_const, Finset.card_univ,
      map_pow, Polynomial.aeval_X] using hp
  obtain ⟨v, hv, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hγ
  have hvzero : v ∈ T.maxGenEigenspace 0 :=
    (T.mem_maxGenEigenspace 0 v).mpr ⟨Fintype.card I, by simp only [zero_smul, sub_zero,
      hann, LinearMap.zero_apply]⟩
  have hvγ : v ∈ T.maxGenEigenspace (γ z) := (Submodule.mem_iInf _).mp hv z
  exact hvne (Submodule.disjoint_def.mp (T.disjoint_genEigenspace hγz ⊤ ⊤) v hvγ hvzero)

end Langlands.RealReductive
