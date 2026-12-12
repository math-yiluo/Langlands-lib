import Langlands.Algebra.HarishChandra.ChevalleyRestriction
import Langlands.Algebra.HarishChandra.CartanPolynomialTranslation
import Langlands.Algebra.HarishChandra.HarishChandraSurjectivity
import Langlands.Representation.RealReductive.HighestWeightTensorSpectrum
import Mathlib.Algebra.Polynomial.Eval.Subring

/-! # Central polynomials for shifted tensor weights -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Algebra.HarishChandra

open UniversalEnvelopingAlgebra

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L} {X : H}

local notation "U" => UniversalEnvelopingAlgebra ℂ L
local notation "Z" => Subalgebra.center ℂ U
local notation "S" => SymmetricAlgebra ℂ H
local notation "tr" => fun a : U => MulOpposite.unop (vermaAntipode a)

/-- The enveloping antipode on the commutative center. -/
def vermaCenterAntipode : Z ≃ₐ[ℂ] Z where
  toFun z := ⟨tr (z : U), vermaAntipode_unop_mem_center z⟩
  invFun z := ⟨tr (z : U), vermaAntipode_unop_mem_center z⟩
  left_inv z := Subtype.ext (vermaAntipode_unop_involutive (z : U))
  right_inv z := Subtype.ext (vermaAntipode_unop_involutive (z : U))
  map_mul' z w := by
    apply Subtype.ext
    change tr ((z : U) * (w : U)) = tr (z : U) * tr (w : U)
    simp only [map_mul, MulOpposite.unop_mul]
    exact (Subalgebra.mem_center_iff.mp (vermaAntipode_unop_mem_center z)) _
  map_add' z w := by
    apply Subtype.ext
    change tr ((z : U) + (w : U)) = tr (z : U) + tr (w : U)
    simp only [map_add, MulOpposite.unop_add]
  commutes' c := by
    apply Subtype.ext
    change tr (algebraMap ℂ U c) = algebraMap ℂ U c
    simp only [AlgHom.commutes, MulOpposite.algebraMap_apply, MulOpposite.unop_op]

section Verma

variable [FiniteDimensional ℂ L]

theorem SortedWeightBasis.highestWeightCharacter_eq_vermaCentralCharacter
    (B : SortedWeightBasis H X) (hC : IsSplitCartan H) (hX : IsRealRegular H X)
    (ν : H →ₗ[ℂ] ℂ) (z : Z) :
    B.highestWeightCharacter hC.isLieAbelian ν z = highestWeightVermaCentralCharacter hC hX ν z := by
  let d := highestWeightVermaLieAction H X ν
  let J := vermaIdeal H X (-ν)
  let m := J.mkQ (1 : U)
  obtain ⟨hkill, hweight, _⟩ := highestWeightVermaLieAction_unit H X ν
  have hm : m ≠ 0 := by
    intro h
    have hmem : algebraMap ℂ U 1 ∈ J := by
      rw [map_one]
      exact (Submodule.Quotient.mk_eq_zero J).mp h
    exact one_ne_zero (eq_zero_of_algebraMap_mem_vermaIdeal hC hX (-ν) 1 hmem)
  have hact := B.lift_apply_eq_highestWeightCharacter_smul hC.isLieAbelian ν d m hkill hweight z
  dsimp only [d] at hact
  rw [lift_highestWeightVermaLieAction, highestWeightVermaAction_center hC hX] at hact
  exact (smul_left_injective ℂ hm hact).symm

private theorem highestWeightCharacter_eq_eval
    (B : SortedWeightBasis H X) (hC : IsSplitCartan H) (hX : IsRealRegular H X)
    (C : WeightBasis H) (hc : Z ≃ₐ[ℂ] reflectionInvariantSubalgebra H)
    (hEval : ∀ (Λ : H →ₗ[ℂ] ℂ) (z : Z),
      (z : U) - algebraMap ℂ U (SymmetricAlgebra.lift Λ (hc z : S)) ∈
        vermaIdeal H X (Λ + C.rho X))
    (ν : H →ₗ[ℂ] ℂ) (z : Z) :
    B.highestWeightCharacter hC.isLieAbelian ν z =
      SymmetricAlgebra.lift (-(ν + C.rho X)) (hc (vermaCenterAntipode z) : S) := by
  rw [B.highestWeightCharacter_eq_vermaCentralCharacter hC hX]
  apply eq_of_sub_mem_vermaIdeal hC hX (-ν) (tr (z : U))
    (antipode_sub_mem_vermaIdeal_centralCharacter hC hX ν z)
  have h := hEval (-(ν + C.rho X)) (vermaCenterAntipode z)
  rw [show -(ν + C.rho X) + C.rho X = -ν by abel] at h
  exact h

end Verma

variable {I : Type*} [Fintype I]

/-- The polynomial with one factor for each translation of a Cartan polynomial by a weight. -/
def weightShiftPolynomial (η : I → H →ₗ[ℂ] ℂ) (p : S) : Polynomial S :=
  ∏ i : I, (Polynomial.X - Polynomial.C (symmetricTranslate (-η i) p))

private theorem map_weightShiftPolynomial (η : I → H →ₗ[ℂ] ℂ) (p : S) (Λ : H →ₗ[ℂ] ℂ) :
    (weightShiftPolynomial η p).map (SymmetricAlgebra.lift Λ).toRingHom =
      ∏ i : I, (Polynomial.X - Polynomial.C (SymmetricAlgebra.lift (Λ - η i) p)) := by
  simp [weightShiftPolynomial, Polynomial.map_prod, sub_eq_add_neg]

theorem weightShiftPolynomial_coeff_mem_reflectionInvariantSubalgebra
    (η : I → H →ₗ[ℂ] ℂ) (p : S) (hp : p ∈ reflectionInvariantSubalgebra H)
    (hη : ∀ s : rootReflectionGroup H, ∃ e : Equiv.Perm I, ∀ i, η (e i) = s.1 (η i))
    (n : ℕ) : (weightShiftPolynomial η p).coeff n ∈ reflectionInvariantSubalgebra H := by
  intro s Λ
  obtain ⟨e, he⟩ := hη s
  have hmap :
      (weightShiftPolynomial η p).map (SymmetricAlgebra.lift (s.1 Λ)).toRingHom =
        (weightShiftPolynomial η p).map (SymmetricAlgebra.lift Λ).toRingHom := by
    rw [map_weightShiftPolynomial, map_weightShiftPolynomial]
    rw [← Equiv.prod_comp e (fun i => Polynomial.X -
      Polynomial.C (SymmetricAlgebra.lift (s.1 Λ - η i) p))]
    apply Finset.prod_congr rfl
    intro i _
    rw [he i, ← map_sub, hp s]
  simpa only [Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using
    congrArg (fun q : Polynomial ℂ => q.coeff n) hmap

/-- A Weyl-stable finite weight family gives a polynomial over the enveloping center
whose specialization at every highest-weight character is the product over the shifts. -/
theorem exists_centerPolynomial_map_highestWeightCharacter [FiniteDimensional ℂ L]
    (B : SortedWeightBasis H X) (hC : IsSplitCartan H) (hX : IsRealRegular H X)
    (η : I → H →ₗ[ℂ] ℂ)
    (hη : ∀ s : rootReflectionGroup H, ∃ e : Equiv.Perm I, ∀ i, η (e i) = s.1 (η i))
    (z : Z) :
    ∃ P : Polynomial Z, ∀ ν : H →ₗ[ℂ] ℂ,
      P.map (B.highestWeightCharacter hC.isLieAbelian ν).toRingHom =
        ∏ i : I, (Polynomial.X - Polynomial.C (B.highestWeightCharacter hC.isLieAbelian
          (ν + η i) z)) := by
  obtain ⟨hc, hEval⟩ := harishChandraIsomorphism_of_chevalley chevalleyRestriction L H hC
  obtain ⟨C⟩ := hC.nonempty_weightBasis
  let e := (vermaCenterAntipode (L := L)).trans hc
  let g : Z →+* S := ((reflectionInvariantSubalgebra H).val.comp e.toAlgHom).toRingHom
  let p : S := g z
  have hp : p ∈ reflectionInvariantSubalgebra H := (e z).2
  have hcoeff : ∀ n, (weightShiftPolynomial η p).coeff n ∈ g.range := by
    intro n
    let c : reflectionInvariantSubalgebra H :=
      ⟨_, weightShiftPolynomial_coeff_mem_reflectionInvariantSubalgebra η p hp hη n⟩
    refine ⟨e.symm c, ?_⟩
    change (e (e.symm c) : S) = (c : S)
    rw [AlgEquiv.apply_symm_apply]
  obtain ⟨P, hP⟩ := (Polynomial.mem_map_range g).mpr hcoeff
  refine ⟨P, fun ν => ?_⟩
  have heval (ν' : H →ₗ[ℂ] ℂ) (c : Z) :
      SymmetricAlgebra.lift (-(ν' + C.rho X)) (g c) =
        B.highestWeightCharacter hC.isLieAbelian ν' c :=
    (highestWeightCharacter_eq_eval B hC hX C hc (hEval C X hX) ν' c).symm
  have hχ : (SymmetricAlgebra.lift (-(ν + C.rho X))).toRingHom.comp g =
      (B.highestWeightCharacter hC.isLieAbelian ν).toRingHom := by
    ext c
    exact heval ν c
  rw [← hχ, ← Polynomial.map_map, show P.map g = weightShiftPolynomial η p from hP]
  rw [map_weightShiftPolynomial]
  apply Finset.prod_congr rfl
  intro i _
  have hadd : -(ν + C.rho X) - η i = -(ν + η i + C.rho X) := by abel
  rw [hadd, heval]

end Langlands.Algebra.HarishChandra
