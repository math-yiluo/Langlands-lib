import Langlands.Ngo.UnramifiedConstants
import Langlands.Galois.Local.SeparableUnramifiedArithmeticProof
import Langlands.Galois.Local.SeparableHenselian

/-! # Lifting the finite field and its algebraic closure by reduction -/

noncomputable section
set_option autoImplicit false
open IsLocalRing ValuativeRel Polynomial

namespace Langlands.Ngo
open LocalGalois.Separable
universe u

private theorem constants_section (k R : Type u) [Field k] [Finite k] [CommRing R]
    [IsDomain R] [HenselianLocalRing R] [Algebra k R]
    [Algebra k (ResidueField R)] [IsScalarTower k R (ResidueField R)]
    [Algebra.IsIntegral k (ResidueField R)] :
    ∃ l : ResidueField R →+* R, (residue R).comp l = RingHom.id _ ∧
      l.comp (algebraMap k (ResidueField R)) = algebraMap k R := by
  let S := integralClosure k R
  let q : S →+* ResidueField R := (residue R).comp S.val.toRingHom
  have hi : Function.Injective q := by
    apply (injective_iff_map_eq_zero q).mpr
    intro x hx
    by_contra h
    exact ((Algebra.IsIntegral.isIntegral (R := k) x).isUnit h |>.map q).ne_zero hx
  have hs : Function.Surjective q := by
    intro x
    let p := minpoly k x
    have hm : p.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
    have hr : aeval x p = 0 := minpoly.aeval k x
    have hd : aeval x (derivative p) ≠ 0 :=
      (show p.Separable from Algebra.IsSeparable.isSeparable k x).aeval_derivative_ne_zero hr
    have hmap (f : k[X]) : aeval x (f.map (algebraMap k R)) = aeval x f :=
      (aeval_eq_aeval_map (IsScalarTower.algebraMap_eq k R (ResidueField R)).symm f x).symm
    have h := ((HenselianLocalRing.TFAE R).out 1 2).mp (inferInstance : HenselianLocalRing R)
    obtain ⟨a, ha, he⟩ := h
      (p.map (algebraMap k R)) (hm.map _) x ((hmap p).trans hr)
      (by rw [derivative_map, hmap]; exact hd)
    refine ⟨⟨a, show IsIntegral k a from ⟨p, hm, ?_⟩⟩, he⟩
    rw [← eval_map]
    exact ha
  let e := RingEquiv.ofBijective q ⟨hi, hs⟩
  refine ⟨S.val.toRingHom.comp e.symm.toRingHom, RingHom.ext fun x => e.apply_symm_apply x,
    RingHom.ext fun x => ?_⟩
  have he : e (algebraMap k S x) = algebraMap k (ResidueField R) x :=
    (IsScalarTower.algebraMap_apply k R (ResidueField R) x).symm
  exact congrArg S.val ((e.symm_apply_eq).mpr he.symm)

theorem unramifiedConstants : UnramifiedConstantsStatement.{u} := by
  intro k _ _ F _ _ _ _ _
  let R := fixedFieldIntegers F
  let L := ResidueField R
  let i := (integerToFixedField F).comp (algebraMap k ↥𝒪[F])
  let := i.toAlgebra
  let := ((residue R).comp i).toAlgebra
  have : IsScalarTower k R L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : HenselianLocalRing R := fixedFieldIntegersIsHenselian F
  have hint : Algebra.IsIntegral k L := by
    refine ⟨fun x => ?_⟩
    by_cases hx : x = 0
    · rw [hx]; exact isIntegral_zero
    obtain ⟨d, hd, h⟩ := exists_residue_pow_eq_one F hx
    refine IsIntegral.of_pow (Nat.pos_of_ne_zero (teichOrder_ne_zero F hd)) ?_
    rw [h]
    exact isIntegral_one
  have hc : IsAlgClosed L := by
    let := (residueToFixedField F).toAlgebra
    have : IsAlgClosure 𝓀[F] L := fixedFieldResidueIsAlgClosure F
    exact IsAlgClosure.isAlgClosed 𝓀[F]
  refine ⟨⟨hc, inferInstance⟩, fun z => ?_, constants_section k R⟩
  obtain ⟨d, hd, h⟩ := exists_residue_pow_eq_one F z.ne_zero
  exact isOfFinOrder_iff_pow_eq_one.mpr
    ⟨_, Nat.pos_of_ne_zero (teichOrder_ne_zero F hd), Units.ext (by simpa using h)⟩

end Langlands.Ngo
