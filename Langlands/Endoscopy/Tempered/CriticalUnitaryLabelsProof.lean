import Langlands.Endoscopy.Tempered.CriticalUnitaryLabelsStatement
import Langlands.Endoscopy.Tempered.CriticalSatakeProof
import Langlands.Global.Factors.CuspidalSplitCentreUnitaryProof
import Langlands.Global.Factors.CuspidalCommonSplitCentreTwist
import Langlands.Automorphic.CuspidalOperatorUnitaryMultiplicityOneReduction
import Langlands.Automorphic.HeckeTwist.CuspidalSpectralTwist
import Langlands.Automorphic.Unramified.IsobaricSpectralUniqueness

/-! # Twists of the unitary representatives and their spherical spectra -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 3300000
open Filter
open scoped Classical
open Langlands.Global Langlands.Automorphic Langlands.Unramified
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)

namespace Langlands.Endoscopy.Tempered
open Langlands.Stabilization.Global
open PositiveRankCuspidalClass

universe B

namespace UnitaryLabels
variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]

private theorem twist_central {d : ℕ} (S : CuspidalOperatorRealization K d)
    (χ ω : HeckeCharacter K) (hω : S.HasCentralCharacter ω) :
    (S.heckeDeterminantTwist χ).HasCentralCharacter (χ ^ (d + 1) * ω) := by
  change (S.realization.heckeDeterminantTwist _).toFiniteRealization.HasCentralCharacter _
  rw [OperatorRealization.toFiniteRealization_heckeDeterminantTwist]
  exact S.realization.toFiniteRealization.heckeDeterminantTwist_hasCentralCharacter _ ω hω

private theorem twist_unitary {d : ℕ} (S : CuspidalOperatorRealization K d)
    (hS : HasUnitaryCentralCharacter S) (χ : HeckeCharacter K) (hχ : ∀ x, ‖(χ x : ℂ)‖ = 1) :
    HasUnitaryCentralCharacter (S.heckeDeterminantTwist χ) := by
  obtain ⟨ω, hu, hω⟩ := hS
  refine ⟨_, ?_, twist_central S χ ω hω⟩
  intro x
  rw [ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.pow_apply, Units.val_mul,
    Units.val_pow_eq_pow_val, norm_mul, norm_pow, hχ, hu, one_pow, one_mul]

omit [CompactSpace (AdeleQuotient K)] in
private theorem twist_norm (ω : HeckeCharacter K) (hu : ∀ x, ‖(ω x : ℂ)‖ = 1)
    (q : ℚ) (n : ℕ) :
    ‖((HeckeCharacter.normPower K (q : ℂ) ^ n * ω)
        (ideleClassMap K (PositiveRealIdeles.full K (PositiveRealTorus.expUnit 1))) : ℂ)‖ =
      Real.exp ((q : ℝ) * Module.finrank ℚ K) ^ n := by
  rw [ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.pow_apply, Units.val_mul,
    Units.val_pow_eq_pow_val, norm_mul, norm_pow, hu, mul_one]
  have he := NormPowerTwist.normPower_full_expUnit (F := K) (q : ℂ) 1
  change (HeckeCharacter.normPower K (q : ℂ)
    (ideleClassMap K (PositiveRealIdeles.full K (PositiveRealTorus.expUnit 1))) : ℂ) = _ at he
  rw [he, Complex.norm_exp]
  simp

/-- Equality after rational norm twists of unitary central character classes
recovers both the exponent and the original class. -/
theorem recover {r s : ℕ} {S : CuspidalOperatorRealization K r}
    {T : CuspidalOperatorRealization K s}
    (hS : HasUnitaryCentralCharacter S) (hT : HasUnitaryCentralCharacter T) {p q : ℚ}
    (he : ofFixedRank (S.heckeDeterminantTwist (HeckeCharacter.normPower K (p : ℂ))).isoClass =
      ofFixedRank (T.heckeDeterminantTwist (HeckeCharacter.normPower K (q : ℂ))).isoClass) :
    ofFixedRank S.isoClass = ofFixedRank T.isoClass ∧ p = q := by
  have hrs : r = s := Nat.succ.inj (congrArg PositiveRankCuspidalClass.rank he)
  subst s
  have e := ofFixedRank_injective r he
  obtain ⟨f⟩ := (CuspidalOperatorRealization.isoClass_eq_iff _ _).mp e
  obtain ⟨ω, hu, hω⟩ := hS
  obtain ⟨ω', hu', hω'⟩ := hT
  let T' := T.heckeDeterminantTwist (HeckeCharacter.normPower K (q : ℂ))
  have h : HeckeCharacter.normPower K (p : ℂ) ^ (r + 1) * ω =
      HeckeCharacter.normPower K (q : ℂ) ^ (r + 1) * ω' :=
    (T'.realization.existsUnique_hasCentralCharacter T'.irreducible).unique
      (OperatorRealization.Equivalence.hasCentralCharacter f (twist_central S _ ω hω))
      (twist_central T _ ω' hω')
  have hn := twist_norm ω hu p (r + 1)
  rw [h, twist_norm ω' hu', pow_left_inj₀ (Real.exp_pos _).le (Real.exp_pos _).le
    (Nat.succ_ne_zero r), Real.exp_injective.eq_iff] at hn
  have hpos : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hpq : p = q := by exact_mod_cast (mul_right_cancel₀ hpos.ne' hn.symm)
  subst q
  exact ⟨congrArg ofFixedRank (CuspidalCommonSplitCentreTwist.isoClass_eq_of_twist_eq _ e), rfl⟩

private theorem satakeProduct_unit {d : ℕ} (a : ℂˣ) (t : Eigenvalues d) :
    satakeProduct 1 (Eigenvalues.scale a t) = satakeProduct a t := by
  obtain ⟨z, rfl⟩ := Eigenvalues.ofTuple_surjective d t
  rw [Eigenvalues.scale_ofTuple, satakeProduct_tuple, satakeProduct_tuple]
  simp

private theorem satakeProduct_reverse {d : ℕ} (t : Eigenvalues d) :
    (satakeProduct 1 t).reverse = t.eulerPolynomial := by
  obtain ⟨z, rfl⟩ := Eigenvalues.ofTuple_surjective d t
  rw [satakeProduct_tuple, Matrix.reverse_charpoly, ← Eigenvalues.charpolyRev_diagonal]
  simp

omit [CompactSpace (AdeleQuotient K)] in
private theorem shifted_factor {m n : ℕ} (hm : m = n) (w : FinitePlace K) (q : ℚ)
    (M : Matrix (Fin n) (Fin n) ℂ) (t : Eigenvalues m) (h : M.charpoly = satakeProduct 1 t) :
    (Eigenvalues.scale ((HeckeCharacter.normPower K (q : ℂ)).finiteUniformizerValue w)
        t).eulerPolynomial =
      (Matrix.charpoly (((Real.rpow (Ideal.absNorm w.asIdeal) (-(q : ℝ))) : ℂ) • M)).reverse := by
  subst m
  rw [← satakeProduct_reverse, satakeProduct_scale 1 _ t M h,
    NormPowerTwist.finiteUniformizerValue_normPower,
    CuspidalPairEulerConvergence.residueCardinality_eq_absNorm, Real.rpow_eq_pow,
    Complex.ofReal_cpow (by positivity)]
  push_cast
  rfl

variable {F : Type} [Field F] [NumberField F] [Algebra F K] {C : CuspidalData.{B}}
  {N : ℕ} {X : HeckeStage F} {Φ : HeckeParameter X K C N} (L : UnitaryLabels Φ)

include L in
theorem polynomials (χ : HeckeCharacter K) (hχ : ∀ x, ‖(χ x : ℂ)‖ = 1) :
    CuspidalPolynomials Φ χ.finiteUniformizerValue := by
  intro d hd S Q hS
  have hu := cuspidalSplitCentreUnitaryCentralCharacter K d S hS
  obtain ⟨l, he⟩ := L.complete d hd _ (twist_unitary S hu χ hχ)
  let a : Σ m, C.Class m := ⟨d.succPNat, l⟩
  let R := Q.heckeDeterminantTwist χ
  have h₁ : CuspidalOperatorRealization.IsoClass.HasSpectralSystem.{0,0}
      (S.heckeDeterminantTwist χ).isoClass (L.pres a).spectralSystem :=
    ⟨_, L.pres a, he, rfl⟩
  have h₂ : CuspidalOperatorRealization.IsoClass.HasSpectralSystem.{0,0}
      (S.heckeDeterminantTwist χ).isoClass R.spectralSystem := ⟨_, R, rfl, rfl⟩
  refine ⟨l, ?_⟩
  filter_upwards [L.polynomial a, (L.pres a).exceptional.eventually_cofinite_notMem,
    R.exceptional.eventually_cofinite_notMem] with w hp ha hr hw
  refine ⟨(hp ha).1, (hp ha).2.trans ?_⟩
  rw [h₁.eigenvalues_eq h₂ w ha hr]
  exact satakeProduct_unit (χ.finiteUniformizerValue w) (Q.spectralSystem.eigenvalues w hw)

include L in
theorem twists : Nonempty (HeckeEulerBlocks.Twists.{B,0} Φ) := by
  let χ (a : HeckeEulerBlocks.Shift C) := HeckeCharacter.normPower K (a.2 : ℂ)
  let c (a : HeckeEulerBlocks.Shift C) :=
    ofFixedRank ((L.rep a.1).heckeDeterminantTwist (χ a)).isoClass
  have hi : Function.Injective c := by
    intro a b h
    obtain ⟨he, hq⟩ := recover (L.unitary a.1) (L.unitary b.1) (p := a.2) (q := b.2) h
    exact Prod.ext (L.distinct he) hq
  let R (a : HeckeEulerBlocks.Shift C) := (L.pres a.1).heckeDeterminantTwist (χ a)
  refine ⟨⟨⟨c, hi⟩, fun a => Nat.sub_add_cancel a.1.1.pos, fun a => (R a).spectralSystem,
    fun a => ⟨_, R a, rfl, rfl⟩, ?_⟩⟩
  intro a
  filter_upwards [L.polynomial a.1, (L.pres a.1).exceptional.eventually_cofinite_notMem]
    with w hp hw hr
  exact shifted_factor (Nat.sub_add_cancel a.1.1.pos) w a.2 _
    ((L.pres a.1).spectralSystem.eigenvalues w hw) (hp hw).2

end UnitaryLabels

theorem criticalUnitaryLabels : CriticalUnitaryLabelsStatement := by
  intro F _ _ K _ _ _ _ C N X Φ L
  obtain ⟨T⟩ := L.twists
  exact ⟨L.polynomials, ⟨T⟩, T.rigid⟩

end Langlands.Endoscopy.Tempered
