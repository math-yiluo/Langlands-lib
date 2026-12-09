import Langlands.AbelianScheme.AwayIsogenyPresentation
import Langlands.AbelianScheme.PolarizedFiniteLevel.AlgebraicallyClosedFieldPolarizationDivisionProof
import Langlands.AbelianScheme.PolarizedFiniteLevel.CanonicalCubicBundleAmpleProof
import Langlands.AbelianScheme.PolarizedFiniteLevel.CubicPolarizationLocus.CubicLaws
import Langlands.AbelianScheme.PolarizedFiniteLevel.CubicPolarizationLocus.PolarizationCriterion
import Langlands.AbelianScheme.PolarizedFiniteLevel.PolarizationDoublingDivisionProof
import Langlands.AbelianScheme.PrimeToPDual
import Langlands.AlgebraicGeometry.Picard.DualPullbackPolarization

/-! # Localized pullback and positivity of actual polarizations -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules

universe u

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section

namespace Langlands.AbelianScheme

variable {S : Scheme.{u}} {p : ℕ} [Fact p.Prime] {A B C : AbelianScheme S}

/-- Localized isogenies are closed under composition. -/
theorem IsPrimeToPQuasiIsogeny.comp {f : HomP p A B} {g : HomP p B C}
    (hf : IsPrimeToPQuasiIsogeny p f) (hg : IsPrimeToPQuasiIsogeny p g) :
    IsPrimeToPQuasiIsogeny p (compP p A B C f g) := by
  refine IsPrimeToPQuasiIsogeny.of_compP (g := compP p C B A hg.invP hf.invP) ?_ ?_
  · rw [compP_assoc, ← compP_assoc p g hg.invP hf.invP, hg.compP_invP, idP_compP, hf.compP_invP]
  · rw [compP_assoc, ← compP_assoc p hf.invP f g, hf.invP_compP, idP_compP, hg.invP_compP]

namespace PolarizedFiniteLevel

variable (P : Prerequisites.{u}) (WA : DualWitness A) (WB : DualWitness B)

/-- The dual of a localized isogeny is invertible in the localized category. -/
theorem DualWitness.isPrimeToPQuasiIsogeny_dualP {f : HomP p A B}
    (hf : IsPrimeToPQuasiIsogeny p f) :
    IsPrimeToPQuasiIsogeny p (WA.dualP P p WB f) := by
  refine IsPrimeToPQuasiIsogeny.of_compP (g := WB.dualP P p WA hf.invP) ?_ ?_
  · rw [← DualWitness.dualP_compP, hf.invP_compP, DualWitness.dualP_idP]
  · rw [← DualWitness.dualP_compP, hf.compP_invP, DualWitness.dualP_idP]

/-- An actual homomorphism in the positive rational ray of an actual
polarization is a polarization. -/
theorem DualWitness.isPolarization_of_positive_rational_multiple
    [QuasiSeparatedSpace S] [IsLocallyNoetherian S]
    {lam mu : A ⟶ WA.dual P} (hmu : WA.IsPolarization P mu)
    {q : ℚ} (hq : 0 < q) (heq : homToHom0 lam = q • homToHom0 mu) :
    WA.IsPolarization P lam := by
  let k := q.num.toNat
  have hnum := Rat.num_pos.mpr hq
  have hk : 0 < k := by omega
  have hden : 0 < q.den := q.den_pos
  have hqdef : ((q.num : ℤ) : ℚ) / q.den = q := by
    rw [← Int.cast_natCast, ← Rat.divInt_eq_div, Rat.num_divInt_den]
  have hqk : (q.den : ℚ) * q = (k : ℚ) := by
    rw [mul_comm, (eq_div_iff (Nat.cast_ne_zero.mpr hden.ne')).mp hqdef.symm]
    exact_mod_cast (Int.toNat_of_nonneg hnum.le).symm
  have hrel : q.den • lam = k • mu := by
    have h0 : homToHom0 (q.den • lam) = homToHom0 (k • mu) := by
      simp only [map_nsmul, heq, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, hqk]
    obtain ⟨a, ha, he⟩ :=
      (Rationalization.ofHom_eq_iff_exists_zsmul_eq (q.den • lam) (k • mu)).mp h0
    apply nsmul_hom_injective (Int.natAbs_pos.mpr ha)
    have hz : a • (q.den • lam - k • mu) = 0 := by rw [smul_sub, he, sub_self]
    simpa only [smul_sub, sub_eq_zero] using natAbs_nsmul_eq_zero.mpr hz
  let L := cubicDiagonalBundle P WA mu
  let M : LineBundle A.X.left := ⟨tensorPow L.obj k, tensorPow_isLocallyFreeRankOne _ L k⟩
  have hL : GeometricallyAmpleBundle A L := by
    intro K _ _ t
    let A' := (baseChange t).obj A
    let W' := WA.pullback P t
    let f := WA.pullbackMap P t W' mu
    let D' := poincareDiagonalBundle A' W'.hasDual (W'.parameterMap P f)
    have hD' : D'.IsAmple := by
      apply poincareDiagonal_isAmple_of_fieldPresentation P K A' W'
      change HasFieldAmpleMumfordPresentation P.preservation P.square P.universality K A'
        W'.hasDual (W'.parameterMap P (WA.pullbackMap P t W' mu))
      rw [DualWitness.parameterMap_pullbackMap]
      exact hmu.2 K t
    exact positiveTensorPowerAmple _ D' _ 3 (by decide) hD'
      ⟨((LineBundle.forget _).mapIso (cubicDiagonalBundlePullbackIso P WA mu t W')).symm⟩
  have hM : GeometricallyAmpleBundle A M := by
    intro K _ _ t
    let g := pullback.fst A.X.hom t
    exact positiveTensorPowerAmple _ ((LineBundle.pullback g).obj L)
      ((LineBundle.pullback g).obj M) k hk (hL K t) ⟨actualPullbackTensorPowIso g L.obj k⟩
  apply isPolarization_of_nsmul_mumford P A algebraicallyClosedFieldPolarizationDivision
    WA lam (6 * q.den) (Nat.mul_pos (by decide) hden) M hM
  rw [show lineBundleMumford P A WA M = k • lineBundleMumford P A WA L from
      lineBundleMumford_tensorPow P A WA L k,
    show lineBundleMumford P A WA L = 6 • mu from lineBundleMumford_cubicDiagonal P WA mu hmu,
    ← smul_smul, hrel, smul_smul, Nat.mul_comm 6 k]
  exact (smul_smul k (6 : ℕ) mu).symm

variable [IsLocallyNoetherian S] [ConnectedSpace S]
    (hu : ∀ n : GroupScheme.Tate.Index (fun n => n.Coprime p),
      IsUnit (n.val : Γ(S, ⊤)))
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s : Spec (CommRingCat.of Ω) ⟶ S)

include hu s in
/-- Pulling a localized polarization back by a localized isogeny gives a localized
polarization over the same base. -/
theorem DualWitness.isPrimeToPPolarization_pullbackP {f : HomP p A B}
    (hf : IsPrimeToPQuasiIsogeny p f) {lam : HomP p B (WB.dual P)}
    (hlam : WB.IsPrimeToPPolarization P p lam) :
    WA.IsPrimeToPPolarization P p (WA.pullbackP P p WB f lam) := by
  let e := primeToPIsogenyPresentationOfAway hu s hf
  obtain ⟨hlamIso, N, mu, hN, hmu, _, hrel⟩ := hlam
  let m := e.numerator
  let nu := m ≫ mu ≫ WA.map P WB m
  have hdual : IsPrimeToPQuasiIsogeny p (homToHomP p (WA.map P WB m)) := by
    rw [← DualWitness.dualP_homToHomP]
    apply WA.isPrimeToPQuasiIsogeny_dualP P WB
    obtain ⟨v, hv⟩ := PrimeLocalIntegers.isUnit_natCast p e.coprime
    rw [show homToHomP p m = _ from e.relation.symm, ← hv]
    exact hf.unit_smul v
  have hnu : WA.IsPolarization P nu :=
    isPolarization_integralDualPullbackHom P.preservation P.square P.universality
      P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability
      WA.hasDual WB.hasDual WA.geometry WB.geometry WA.inverseBundle WA.evaluation
      WB.inverseBundle WB.evaluation m e.isogeny.1
      (isPrimeToPIsogeny_of_homToHomP hu s _ hdual).1 mu hmu
  have hcomp : IsPrimeToPQuasiIsogeny p (WA.pullbackP P p WB f lam) :=
    (hf.comp hlamIso).comp (WA.isPrimeToPQuasiIsogeny_dualP P WB hf)
  let d := e.denominator ^ 2 * N
  have hd : d.Coprime p := (e.coprime.pow_left 2).mul_left hN
  have hrel' : (d : PrimeLocalIntegers p) • WA.pullbackP P p WB f lam = homToHomP p nu := by
    change _ = homToHomP p (m ≫ mu ≫ WA.map P WB m)
    rw [← compP_homToHomP, ← compP_homToHomP, ← compP_assoc, ← DualWitness.dualP_homToHomP,
      show homToHomP p m = _ from e.relation.symm, ← hrel]
    simp only [DualWitness.pullbackP, map_smul, LinearMap.smul_apply, smul_smul,
      d, Nat.cast_mul, pow_two]
    ac_rfl
  have hnuIso : IsPrimeToPQuasiIsogeny p (homToHomP p nu) := by
    obtain ⟨v, hv⟩ := PrimeLocalIntegers.isUnit_natCast p hd
    rw [← hrel', ← hv]
    exact hcomp.unit_smul v
  exact ⟨hcomp, d, nu, hd, hnu, isPrimeToPIsogeny_of_homToHomP hu s _ hnuIso, hrel'⟩

omit [ConnectedSpace S] in
/-- An actual map whose localization is a positive multiple of a localized
polarization is a polarization. -/
theorem DualWitness.isPolarization_of_homToHomP_eq_positive_smul
    {mu : A ⟶ WA.dual P} {lam : HomP p A (WA.dual P)}
    (hlam : WA.IsPrimeToPPolarization P p lam)
    {r : PrimeLocalIntegers p} (hr : 0 < PrimeLocalIntegers.toRat p r)
    (hmu : homToHomP p mu = r • lam) :
    WA.IsPolarization P mu := by
  obtain ⟨_, N, nu, hN, hnu, _, hrel⟩ := hlam
  let q := PrimeLocalIntegers.toRat p r / N
  have hN0 : (0 : ℚ) < N := by
    exact_mod_cast Nat.pos_of_ne_zero (PrimeLocalIntegers.ne_zero_of_coprime p hN)
  apply WA.isPolarization_of_positive_rational_multiple P hnu (div_pos hr hN0)
  have hrel0 := congrArg (homPToHom0 p A (WA.dual P)) hrel
  rw [homPToHom0_smul, homPToHom0_homToHomP, map_natCast] at hrel0
  have he := congrArg (homPToHom0 p A (WA.dual P)) hmu
  rw [homPToHom0_homToHomP, homPToHom0_smul] at he
  rw [he, ← hrel0, smul_smul, show q * (N : ℚ) = PrimeLocalIntegers.toRat p r from
    div_mul_cancel₀ _ hN0.ne']

#print axioms IsPrimeToPQuasiIsogeny.comp
#print axioms DualWitness.isPrimeToPQuasiIsogeny_dualP
#print axioms DualWitness.isPolarization_of_positive_rational_multiple
#print axioms DualWitness.isPrimeToPPolarization_pullbackP
#print axioms DualWitness.isPolarization_of_homToHomP_eq_positive_smul

end PolarizedFiniteLevel

end Langlands.AbelianScheme
