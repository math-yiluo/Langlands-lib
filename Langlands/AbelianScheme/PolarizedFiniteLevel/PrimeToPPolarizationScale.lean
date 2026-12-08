import Langlands.AbelianScheme.PolarizedFiniteLevel.AlgebraicallyClosedFieldPolarizationDivisionProof
import Langlands.AbelianScheme.PolarizedFiniteLevel.CanonicalCubicBundleAmpleProof
import Langlands.AbelianScheme.PolarizedFiniteLevel.CubicPolarizationLocus.CubicLaws
import Langlands.AbelianScheme.PolarizedFiniteLevel.CubicPolarizationLocus.PolarizationCriterion
import Langlands.AbelianScheme.PrimeToPDual
import Langlands.AbelianScheme.PrimeToPIsogenyFromInverse

/-! # Positive rational multiples of polarizations with localized coefficients -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.AlgebraicGeometry.Picard
open Langlands.Scheme.Modules

noncomputable section

universe u

namespace Langlands.AbelianScheme.PolarizedFiniteLevel

variable (P : Prerequisites.{u}) {S : Scheme.{u}} [QuasiSeparatedSpace S] [IsLocallyNoetherian S]
  {A : AbelianScheme S} (W : DualWitness A)
  (hu : ∀ k : GroupScheme.Tate.Index (fun _ => True), IsUnit (k.val : Γ(S, ⊤)))

include hu in
/-- An actual homomorphism in the positive rational ray of an actual
polarization is a polarization. -/
theorem DualWitness.isPolarization_of_positive_smul
    {lam mu : A ⟶ W.dual P} (hmu : W.IsPolarization P mu)
    {q : ℚ} (hq : 0 < q) (heq : homToHom0 lam = q • homToHom0 mu) :
    W.IsPolarization P lam := by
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
    apply Tate.ofHom_injective hu A (W.dual P)
    change homToHom0 (q.den • lam) = homToHom0 (k • mu)
    simp only [map_nsmul, heq, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, hqk]
  let L := cubicDiagonalBundle P W mu
  let M : LineBundle A.X.left := ⟨tensorPow L.obj k, tensorPow_isLocallyFreeRankOne _ L k⟩
  have hL : GeometricallyAmpleBundle A L := by
    intro K _ _ t
    let A' := (baseChange t).obj A
    let W' := W.pullback P t
    let f := W.pullbackMap P t W' mu
    let D' := poincareDiagonalBundle A' W'.hasDual (W'.parameterMap P f)
    have hD' : D'.IsAmple := by
      apply poincareDiagonal_isAmple_of_fieldPresentation P K A' W'
      change HasFieldAmpleMumfordPresentation P.preservation P.square P.universality K A'
        W'.hasDual (W'.parameterMap P (W.pullbackMap P t W' mu))
      rw [DualWitness.parameterMap_pullbackMap]
      exact hmu.2 K t
    exact positiveTensorPowerAmple _ D' _ 3 (by decide) hD'
      ⟨((LineBundle.forget _).mapIso (cubicDiagonalBundlePullbackIso P W mu t W')).symm⟩
  have hM : GeometricallyAmpleBundle A M := by
    intro K _ _ t
    let g := pullback.fst A.X.hom t
    exact positiveTensorPowerAmple _ ((LineBundle.pullback g).obj L)
      ((LineBundle.pullback g).obj M) k hk (hL K t) ⟨actualPullbackTensorPowIso g L.obj k⟩
  apply isPolarization_of_nsmul_mumford P A algebraicallyClosedFieldPolarizationDivision
    W lam (6 * q.den) (Nat.mul_pos (by decide) hden) M hM
  rw [show lineBundleMumford P A W M = k • lineBundleMumford P A W L from
      lineBundleMumford_tensorPow P A W L k,
    show lineBundleMumford P A W L = 6 • mu from lineBundleMumford_cubicDiagonal P W mu hmu,
    ← smul_smul, hrel, smul_smul, Nat.mul_comm 6 k]
  exact (smul_smul k (6 : ℕ) mu).symm

variable [ConnectedSpace S]

/-- A localized isomorphism to the dual in the positive rational ray of
an actual polarization defines a prime-to-`p` polarization. The returned
homomorphism has the prescribed rationalization. -/
def DualWitness.primeToPPolarizationOfPositiveSmul
    (p : ℕ) [Fact p.Prime] (htor : TorsionFiniteEtaleStatement.{u})
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : Spec (.of Ω) ⟶ S)
    (e : (CoefficientExtension.of A : PrimeToPCategory p S) ≅ CoefficientExtension.of (W.dual P))
    {mu : A ⟶ W.dual P} (hmu : W.IsPolarization P mu)
    {q : ℚ} (hq : 0 < q) (heq : homPToHom0 p A (W.dual P) e.hom = q • homToHom0 mu) :
    { lam : HomP p A (W.dual P) // W.IsPrimeToPPolarization P p lam ∧
      homPToHom0 p A (W.dual P) lam = q • homToHom0 mu } := by
  let pres := primeToPIsogenyPresentation p htor hu s e
  have hq' : 0 < (pres.denominator : ℚ) * q := by
    apply mul_pos _ hq
    have hn : pres.denominator ≠ 0 := by
      intro hz
      have h := pres.coprime
      rw [hz] at h
      exact (Fact.out : p.Prime).ne_one (by simpa using h)
    exact_mod_cast Nat.pos_of_ne_zero hn
  have hrel := congrArg (homPToHom0 p A (W.dual P)) pres.relation
  rw [homPToHom0_smul, homPToHom0_homToHomP, heq, map_natCast, smul_smul] at hrel
  have hnum := W.isPolarization_of_positive_smul P hu hmu hq' hrel.symm
  exact ⟨e.hom, ⟨e.isIso_hom, pres.denominator, pres.numerator, pres.coprime, hnum,
      pres.isogeny, pres.relation⟩, heq⟩

end Langlands.AbelianScheme.PolarizedFiniteLevel
