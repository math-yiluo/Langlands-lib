import Langlands.Algebra.EnvelopingCenterShiftPairing
import Langlands.Automorphic.GroupSchemeInvariantFormsComparison
import Langlands.Global.AdelicEisensteinCenterPolynomial
import Langlands.Global.AdelicEisensteinCentralCovariance
import Langlands.Global.AdelicEisensteinConstantTermDecayReduction
import Langlands.Global.AdelicProperParabolicCentreDirection
import Langlands.Global.AdelicSplitCentreEnvelopingPairing

/-! # The infinitesimal-character argument for the norm-one Eisenstein pairing -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory Set
open scoped CategoryTheory.MonObj ContDiff Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints
  InfiniteAdelicGroupPoints RestrictionSplitCentre Langlands.Analysis.Meromorphic
  Langlands.Algebra Langlands.Algebra.EnvelopingCharacterShift

section CentralInvariance

variable {F : Type} [Field F] [NumberField F]
  {G P M : GroupScheme (Spec (CommRingCat.of F))}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {l : M ⟶ P} {a : A.toGrp ⟶ M}
  (r : ParabolicRootPresentation p l a)
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
  (hG : IsConnectedReductive G) {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact p K)

include hG in
/-- At a relative imaginary parameter the continued series is invariant under
translation by the ambient positive split centre. -/
theorem eisensteinContinuation_relative_splitCentreInvariant
    {φ : AdelicGroupPoints F G → ℂ} (hφ : IsSplitComponentEquivariant p l φ)
    {E : ComplexCharacterParameter F P → AdelicGroupPoints F G → ℂ}
    {D : Set (ComplexCharacterParameter F P)}
    (hE : ∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) D)
    (hreg : ∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam → E lam = hK.eisensteinSeries φ lam)
    {x : RealCharacterParameter F P} (hx : x ∈ relativeParameterSpace (F := F) p)
    (hxD : imaginaryParameter F P x ∈ D) :
    ∀ z ∈ canonicalSubgroup F G, ∀ g,
      E (imaginaryParameter F P x) (g * z) = E (imaginaryParameter F P x) g := by
  intro z hz g
  rw [(Subgroup.mem_center_iff.mp (canonicalSubgroup_le_center F G hz) g)]
  rw [canonicalSubgroup_eq_imageSubgroup F G] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  let T := canonicalTorus F G
  let i := canonicalComponent F G
  let hi := (isSplitComponent_canonicalComponent F G).isCentralSplitTorus
  have hI : IsClosedSubgroup (𝟙 G) := by
    change IsClosedImmersion (𝟙 G.X.left)
    infer_instance
  let j := r.intermediateCentralFactor (𝟙 G) hI (l ≫ p) (Category.comp_id _) i hi.isCentral
  have hj : j ≫ l ≫ p = i :=
    r.intermediateCentralFactor_comp (𝟙 G) hI (l ≫ p) (Category.comp_id _) i hi.isCentral
  let tPos : PositiveRealTorus.intrinsicSubgroup F T := ⟨t, ht⟩
  change E (imaginaryParameter F P x) (PositiveRealTorus.positivePointMap F G T i tPos * g) = _
  have hZ := hi.isSplitSubtorus.1
  rw [eisensteinContinuation_splitCentre_mul hK r hA hT hG hφ hE hreg hZ hi.isCentral j hj tPos hxD]
  have htP : map F P G p (map F T.toGrp P (j ≫ l) t) ∈ canonicalSubgroup F G := by
    rw [← map_comp_apply_of_hom, Category.assoc, hj, canonicalSubgroup_eq_imageSubgroup F G]
    exact ⟨t, ht, rfl⟩
  have hx' : realParameterPairing F P x (characterLog F P (map F T.toGrp P (j ≫ l) t)) = 0 := by
    simp only [relativeParameterSpace, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.flip_apply] at hx
    exact hx _ htP
  rw [parameterPower_parameterRestrict, parameterPower,
    ConstantTermDecay.complexParameterPairing_imaginaryParameter, hx',
    Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]

end CentralInvariance

section Pairing

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {N d : ℕ} {rho : MatrixRepresentation G (Fin N)}
  (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

local notation "A" => AdelicGroupPoints F G
local notation "S" => FinitePlotSmoothRationalFunctions F G
local notation "UG" => AdelicEnvelopingAlgebra F G hsmooth
local notation "act" => adelicEnvelopingAction F G hsmooth hcalc
local notation "nu" => normOneRationalQuotientHaarMeasure F G

private theorem normOnePairing_eq_zero_of_centerPolynomial (hG : IsConnectedReductive G)
    (hrho : IsClosedSubgroup rho) (f g : S)
    (hf : ∀ z ∈ canonicalSubgroup F G, ∀ x, evaluate F G f.val (x * z) = evaluate F G f.val x)
    (hg : ∀ z ∈ canonicalSubgroup F G, ∀ x, evaluate F G g.val (x * z) = evaluate F G g.val x)
    (hint : ∀ u v : UG, Integrable (fun q =>
      normOnePairingSlice (1 : A) (act u f) q * star (normOnePairingSlice (1 : A) (act v g) q)) nu)
    (k : ℕ) (hk : 0 < k) (c : ℕ → ℂ) (hc : c 0 ≠ 0)
    (z : AdelicEnvelopingCenter F G hsmooth) :
    let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    let := smoothChartedSpace F G hsmooth
    let := smoothLieGroup F G hsmooth
    let : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3) (InfiniteAdelicGroupPoints F G) :=
      LieGroup.of_le (n := ∞) (by simp)
    let L := GroupLieAlgebra 𝓘(ℝ, smoothModel F d) (InfiniteAdelicGroupPoints F G)
    act (envelopingFormalAdjoint (L := L) z.val) g = 0 →
    (∑ i ∈ Finset.range k, c i • act (z.val ^ i) f = 0) →
    (∫ q, normOnePairingSlice (1 : A) f q * star (normOnePairingSlice (1 : A) g q) ∂nu) = 0 := by
  intro _ _ _ _ L hz hsum
  let p := normOnePairingSlice (1 : A)
  let B (u : UG) := ∫ q, p (act u f) q * star (p g q) ∂nu
  have hI (u : UG) : Integrable (fun q => p (act u f) q * star (p g q)) nu := by
    simpa only [map_one, Module.End.one_apply] using hint u 1
  have hB (i : ℕ) (hi : i ≠ 0) : B (z.val ^ i) = 0 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    have hAdj := splitCentreEnvelopingPairing hG rho hsmooth hcalc hrho
      (1 : Subgroup.center A) f g hf hg hint (z.val ^ (j + 1))
    change B (z.val ^ (j + 1)) =
      ∫ q, p f q * star (p (act (envelopingFormalAdjoint (L := L) (z.val ^ (j + 1))) g) q) ∂nu at hAdj
    rw [pow_succ', envelopingFormalAdjoint_mul, map_mul, Module.End.mul_apply, hz, map_zero] at hAdj
    simpa only [pow_succ', map_zero, Pi.zero_apply, star_zero, mul_zero, integral_zero] using hAdj
  have heq : ∑ i ∈ Finset.range k, c i * B (z.val ^ i) = 0 := by
    calc
      _ = ∫ q, ∑ i ∈ Finset.range k, c i * (p (act (z.val ^ i) f) q * star (p g q)) ∂nu := by
        rw [integral_finsetSum _ fun i _ => (hI (z.val ^ i)).const_mul _]
        simp only [B, integral_const_mul]
      _ = ∫ q, p (∑ i ∈ Finset.range k, c i • act (z.val ^ i) f) q * star (p g q) ∂nu := by
        apply integral_congr_ae
        exact ae_of_all _ fun q => by
          simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Finset.sum_mul, mul_assoc]
      _ = 0 := by rw [hsum]; simp
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hk)
    (fun i _ hi => by rw [hB i hi, mul_zero]), pow_zero] at heq
  have hzero := (mul_eq_zero.mp heq).resolve_left hc
  simpa only [B, p, map_one, Module.End.one_apply] using hzero

end Pairing

/-- For relative imaginary parameters of a proper standard parabolic, the norm-one
pairing with a centre-finite split-centre-invariant test vanishes. The analytic inputs
are integrability of the paired translates and continuity of the scalar pairing. -/
def ProperEisensteinRelativeOrthogonalityStatement : Prop :=
  ParabolicLeviCenterRestrictionStatement.{0} → EisensteinMeromorphicContinuationStatement.{0} →
  ∀ (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (fam : StandardParabolicFamily F G) (P : StandardIndex F G fam.i fam.ν),
    P ≠ fam.top →
    ∀ [IsClosedImmersion (fam.p P).hom.hom.left]
      (r : ParabolicRootPresentation (fam.p P) (fam.l P) (fam.a P))
      [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
      [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
      (hA : IsSplitTorus (fam.A P).toGrp) (hT : IsSplitTorus r.data.T.toGrp)
      (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact (fam.p P) K),
    IsMaximalCompactSubgroup F G K →
    ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N)), 0 < N → IsClosedSubgroup rho →
    ∀ (hsmooth : SmoothOfRelativeDimension d G.X.hom)
      (hcalc : AdelicDifferentialCommutator F G hsmooth) (φ : AdelicGroupPoints F G → ℂ),
    IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc
      (fam.p P) (fam.iU P) (fam.l P) φ →
    ∀ (E : ComplexCharacterParameter F (fam.P P) → AdelicGroupPoints F G → ℂ)
      (D : Set (ComplexCharacterParameter F (fam.P P))),
    Set.range (imaginaryParameter F (fam.P P)) ⊆ D →
    (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) D) →
    (∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam → E lam = hK.eisensteinSeries φ lam) →
    ∀ {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) (fam.p P))
      (f : (Fin n → ℝ) → FinitePlotSmoothRationalFunctions F G)
      (g : FinitePlotSmoothRationalFunctions F G),
    (∀ x, evaluate F G (f x).val = E (imaginaryParameter F (fam.P P) (e x).val)) →
    (∀ a ∈ canonicalSubgroup F G, ∀ x, evaluate F G g.val (x * a) = evaluate F G g.val x) →
    IsAdelicCenterFinite F G hsmooth hcalc g →
    let p := normOnePairingSlice (1 : AdelicGroupPoints F G)
    let act := adelicEnvelopingAction F G hsmooth hcalc
    let nu := normOneRationalQuotientHaarMeasure F G
    (∀ x u v, Integrable (fun q => p (act u (f x)) q * star (p (act v g) q)) nu) →
    Continuous (fun x => ∫ q, p (f x) q * star (p g q) ∂nu) →
    ∀ x, (∫ q, p (f x) q * star (p g q) ∂nu) = 0

set_option maxHeartbeats 3000000 in
theorem properEisensteinRelativeOrthogonality : ProperEisensteinRelativeOrthogonalityStatement := by
  classical
  intro hCenter hMero F _ _ G _ _ _ fam P hP _ r _ _ _ hA hT K hK hmax
    N d rho hN hrho hsmooth hcalc φ hφ E D hD hE hreg n e f g hf hg hfin p act nu hint hc
  let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  let : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3) (InfiniteAdelicGroupPoints F G) :=
    LieGroup.of_le (n := ∞) (by simp)
  let := smoothChartedSpace F (fam.M P) (fam.leviSmooth P)
  let := smoothLieGroup F (fam.M P) (fam.leviSmooth P)
  let : LieGroup 𝓘(ℝ, smoothModel F (fam.leviDim P)) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F (fam.M P)) := LieGroup.of_le (n := ∞) (by simp)
  let L := GroupLieAlgebra 𝓘(ℝ, smoothModel F d) (InfiniteAdelicGroupPoints F G)
  let ZG := AdelicEnvelopingCenter F G hsmooth
  let ZM := AdelicEnvelopingCenter F (fam.M P) (fam.leviSmooth P)
  let Rel := relativeParameterSpace (F := F) (fam.p P)
  let lam (x : Fin n → ℝ) := imaginaryParameter F (fam.P P) (e x).val
  have hlam (x : Fin n → ℝ) : lam x ∈ D := hD ⟨(e x).val, rfl⟩
  obtain ⟨transfer, J, htransfer, hJ, hbr, hpoly⟩ :=
    eisensteinCenterPolynomial hCenter hMero F G fam P r hA hT K hK hmax rho hN hrho
      hsmooth hcalc φ hφ.1 E D hE hreg
  let : Module.Finite ℂ (ZM ⧸ J) := hJ
  obtain ⟨y, shiftValue, hnz, hshift⟩ := properParabolicCentreDirection F G fam P hP
  obtain ⟨I, hI, hkill⟩ :=
    (isAdelicCenterFinite_iff_exists_ideal F G hsmooth hcalc g).mp hfin
  let : Module.Finite ℂ (ZG ⧸ I) :=
    (Module.Finite.equiv_iff (Submodule.Quotient.restrictScalarsEquiv ℂ I)).mp hI
  let adj := envelopingCenterFormalAdjoint (L := L)
  let Iadj := I.comap adj.toRingHom
  have hIadj : Module.Finite ℂ (ZG ⧸ Iadj) :=
    quotientFinite_comap_envelopingCenterFormalAdjoint (L := L) I
  let shift : (Fin n → ℝ) →L[ℝ] ℂ :=
    ((shiftValue.restrictScalars ℝ).comp ((imaginaryParameter F (fam.P P)).comp
      (Rel.subtype.comp e.toLinearMap))).toContinuousLinearMap
  have hshiftne : shift ≠ 0 := by
    obtain ⟨x, hx⟩ := hnz
    intro hzero
    apply hx
    have h := DFunLike.congr_fun hzero (e.symm x)
    change shiftValue (lam (e.symm x)) = 0 at h
    simpa only [lam, LinearEquiv.apply_symm_apply] using h
  let π : ZM →ₐ[ℂ] ZM ⧸ J := Ideal.Quotient.mkₐ ℂ J
  let theta (x : Fin n → ℝ) : ZM →ₐ[ℂ] ZM ⧸ J :=
    π.comp (centerShift (plotSmoothCharacterDifferential F (fam.M P) (fam.leviSmooth P)
      (leviParameterCharacter F (fam.l P) (lam x))) (hbr (lam x)))
  have htheta (x : Fin n → ℝ) : theta x y = π y + algebraMap ℂ (ZM ⧸ J) (shift x) := by
    change π (centerShift _ (hbr (lam x)) y) = _
    rw [hshift (lam x) (hbr (lam x)), map_add, AlgHom.commutes]
    rfl
  have hd := dense_exists_mem_ideal_shift_eq_one transfer htransfer Iadj hIadj y (π y)
    shift hshiftne theta htheta
  obtain ⟨m, ⟨ec⟩⟩ := exists_complexParameterEquiv fam.connectedReductive r.isCompatible.parabolic
  have hclosed : IsClosed {x | (∫ q, p (f x) q * star (p g q) ∂nu) = 0} :=
    isClosed_eq hc continuous_const
  have hvanish : {x | ∃ z ∈ Iadj, theta x (transfer z) = 1} ⊆
      {x | (∫ q, p (f x) q * star (p g q) ∂nu) = 0} := by
    rintro x ⟨z, hz, hone⟩
    obtain ⟨k, c, hk, -, hc0, hann⟩ := hpoly z ec
    let s := ec.symm (lam x)
    have hs : ec s = lam x := ec.apply_symm_apply _
    have heq : Ideal.Quotient.mk J (centerShift
        (plotSmoothCharacterDifferential F (fam.M P) (fam.leviSmooth P)
          (leviParameterCharacter F (fam.l P) (ec s))) (hbr (ec s)) (transfer z)) = 1 := by
      rw [hs]
      exact hone
    obtain ⟨v, hv, hpol⟩ := hann s (hs.symm ▸ hlam x)
    have hvf : v = f x := by
      apply finitePlotSmoothEvaluation_injective F G
      change evaluate F G v.val = evaluate F G (f x).val
      rw [hv, hs, hf x]
    rw [hvf] at hpol
    have hfC : ∀ z ∈ canonicalSubgroup F G, ∀ a,
        evaluate F G (f x).val (a * z) = evaluate F G (f x).val a := by
      rw [hf x]
      exact eisensteinContinuation_relative_splitCentreInvariant r hA hT fam.connectedReductive hK
        hφ.2.1 hE hreg (e x).property (hlam x)
    exact normOnePairing_eq_zero_of_centerPolynomial hsmooth hcalc fam.connectedReductive hrho
      (f x) g hfC hg (hint x) k hk (fun i => c i s) (hc0 s heq) z (hkill (adj z) hz) hpol
  intro x
  exact (hclosed.closure_subset_iff.mpr hvanish) (hd x)

end Langlands.Global
