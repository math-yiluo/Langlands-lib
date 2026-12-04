import Langlands.Global.AdelicRelativeCorootIwasawaMeasure
import Langlands.Global.AdelicCharacteristicShellCoordinates
import Langlands.Global.AdelicSpectralIntegralLeviTest
import Langlands.Global.AdelicParabolicPacketUnfolding
import Langlands.Automorphic.GroupSchemeSliceAdelicGrowthReduction
import Langlands.Global.EisensteinConstantTerm.UnfoldingAdelic
import Langlands.Global.EisensteinConstantTerm.Points

/-! # The Levi pairing on an unfolded parabolic quotient -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ComplexConjugate

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints ParabolicIwasawaMeasure PositiveRealTorus
  Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p fam.bot) K)

local notation "A" => AdelicGroupPoints F G
local notation "M" => fam.M J
local notation "p" => fam.p J
local notation "l" => fam.l J
local notation "u" => fam.iU J
local notation "a" => fam.a J
local notation "leviMap" => map F M G (l ≫ p)
local notation "U" => SubgroupFunctor.range (u ≫ p)
local notation "N" => AdelicSubgroupPoints.adelicPoints F G U
local notation "ΓN" => AdelicSubgroupPoints.rationalSubgroup F G U
local notation "ΓM" => rationalNormOneSubgroup F M
local notation "M₁" => normOneSubgroup F M
local notation "B" => relativePositiveSubgroup (l ≫ p) a
local notation "ΓP" => parabolicRationalNormOneSubgroup p
local notation "QP" => LeftCosetSpace ΓP
local notation "dP" => LeftCosetSpace.haarQuotientMeasure ΓP (isDiscrete_parabolicRationalNormOneSubgroup p)
local notation "dN" => AdelicSubgroupPoints.normalizedHaarMeasure F G U
local notation "dK" => compactHaarProbability F G K hK.isCompact
local notation "dB" => fun da : Measure B => Measure.withDensity da (relativePositiveDensity p l a)
local notation "DN" => LeftCosetSpace.fundamentalDomain ΓN
  (AdelicSubgroupPoints.isDiscrete_rationalSubgroup F G U)
local notation "DM" => LeftCosetSpace.fundamentalDomain ΓM (isDiscrete_rationalNormOneSubgroup F M)

local instance : IsClosed (N : Set A) :=
  AdelicSubgroupPoints.isClosed_adelicPoints_range F G (u ≫ p)

/-- The test function on the Levi obtained by restricting a parabolic section
at a split coordinate and a compact group element. -/
def parabolicLeviTestSection (f : A → ℂ) (b : B) (k : K) :
    AdelicGroupPoints F M → ℂ :=
  fun m => f (leviMap m * (fam.relativeSplitPoint J b * k.val))

/-- A rationally invariant parabolic section restricts to a rationally
invariant Levi test on a split and compact slice. -/
theorem parabolicLeviTestSection_invariant (f : A → ℂ)
    (hf : IsLeftInvariantUnder F G (rationalImage F p) f) (b : B) (k : K)
    (r : RationalGroupPoints F M) (m : AdelicGroupPoints F M) :
    fam.parabolicLeviTestSection J f b k (rational F M r * m) =
      fam.parabolicLeviTestSection J f b k m := by
  have hr : leviMap (rational F M r) ∈ rationalImage F p :=
    rationalImage_comp_le l p ⟨r, rfl⟩
  unfold parabolicLeviTestSection
  rw [map_mul, mul_assoc, hf _ hr]

set_option maxHeartbeats 3200000 in
/-- Test the unfolded parabolic section against a continuous automorphic
function on the norm-one group. With absolute integrability on the
parabolic quotient, the result is the integral of the Levi tests of the
constant term. The relative split measure is fixed independently of
the section and the test. -/
theorem exists_integral_parabolicQuotient_eq_leviPairing
    [SFinite ((dN).restrict DN)] [SFinite ((Measure.haar : Measure M₁).restrict DM)] :
    ∃ da : Measure B, da.IsHaarMeasure ∧ SigmaFinite da ∧
      ∀ (f : A → ℂ) (φ : ContinuousRationalFunctions F G), Measurable f →
        IsLeftInvariantUnder F G (rationalImage F p) f →
        (∀ n : N, ∀ g, f (n.val * g) = f g) →
        let H := fun q : QP => f q.out.val * conj (evaluate F G φ q.out.val)
        Integrable H dP →
        (∫ q, H q ∂dP) = ∫ k, ∫ b,
          conj (fam.leviPairing J (fam.constantTerm J (evaluate F G φ))
            (fam.relativeSplitPoint J b * k.val) (fam.parabolicLeviTestSection J f b k)) ∂(dB da) ∂dK := by
  obtain ⟨da, hda, hsf, _, _, _, _, hMeasure⟩ := fam.relativeCorootIwasawaMeasure J hK
  let : SigmaFinite da := hsf
  let : SigmaFinite (dB da) :=
    SigmaFinite.withDensity_of_ne_top' fun _ => ENNReal.ofReal_ne_top
  refine ⟨da, hda, hsf, ?_⟩
  intro f φ hfm hf hN H hI
  let pcoord := fam.characteristicShellCoordinates J hK
  let dN' := (dN).restrict DN
  let dM' := (Measure.haar : Measure M₁).restrict DM
  let : SFinite dN' := inferInstanceAs (SFinite ((dN).restrict DN))
  let : SFinite dM' := inferInstanceAs (SFinite ((Measure.haar : Measure M₁).restrict DM))
  let : SFinite ((dB da).prod dM') := inferInstance
  let : SFinite (dN'.prod ((dB da).prod dM')) := inferInstance
  let g (x : normOneSubgroup F G) := f x.val * conj (evaluate F G φ x.val)
  have hφc : Continuous (evaluate F G φ) := φ.property
  have hgm : Measurable g :=
    (hfm.comp measurable_subtype_coe).mul
      ((Complex.continuous_conj.comp hφc).measurable.comp measurable_subtype_coe)
  have hg (z : normOneSubgroup F G) (hz : z ∈ ΓP) (y : normOneSubgroup F G) :
      g (z * y) = g y := by
    obtain ⟨_, ⟨r, rfl⟩, rfl⟩ := hz
    change f (map F (fam.P J) G p (rational F (fam.P J) r) * y.val) * conj
      (evaluate F G φ (map F (fam.P J) G p (rational F (fam.P J) r) * y.val)) = _
    have hr : map F (fam.P J) G p (rational F (fam.P J) r) ∈ rationalImage F p := ⟨r, rfl⟩
    rw [hf _ hr, map_rational, evaluate_rational_mul F G]
  have hH : Measurable H := measurable_comp_out ΓP _ hgm hg
  have hAt (n : N) (b : B) (m : M₁) (k : K) :
      H (pcoord ((n, (b, m)), k)) =
        f (leviMap m.val * (fam.relativeSplitPoint J b * k.val)) *
          conj (evaluate F G φ (n.val * (leviMap m.val * (fam.relativeSplitPoint J b * k.val)))) := by
    have hc : Commute (fam.relativeSplitPoint J b) (leviMap m.val) := by
      rw [relativeSplitPoint]
      exact (positivePointMap_commute F M (fam.A J) a
        (fam.isCompatible J).splitComponent.1.2 b.val m.val).map (leviMap)
    rw [show pcoord ((n, (b, m)), k) = LeftCosetSpace.mk ΓP
      (fam.characteristicShellRepresentative J hK ((n, (b, m)), k)) from
      fam.characteristicShellCoordinates_eq_mk J hK _]
    obtain ⟨r, hr, he⟩ := out_mk_eq_mul ΓP
      (fam.characteristicShellRepresentative J hK ((n, (b, m)), k))
    change g (LeftCosetSpace.mk ΓP
      (fam.characteristicShellRepresentative J hK ((n, (b, m)), k))).out = _
    rw [he, hg r hr]
    dsimp only [g]
    rw [fam.characteristicShellRepresentative_val, hc.eq, mul_assoc n.val, mul_assoc (leviMap m.val), hN]
  have hPull : Integrable (H ∘ pcoord) ((dN'.prod ((dB da).prod dM')).prod dK) :=
    hMeasure.integrable_comp_of_integrable hI
  rw [← hMeasure.map_eq] at hI ⊢
  rw [integral_map hMeasure.measurable.aemeasurable hI.aestronglyMeasurable]
  change (∫ x, (H ∘ pcoord) x ∂((dN'.prod ((dB da).prod dM')).prod dK)) = _
  rw [integral_prod_symm _ hPull]
  apply integral_congr_ae
  filter_upwards [hPull.prod_left_ae] with k hk
  rw [integral_prod_symm _ hk]
  let L (b : B) (m : M₁) :=
    f (leviMap m.val * (fam.relativeSplitPoint J b * k.val)) *
      conj (fam.constantTerm J (evaluate F G φ) (leviMap m.val * (fam.relativeSplitPoint J b * k.val)))
  have hNint (b : B) (m : M₁) : (∫ n, H (pcoord ((n, (b, m)), k)) ∂dN') = L b m := by
    simp only [hAt, integral_const_mul, integral_conj, dN',
      fam.integral_radicalFundamentalDomain_eq J, L]
  have hL : Integrable (fun x : B × M₁ => L x.1 x.2) ((dB da).prod dM') :=
    hk.integral_prod_right.congr (Filter.Eventually.of_forall fun x => hNint x.1 x.2)
  change (∫ x : B × M₁, ∫ n, H (pcoord ((n, x), k)) ∂dN' ∂(dB da).prod dM') = _
  simp_rw [hNint]
  rw [integral_prod _ hL]
  apply integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
  let y := fam.relativeSplitPoint J b * k.val
  let ψ := fam.parabolicLeviTestSection J f b k
  have hψm : Measurable ψ := hfm.comp ((leviMap).continuous.mul_const y).measurable
  have hψinv : IsLeftInvariantUnder F M (rationalSubgroup F M) ψ := by
    rintro _ ⟨r, rfl⟩ m
    exact fam.parabolicLeviTestSection_invariant J f hf b k r m
  rw [fam.leviPairing_constantTerm_eq_integral_fundamentalDomain J φ y ψ hψm hψinv,
    ← integral_conj]
  apply integral_congr_ae (Filter.Eventually.of_forall fun m => ?_)
  change f (leviMap m.val * y) * conj (fam.constantTerm J (evaluate F G φ) (leviMap m.val * y)) =
    conj (fam.constantTerm J (evaluate F G φ) (leviMap m.val * y) *
      conj (f (leviMap m.val * y)))
  simp only [map_mul, Complex.conj_conj, mul_comm]

/-- The pairing of a parabolic periodization with a spectral integral is the
split and compact integral of spectral Levi tests. Joint integrability on the
parabolic quotient and on the two fundamental domains justifies unfolding
and Fubini, respectively. -/
theorem exists_integral_parabolicPeriodization_eq_spectralLeviTest
    [SFinite ((dN).restrict DN)] [SFinite ((Measure.haar : Measure M₁).restrict DM)] :
    ∃ da : Measure B, da.IsHaarMeasure ∧ SigmaFinite da ∧
      ∀ {X : Type*} [MeasurableSpace X] (dτ : Measure X) [SFinite dτ]
        (f : A → ℂ) (φ : ContinuousRationalFunctions F G)
        (E : X → ContinuousRationalFunctions F G) (c : X → ℂ),
        Measurable f →
        IsLeftInvariantUnder F G (rationalImage F p) f →
        (∀ n : N, ∀ g, f (n.val * g) = f g) →
        (∀ y, evaluate F G φ y = ∫ t, c t * evaluate F G (E t) y ∂dτ) →
        Integrable (fun q : QP => f q.out.val * conj (evaluate F G φ q.out.val)) dP →
        (∀ (b : B) (k : K), Integrable
          (fam.constantTermLeviTestKernel J E c (fam.relativeSplitPoint J b * k.val)
            (fam.parabolicLeviTestSection J f b k))
          (((Measure.haar : Measure M₁).restrict DM).prod (((dN).restrict DN).prod dτ))) →
        let pair (q : NormOneRationalQuotient F G) :=
          parabolicRationalPeriodization p f q.out.val * conj (evaluate F G φ q.out.val)
        Integrable pair (normOneRationalQuotientHaarMeasure F G) ∧
          (∫ q, pair q ∂normOneRationalQuotientHaarMeasure F G) =
            ∫ k, ∫ b, conj (∫ t, c t * fam.leviPairing J
              (fam.constantTerm J (evaluate F G (E t))) (fam.relativeSplitPoint J b * k.val)
              (fam.parabolicLeviTestSection J f b k) ∂dτ) ∂(dB da) ∂dK := by
  obtain ⟨da, hda, hsf, hQuot⟩ := fam.exists_integral_parabolicQuotient_eq_leviPairing J hK
  refine ⟨da, hda, hsf, ?_⟩
  intro X _ dτ _ f φ E c hfm hf hN hφ hInt hJoint pair
  have hφinv : IsLeftInvariantUnder F G (rationalSubgroup F G) (evaluate F G φ) := by
    rintro _ ⟨r, rfl⟩ g
    exact evaluate_rational_mul F G φ r g
  have hφc : Continuous (evaluate F G φ) := φ.property
  have hUnf := integral_parabolicRationalPeriodization_mul_conj p f (evaluate F G φ)
    hfm hφc.measurable hf hφinv hInt
  refine ⟨hUnf.1, ?_⟩
  rw [hUnf.2, hQuot f φ hfm hf hN hInt]
  apply integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  apply integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
  let y := fam.relativeSplitPoint J b * k.val
  let ψ := fam.parabolicLeviTestSection J f b k
  have hψm : Measurable ψ := hfm.comp ((leviMap).continuous.mul_const y).measurable
  have hψinv : IsLeftInvariantUnder F M (rationalSubgroup F M) ψ := by
    rintro _ ⟨r, rfl⟩ m
    exact fam.parabolicLeviTestSection_invariant J f hf b k r m
  rw [fam.leviPairing_constantTerm_spectralIntegral J dτ E φ c y ψ hψm hψinv hφ (hJoint b k)]

end Langlands.Global.StandardParabolicFamily
