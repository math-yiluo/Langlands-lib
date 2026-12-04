import Langlands.Analysis.PolynomialExponentialParameterIntegral
import Langlands.Global.AdelicLeviRightTranslatePeriod
import Langlands.Global.AdelicRelativeGammaSplitDifference
import Langlands.Global.AdelicRelativeTruncationGammaTermAssembly

/-! # The polynomial-exponential difference on a lower Levi quotient -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Finset
open scoped CategoryTheory.MonObj Classical NNReal

set_option autoImplicit false
set_option maxRecDepth 4000

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints ArthurParabolicSpaces
open Langlands.Analysis (IsPolyExpWithin)

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "Roots" => characterLattice T
local notation "Δ" => simpleRelativeRoots i ν
local notation "Points" => AdelicGroupPoints F G
local notation "Rat" => rationalSubgroup F G
local notation "Fam" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν

set_option quotPrecheck false

local notation "Q[" R "]" => (Fam).finsetIndex R
local notation "M[" R "]" => (Fam).M Q[R]
local notation "low[" R "]" => (Fam).intrinsicStandardFamily Q[R]
local notation "L[" SQ "," SR "," h "]" => (Fam).intrinsicStandardIndex Q[SQ] Q[SR] h
local notation "incl[" R "]" => map F (M[R]) G ((Fam).l Q[R] ≫ (Fam).p Q[R])
local notation "H₀" => height hi hK hρ
local notation "Pᵣ[" R "]" => parabolicRationalSubgroup F (Standard.parabolicHom i ν (R : Set Roots))
local notation "Lbs[" R "," k "]" => Fin k → ComplexCharacterParameter F ((Fam).P Q[R])
local notation "Inv[" R "," f "]" => IsLeftInvariantUnder F G
  (parabolicQuotientSubgroup F ((Fam).p Q[R]) ((Fam).iU Q[R]) ((Fam).l Q[R])) f

/-- The kernel on the norm-one Levi for one lower parabolic, with the
displacement corrected by the change of height under right translation. -/
def relativeLeviGammaTranslateKernel (SR SQ : Finset Roots) (Tp : V T)
    (φ ψ : Points → ℂ) (k : K) (s : AdelicGroupPoints F (M[SQ])) (X : V T) :
    normOneSubgroup F (M[SQ]) → ℂ := fun w =>
  let y := incl[SQ] w.val
  relativeTruncation hG hi D hK hρ SR Tp φ (y * k.val) *
    (rightTranslateGammaPrime hG hi D hK hρ SR SQ Tp (Tp + X) y (incl[SQ] s) : ℂ) *
    (starRingEnd ℂ) (ψ (y * k.val))

set_option maxHeartbeats 1200000 in
/-- At the identity translate the kernel is the fixed-displacement kernel,
with the ambient compact factor restored in the height. -/
theorem relativeLeviGammaTranslateKernel_one {SR SQ : Finset Roots} (Tp : V T)
    (φ ψ : Points → ℂ) (k : K) (X : V T) (w : normOneSubgroup F (M[SQ])) :
    relativeLeviGammaTranslateKernel hG hi hν D hK hρ SR SQ Tp φ ψ k 1 X w =
      relativeTruncation hG hi D hK hρ SR Tp φ (incl[SQ] w.val * k.val) *
        (ArthurRelative.gammaPrime hG hi ν D SR SQ (H₀ (incl[SQ] w.val * k.val) - Tp) X : ℂ) *
        (starRingEnd ℂ) (ψ (incl[SQ] w.val * k.val)) := by
  have hk : H₀ (incl[SQ] w.val * k.val) = H₀ (incl[SQ] w.val) := by
    rw [height, hK.height_mul_right _ k.property, ← height]
  simp only [relativeLeviGammaTranslateKernel, rightTranslateGammaPrime, hk,
    map_one, mul_one, sub_self, sub_zero, add_sub_cancel_left]

local notation "FM[" P "," R "," h "]" => (low[P]).M L[P,R,h]
local notation "pM[" P "," R "," h "]" => (low[P]).p L[P,R,h]
local notation "lM[" P "," R "," h "]" => (low[P]).l L[P,R,h]
local notation "uM[" P "," R "," h "]" => (low[P]).iU L[P,R,h]
local notation "aM[" P "," R "," h "]" => (low[P]).a L[P,R,h]
local notation "N[" P "," R "," h "]" =>
  AdelicSubgroupPoints.adelicPoints F (M[P]) (SubgroupFunctor.range (uM[P,R,h] ≫ pM[P,R,h]))
local notation "A[" P "," R "," h "]" =>
  PositiveRealTorus.relativePositiveSubgroup (lM[P,R,h] ≫ pM[P,R,h]) aM[P,R,h]
local notation "M₁[" P "," R "," h "]" => normOneSubgroup F FM[P,R,h]
local notation "Q₁[" P "]" => normOneSubgroup F (M[P])
local notation "Γ[" P "," R "," h "]" => parabolicRationalNormOneSubgroup pM[P,R,h]
local notation "μ[" P "," R "," h "]" =>
  LeftCosetSpace.haarQuotientMeasure Γ[P,R,h] (isDiscrete_parabolicRationalNormOneSubgroup pM[P,R,h])
local notation "kernel[" R "," P "]" => relativeLeviGammaTranslateKernel hG hi hν D hK hρ R P

set_option maxHeartbeats 3500000 in
theorem relativeLeviGammaTranslateKernel_measurable_invariant {SR SQ : Finset Roots}
    (hle : Q[SR] ≤ Q[SQ]) (hSQ : SQ ⊆ simpleFinset ν hG hi) (hRQ : SR ⊆ SQ)
    (Tp : V T) {φ ψ : Points → ℂ}
    (hφc : Continuous φ) (hφ : Inv[SQ,φ]) (hψc : Continuous ψ) (hψ : Inv[SQ,ψ])
    (k : K) (s : AdelicGroupPoints F (M[SQ])) (X : V T) :
    Measurable (kernel[SR,SQ] Tp φ ψ k s X) ∧
      ∀ (r : Γ[SQ,SR,hle]) (w : Q₁[SQ]), kernel[SR,SQ] Tp φ ψ k s X (r.val * w) = kernel[SR,SQ] Tp φ ψ k s X w := by
  have hSR := hRQ.trans hSQ
  have hRs : (SR : Set Roots) ⊆ Δ := fun _ h => (mem_simpleFinset hG hi).mp (hSR h)
  have hφU := fun S (hS : S ⊆ SR) =>
    (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hSQ (hS.trans hRQ) hφ).2
  have hφR := (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hSQ hRQ hφ).1
  have hψQ := (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hSQ subset_rfl hψ).1
  constructor
  · have hy : Continuous (fun w : Q₁[SQ] => incl[SQ] w.val) :=
      (incl[SQ]).continuous.comp continuous_subtype_val
    have hyk : Continuous (fun w : Q₁[SQ] => incl[SQ] w.val * k.val) :=
      hy.mul continuous_const
    have hys : Continuous (fun w : Q₁[SQ] => (incl[SQ] w.val, incl[SQ] s)) :=
      hy.prodMk continuous_const
    have htr := (measurable_relativeTruncation hG hi hν D hK hρ hSR Tp hφc.measurable hφU).comp
      hyk.measurable
    have hg := (measurable_rightTranslateGammaPrime hG hi D hK hρ (R := SR) hSQ Tp (Tp + X)).comp
      hys.measurable
    have hcast : Measurable (fun n : ℤ => (n : ℂ)) :=
      measurable_of_countable _
    exact (htr.mul (hcast.comp hg)).mul
      (Complex.continuous_conj.measurable.comp (hψc.comp hyk).measurable)
  · intro r w
    have hrR : incl[SQ] r.val.val ∈ rationalImage F (Standard.parabolicHom i ν (SR : Set Roots)) := by
      rw [← rationalImage_familyParabolic hG hi hν hSR]
      exact (Fam).map_mem_rationalImage_of_mem_parabolicRationalNormOne hle r.2
    have hrQ : incl[SQ] r.val.val ∈ rationalImage F (Standard.parabolicHom i ν (SQ : Set Roots)) := by
      have hΓ : Γ[SQ,SR,hle] ≤ rationalNormOneSubgroup F (M[SQ]) := by
        rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
        exact ⟨_, (mapNormOne_rationalNormOne F _ _ _ z).symm⟩
      obtain ⟨m, hm⟩ := hΓ r.2
      rw [← rationalImage_familyParabolic hG hi hν hSQ, ← hm]
      exact (Fam).map_levi_mem_rationalImage Q[SQ] m
    let a : Rat := ⟨_, rationalImage_le_rationalSubgroup _ hrR⟩
    have ha : a ∈ Pᵣ[SR] := (mem_parabolicRationalSubgroup_iff a).mpr hrR
    have htr := relativeTruncation_rationalParabolic_mul hG hi hν D hK hρ Tp hRs
      (fun r hr x => hφR r.val ((mem_parabolicRationalSubgroup_iff r).mp hr) x)
      ⟨a, ha⟩ (incl[SQ] w.val * k.val)
    have hg := rightTranslateGammaPrime_rationalParabolic_mul hG hi hν D hK hρ hSQ
      Tp (Tp + X) a ha (incl[SQ] w.val) (incl[SQ] s)
    simp only [relativeLeviGammaTranslateKernel, Subgroup.coe_mul, map_mul, mul_assoc]
    rw [htr, hg, hψQ _ hrQ]

set_option maxHeartbeats 3500000 in
private theorem gammaTranslateKernel_on_shell {SR SQ : Finset Roots}
    (hle : Q[SR] ≤ Q[SQ]) (hSQ : SQ ⊆ simpleFinset ν hG hi)
    (hRQ : SR ⊆ SQ) {K' : Subgroup (AdelicGroupPoints F (M[SQ]))}
    (hK' : IsIwasawaCompact ((low[SQ]).p (low[SQ]).bot) K')
    (Tp X : V T) (φ ψ : Points → ℂ) (k : K) (s : AdelicGroupPoints F (M[SQ]))
    (z : (N[SQ,SR,hle] × (A[SQ,SR,hle] × M₁[SQ,SR,hle])) × K') :
    kernel[SR,SQ] Tp φ ψ k s X ((low[SQ]).shellGroupCoordinates L[SQ,SR,hle] hK' z) =
      kernel[SR,SQ] Tp φ ψ k 1 (X - (H₀ (incl[SQ] (z.2.val * s)) - H₀ (incl[SQ] z.2.val)))
        ((low[SQ]).shellGroupCoordinates L[SQ,SR,hle] hK' z) := by
  let w := (low[SQ]).shellGroupCoordinates L[SQ,SR,hle] hK' z
  let : IsClosedImmersion pM[SQ,SR,hle].hom.hom.left := (low[SQ]).isClosedImmersion_p L[SQ,SR,hle]
  let : IsAffineHom (M[SQ]).X.hom := ((Fam).isCompatible Q[SQ]).levi.isConnectedReductive.isAffineHom
  have hw : ∃ q : AdelicGroupPoints F ((low[SQ]).P L[SQ,SR,hle]), w.val = map F _ (M[SQ]) pM[SQ,SR,hle] q * z.2.val := by
    unfold w StandardParabolicFamily.shellGroupCoordinates
      ParabolicIwasawaMeasure.normOneRelativeParabolicGroupCoordinates
    exact ⟨_, rfl⟩
  obtain ⟨q, hq⟩ := hw
  let R : SQ.powerset := ⟨SR, Finset.mem_powerset.mpr hRQ⟩
  have hg := rightTranslateGammaPrime_intrinsicParabolic_mul hG hi hν D hK hρ R
    hSQ Tp (Tp + X) q z.2.val s
  have hk : H₀ (incl[SQ] w.val * k.val) = H₀ (incl[SQ] w.val) := by
    rw [height, hK.height_mul_right _ k.property, ← height]
  rw [relativeLeviGammaTranslateKernel_one hG hi hν D hK hρ, hk]
  simp only [relativeLeviGammaTranslateKernel]
  rw [hq]
  simp only [R, add_sub_cancel_left] at hg
  rw [hg]

set_option maxHeartbeats 1200000 in
/-- Only finitely many exponent maps arise from the proper intermediate
parabolics and a finite pair of label families. -/
theorem properRelativeGammaExponents_finite {SR SQ : Finset Roots} {k k' : ℕ}
    (lam : Lbs[SR,k]) (lam' : Lbs[SR,k']) :
    (properRelativeGammaExponents hG hi hν D (SQ := SQ) lam lam').Finite := by
  refine (Set.finite_range (gammaTermExponents ν hG hi hν D SR SQ lam lam')).subset ?_
  rintro ℓ ⟨J, hRJ, hJQ, j, j', h⟩
  rw [range_gammaTermExponents hG hi hν D]
  have hfin := SQ.finite_toSet.subset hJQ.subset
  exact ⟨hfin.toFinset, by simpa using hRJ, by simpa using hJQ.subset, j, j', by simpa using h⟩

set_option maxHeartbeats 6500000 in
/-- The difference between the translated and unshifted integrals on one
lower quotient has a polynomial-exponential expansion with no zero exponent. -/
theorem relativeLeviGammaTranslateDifference_isPolyExpWithin {SR SQ : Finset Roots}
    (hle : Q[SR] ≤ Q[SQ]) (hSQ : SQ ⊆ simpleFinset ν hG hi) (hRQ : SR ⊆ SQ)
    {k k' n : ℕ} {lam : Lbs[SR,k]} {lam' : Lbs[SR,k']}
    (hedge : HasRegularRelativePairLabels hG hi hν D (SQ := SQ) lam lam') :
    ∃ d : ℕ, ∀ (Tp : V T) {φ ψ : Points → ℂ},
      Continuous φ → Inv[SQ,φ] → Continuous ψ → Inv[SQ,ψ] →
      ∀ {f : Fin k → Points → ℂ} {f' : Fin k' → Points → ℂ},
      (∀ j, (Fam).HasPolynomialOrbit Q[SR] (lam j) n (f j)) →
      (∀ j, (Fam).HasPolynomialOrbit Q[SR] (lam' j) n (f' j)) →
      ((Fam).constantTerm Q[SR] φ = ∑ j, f j) →
      ((Fam).constantTerm Q[SR] ψ = ∑ j, f' j) →
      ∀ g : K,
      (∀ X, Integrable (fun q : LeftCosetSpace Γ[SQ,SR,hle] => kernel[SR,SQ] Tp φ ψ g 1 X q.out) μ[SQ,SR,hle]) →
      ∀ s : AdelicGroupPoints F (M[SQ]),
      IsPolyExpWithin (properRelativeGammaExponents hG hi hν D (SQ := SQ) lam lam') d
        (fun X => (∫ q : LeftCosetSpace Γ[SQ,SR,hle],
          kernel[SR,SQ] Tp φ ψ g s X q.out ∂μ[SQ,SR,hle]) - ∫ q : LeftCosetSpace Γ[SQ,SR,hle],
          kernel[SR,SQ] Tp φ ψ g 1 X q.out ∂μ[SQ,SR,hle]) := by
  let S := (properRelativeGammaExponents_finite hG hi hν D lam lam' (SQ := SQ)).toFinset
  let m := (2 ^ Fintype.card (SQ \ SR : Finset Roots) - 1) * (n + n + 1)
  let d := k * k' * (m + m)
  refine ⟨S.card * (d + 1), fun Tp {φ ψ} hφc hφ hψc hψ {f f'} hf hf' hdec hdec' g hint s => ?_⟩
  have hRs : (SQ : Set Roots) ⊆ Δ := fun _ h => (mem_simpleFinset hG hi).mp (hSQ h)
  have : Module.Finite ℝ (V T) := hi.1.1.finite_realCocharacterSpace
  have : IsAffineHom (M[SQ]).X.hom := ((Fam).isCompatible Q[SQ]).levi.isConnectedReductive.isAffineHom
  have hkernel t X :=
    relativeLeviGammaTranslateKernel_measurable_invariant hG hi hν D hK hρ hle hSQ hRQ
      Tp hφc hφ hψc hψ g t X
  have hTranslateInt (X : V T) :
      Integrable (fun q : LeftCosetSpace Γ[SQ,SR,hle] => kernel[SR,SQ] Tp φ ψ g s X q.out) μ[SQ,SR,hle] := by
    let y (q : LeftCosetSpace Γ[SQ,SR,hle]) := incl[SQ] q.out.val
    let B (q : LeftCosetSpace Γ[SQ,SR,hle]) := relativeTruncation hG hi D hK hρ SR Tp φ (y q * g.val) *
      (starRingEnd ℂ) (ψ (y q * g.val))
    have hm := LeftCosetSpace.measurable_out_of_invariant_complex Γ[SQ,SR,hle]
      (hkernel s X).1 (fun r hr w => (hkernel s X).2 ⟨r, hr⟩ w)
    have hm' : AEStronglyMeasurable (fun q => B q *
        (rightTranslateGammaPrime hG hi D hK hρ SR SQ Tp (Tp + X) (y q) (incl[SQ] s) : ℂ)) μ[SQ,SR,hle] :=
      hm.aestronglyMeasurable.congr (ae_of_all _ fun _ => mul_right_comm _ _ _)
    have hfixed (Y : V T) : Integrable (fun q => B q *
        (ArthurRelative.gammaPrime hG hi ν D SR SQ (H₀ (y q) - Tp) Y : ℂ)) μ[SQ,SR,hle] := by
      refine (hint Y).congr (ae_of_all _ fun q => ?_)
      simp [relativeLeviGammaTranslateKernel, rightTranslateGammaPrime, B, y, mul_right_comm]
    exact (integrable_mul_rightTranslateGammaPrime_of_fixed hG hi hν D hK hρ μ[SQ,SR,hle]
      hRQ hRs Tp (Tp + X) {incl[SQ] s} isCompact_singleton y (fun _ => incl[SQ] s)
      (fun _ => Set.mem_singleton _) B hm' hfixed).congr
      (ae_of_all _ fun _ => mul_right_comm _ _ _)
  let Fdiff (X : V T) (w : Q₁[SQ]) := kernel[SR,SQ] Tp φ ψ g s X w - kernel[SR,SQ] Tp φ ψ g 1 X w
  obtain ⟨K', hK'⟩ := AdelicGroupPoints.parabolicIwasawaStatement F (M[SQ])
    (low[SQ]).connectedReductive _ ((low[SQ]).p (low[SQ]).bot)
    ((low[SQ]).isCompatible (low[SQ]).bot).parabolic
  have hK'I : IsIwasawaCompact ((low[SQ]).p (low[SQ]).bot) K' := hK'.isIwasawaCompact
  obtain ⟨da, -, hsf, ⟨c, -, hchart⟩, hshell⟩ :=
    (low[SQ]).integral_parabolicQuotient_eq_shellCoordinates L[SQ,SR,hle] hK'I
  have := hsf
  have hsh (X : V T) := hshell (Fdiff X) ((hkernel s X).1.sub (hkernel 1 X).1)
    (fun r w => congrArg₂ (· - ·) ((hkernel s X).2 r w) ((hkernel 1 X).2 r w))
    ((hTranslateInt X).sub (hint X))
  have hshKernel (t : AdelicGroupPoints F (M[SQ])) (X : V T) (ht :
      Integrable (fun q : LeftCosetSpace Γ[SQ,SR,hle] => kernel[SR,SQ] Tp φ ψ g t X q.out) μ[SQ,SR,hle]) :=
    hshell (kernel[SR,SQ] Tp φ ψ g t X) (hkernel t X).1 (hkernel t X).2 ht
  have : IsProbabilityMeasure (compactHaarProbability F (M[SQ]) K' hK'I.isCompact) :=
    compactHaarProbability_isProbabilityMeasure F (M[SQ]) K' hK'I.isCompact
  have hNc := AdelicSubgroupPoints.isClosed_adelicPoints_range F (M[SQ]) (uM[SQ,SR,hle] ≫ pM[SQ,SR,hle])
  have : LocallyCompactSpace N[SQ,SR,hle] := hNc.locallyCompactSpace
  have : IsClosed (N[SQ,SR,hle] : Set (AdelicGroupPoints F (M[SQ]))) := hNc
  have : CompactSpace (AdelicSubgroupPoints.RationalQuotient F (M[SQ])
      (SubgroupFunctor.range (uM[SQ,SR,hle] ≫ pM[SQ,SR,hle]))) := (low[SQ]).compactSpace_radicalRationalQuotient L[SQ,SR,hle]
  let dn₀ := AdelicSubgroupPoints.normalizedHaarMeasure F (M[SQ]) (SubgroupFunctor.range (uM[SQ,SR,hle] ≫ pM[SQ,SR,hle]))
  have : dn₀.IsHaarMeasure := AdelicSubgroupPoints.isHaarMeasure_normalizedHaarMeasure _
  let dn := dn₀.restrict
    (LeftCosetSpace.fundamentalDomain (AdelicSubgroupPoints.rationalSubgroup F (M[SQ])
      (SubgroupFunctor.range (uM[SQ,SR,hle] ≫ pM[SQ,SR,hle]))) (AdelicSubgroupPoints.isDiscrete_rationalSubgroup F (M[SQ])
      (SubgroupFunctor.range (uM[SQ,SR,hle] ≫ pM[SQ,SR,hle]))))
  let db := da.withDensity (ParabolicIwasawaMeasure.relativePositiveDensity pM[SQ,SR,hle] lM[SQ,SR,hle] aM[SQ,SR,hle])
  let dm := (Measure.haar : Measure M₁[SQ,SR,hle]).restrict
    (LeftCosetSpace.fundamentalDomain (rationalNormOneSubgroup F FM[SQ,SR,hle])
      (isDiscrete_rationalNormOneSubgroup F FM[SQ,SR,hle]))
  let dk := compactHaarProbability F (M[SQ]) K' hK'I.isCompact
  let shape (nn : N[SQ,SR,hle]) (b : A[SQ,SR,hle]) (q : M₁[SQ,SR,hle] × K') := (low[SQ]).shellGroupCoordinates L[SQ,SR,hle] hK'I ((nn, (b, q.1)), q.2)
  have hre (X : V T) := StandardParabolicFamily.integral_eq_integral_shellReorder dn db dm dk (hsh X).1
  let y (q : M₁[SQ,SR,hle] × K') :=
    incl[SQ] (map F FM[SQ,SR,hle] (M[SQ]) (lM[SQ,SR,hle] ≫ pM[SQ,SR,hle]) q.1.val) * (incl[SQ] q.2.val * g.val)
  let B (q : M₁[SQ,SR,hle] × K') := -(H₀ (incl[SQ] (q.2.val * s)) - H₀ (incl[SQ] q.2.val))
  let W (q : M₁[SQ,SR,hle] × K') (X : V T) := ((c : ℝ) : ℂ) *
    (relativeGammaSplitIntegral hG hi hν D hK hρ hSQ hle Tp φ ψ (y q) (X + B q) -
      relativeGammaSplitIntegral hG hi hν D hK hρ hSQ hle Tp φ ψ (y q) X)
  have hshift (q : M₁[SQ,SR,hle] × K') (b : A[SQ,SR,hle]) (nn : N[SQ,SR,hle]) (X : V T) :
      kernel[SR,SQ] Tp φ ψ g s X (shape nn b q) = kernel[SR,SQ] Tp φ ψ g 1 (X + B q) (shape nn b q) := by
    simpa only [shape, B, sub_eq_add_neg] using
      gammaTranslateKernel_on_shell hG hi hν D hK hρ hle hSQ hRQ hK'I Tp X φ ψ g s ((nn, (b, q.1)), q.2)
  have hiter (q : M₁[SQ,SR,hle] × K') (X : V T)
      (hq₁ : Integrable (fun p : A[SQ,SR,hle] × N[SQ,SR,hle] => kernel[SR,SQ] Tp φ ψ g s X (shape p.2 p.1 q)) (db.prod dn))
      (hq₀ : Integrable (fun p : A[SQ,SR,hle] × N[SQ,SR,hle] => kernel[SR,SQ] Tp φ ψ g 1 X (shape p.2 p.1 q)) (db.prod dn)) :
      (∫ p : A[SQ,SR,hle] × N[SQ,SR,hle], Fdiff X (shape p.2 p.1 q) ∂(db.prod dn)) = W q X := by
    have hsplit (Y : V T) :
        (∫ b : A[SQ,SR,hle], ∫ nn : N[SQ,SR,hle], kernel[SR,SQ] Tp φ ψ g 1 Y (shape nn b q) ∂dn ∂db) =
          ((c : ℝ) : ℂ) * relativeGammaSplitIntegral hG hi hν D hK hρ hSQ hle Tp φ ψ (y q) Y := by
      simp_rw [relativeLeviGammaTranslateKernel_one hG hi hν D hK hρ]
      rw [integral_congr_ae (ae_of_all _ fun b =>
        integral_shellRadical_gammaTerm hG hi hν D hK hρ hSQ hRQ hle Tp Y
          hφc hφ hψc hψ g.val hK'I b q.1 q.2)]
      exact integral_shellSplit_eq hG hi hν D hK hρ hSQ hle Tp Y φ ψ (y q) da hchart
    change (∫ p : A[SQ,SR,hle] × N[SQ,SR,hle], (kernel[SR,SQ] Tp φ ψ g s X (shape p.2 p.1 q) -
        kernel[SR,SQ] Tp φ ψ g 1 X (shape p.2 p.1 q)) ∂(db.prod dn)) = _
    rw [integral_sub hq₁ hq₀, integral_prod _ hq₁, integral_prod _ hq₀]
    simp_rw [hshift q _ _ X]
    rw [hsplit (X + B q), hsplit X, ← mul_sub]
  have hpoly (q : M₁[SQ,SR,hle] × K') : IsPolyExpWithin (↑S : Set (V T →ₗ[ℝ] ℂ)) d (W q) := by
    rw [Set.Finite.coe_toFinset]
    exact (relativeGammaSplitIntegral_sub_translate hG hi hν D hK hρ hSQ hRQ hle
      Tp hφc hφ hf hf' hdec hdec' hedge (y q) (B q)).const_mul _
  have hae (X : V T) : ∀ᵐ q ∂(dm.prod dk),
      (∫ p : A[SQ,SR,hle] × N[SQ,SR,hle], Fdiff X (shape p.2 p.1 q) ∂(db.prod dn)) = W q X := by
    have h₁ := StandardParabolicFamily.integral_eq_integral_shellReorder dn db dm dk
      (hshKernel s X (hTranslateInt X)).1
    have h₀ := StandardParabolicFamily.integral_eq_integral_shellReorder dn db dm dk
      (hshKernel 1 X (hint X)).1
    filter_upwards [h₁.1.prod_right_ae, h₀.1.prod_right_ae] with q hq₁ hq₀
    exact hiter q X hq₁ hq₀
  have hwint (X : V T) : Integrable (fun q => W q X) (dm.prod dk) :=
    (hre X).1.integral_prod_left.congr (hae X)
  have hp := Langlands.Analysis.polynomialExponentialParameterIntegral S d (dm.prod dk) W (fun _ => 0)
    hpoly (fun X => by simpa only [add_zero] using hwint X)
  rw [Set.Finite.coe_toFinset] at hp
  refine hp.congr fun X => ?_
  simp only [add_zero]
  rw [← integral_sub (hTranslateInt X) (hint X)]
  exact ((hsh X).2.trans ((hre X).2.trans (integral_congr_ae (hae X)))).symm

end Langlands.Global.ArthurTruncation
