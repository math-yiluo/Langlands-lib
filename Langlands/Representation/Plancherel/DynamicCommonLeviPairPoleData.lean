import Langlands.Representation.Plancherel.DynamicCommonLeviPairPoleClearing
import Langlands.Representation.Plancherel.DynamicCommonLeviOpenPolePresentation
import Langlands.Representation.Plancherel.RationalUnitaryScalarDenominator
import Langlands.Representation.Plancherel.RationalUnramifiedScalarContinuation

/-! # Pole data of the two operators of an irreducible unitary common-Levi pair -/

noncomputable section

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Plancherel.DynamicCommonLeviPairPoleData

open Aubert.General Induction StandardIntertwining UnramifiedOperatorFamily Haar
open DynamicOppositeStandardIntertwining DynamicOppositeCanonicalScalar
open OppositeIntertwiningHermitianAdjunction OppositeIntertwiningDualAdjunction
open DynamicOppositeHermitianAdjunctionProof DynamicOppositeDualAdjunctionProof
open DynamicOppositeContragredientDomain DynamicCommonLeviComposition DynamicCommonLeviCompact
open DynamicCommonLeviPairDual DynamicCommonLeviPairNormIdentity DynamicCommonLeviPairPoleClearing
open DynamicCommonLeviContinuation

attribute [local instance]
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsAffine
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsTopologicalGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarLocallyCompactSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicOppositeCanonicalScalar.centralizerClosedImmersion
  DynamicOppositeCanonicalScalar.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup2
  Langlands.Plancherel.hermitianAdjunctionPointMeasurable
  Langlands.Plancherel.hermitianAdjunctionPointBorel

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- Borel structure on the literal Levi. -/
local instance pairDataLeviMeasurable (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    MeasurableSpace (levi χ) := borel _
local instance pairDataLeviBorel (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    BorelSpace (levi χ) := ⟨rfl⟩
local instance pairDataLeviLocallyCompact (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    LocallyCompactSpace (levi χ) :=
  (levi_isClosed χ).locallyCompactSpace
local instance pairDataLeviSecondCountable (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    SecondCountableTopology (levi χ) :=
  TopologicalSpace.Subtype.secondCountableTopology (levi χ : Set (RationalPoint F G.X))
/-- Borel structure on an actual dynamic radical. -/
local instance pairDataRadicalMeasurable (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    MeasurableSpace (radical ψ) := borel _
local instance pairDataRadicalBorel (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    BorelSpace (radical ψ) := ⟨rfl⟩
local instance pairDataRadicalLocallyCompact (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    LocallyCompactSpace (radical ψ) :=
  (radical_isClosed ψ).locallyCompactSpace
local instance pairDataRadicalSecondCountable (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    SecondCountableTopology (radical ψ) :=
  TopologicalSpace.Subtype.secondCountableTopology (radical ψ : Set (RationalPoint F G.X))
/-- Borel structure on the intersection of two actual radicals. -/
local instance pairDataIntersectionMeasurable (ψ ψ' : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    MeasurableSpace ((radical ψ).subgroupOf (radical ψ')) := borel _
local instance pairDataIntersectionBorel (ψ ψ' : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    BorelSpace ((radical ψ).subgroupOf (radical ψ')) := ⟨rfl⟩
/-- Borel structure on the quotient of an actual radical by an intersection. -/
local instance pairDataQuotientMeasurable (ψ ψ' : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    MeasurableSpace (QuotientSpace (U := radical ψ) (radical ψ')) := borel _
local instance pairDataQuotientBorel (ψ ψ' : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    BorelSpace (QuotientSpace (U := radical ψ) (radical ψ')) := ⟨rfl⟩


variable (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) (hG : IsConnectedReductive G)
  (K : OpenSubgroup (RationalPoint F G.X))
  (hK : IsCompact (K : Set (RationalPoint F G.X)))
  (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (hψ : Dynamic.centralizer ψ = Dynamic.centralizer χ)
  (hψK : ∀ g : RationalPoint F G.X,
    ∃ p : parabolic ψ, ∃ k : K, g = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))
  (ψ' : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (hψ' : Dynamic.centralizer ψ' = Dynamic.centralizer χ)
  (hψ'K : ∀ g : RationalPoint F G.X,
    ∃ p : parabolic ψ', ∃ k : K, g = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))
  (hδ : SquaredModulusCompatibility (commonDecomposition χ ψ hψ) (radical_isClosed ψ)
    (commonDecomposition χ ψ' hψ') (radical_isClosed ψ'))

set_option hygiene false in
local notation "Lχ" => parameterScheme χ
set_option hygiene false in
local notation "Rχ" => unramifiedRegularFunctions (normCharacters χ)
set_option hygiene false in
local notation "Xχ" => unramifiedCharacters (normCharacters χ)

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- **A unitary pole presentation of a full-domain continuation.** For an irreducible
admissible `Y`, every continuation of the compact integral from `P(ψ)` to `P(ψ')` on its full
convergence domain has a second presentation whose denominator factors into unitary
basis-coordinate roots and a remainder free of unitary zeros. -/
theorem nonempty_polePresentation (Y : SmoothRep.{0, u, uV} ℂ (levi χ))
    (hirr : Y.IsIrreducible) (hadm : Y.IsAdmissible)
    (p : RationalOperatorContinuationData (pairFullDomainRegion χ K hK ψ hψ ψ' Y)
      (compactFamily χ hG K hK ψ hψ hψK ψ' hψ' hψ'K hδ Y))
    {D : Set Xχ} (hD : IsOpen D) (hne : D.Nonempty)
    (hDΩ : D ⊆ pairFullDomainRegion χ K hK ψ hψ ψ' Y) :
    Nonempty (RationalOperatorPolePresentation Lχ p.denominator p.numerator) := by
  let hL := parameterScheme_isConnectedReductive χ hG
  let hp := parameterProjection_continuous χ
  obtain ⟨T, a, ha⟩ := (splitComponentStatement F Lχ hL).1
  obtain ⟨P, pres⟩ := pairContinuationWithPolesOfOpenSubset χ hG ha K hK ⟨ψ, hψ⟩ ⟨ψ', hψ'⟩
    hψK hψ'K hδ Y hirr hadm hDΩ hD hne
  -- the two continuations agree after cross multiplication on `D`, hence everywhere
  have hPne : P.denominator ≠ 0 := by
    obtain ⟨y, hy⟩ := hne
    intro h0
    exact P.denominator_nonzero ⟨y, hy⟩ (by rw [h0]; rfl)
  have hcross₀ : ∀ z : Xχ, P.denominator.val z • p.numerator z =
      p.denominator.val z • P.numerator z := by
    have hA : IsRationalOperatorOn Set.univ
        (fun z : (Set.univ : Set Xχ) => P.denominator.val z.val • p.numerator z.val) :=
      ⟨1, fun _ => one_ne_zero, fun v => by
        simpa using ((p.polynomial v).regular_smul P.denominator)⟩
    have hB : IsRationalOperatorOn Set.univ
        (fun z : (Set.univ : Set Xχ) => p.denominator.val z.val • P.numerator z.val) :=
      ⟨1, fun _ => one_ne_zero, fun v => by
        simpa using ((P.polynomial v).regular_smul p.denominator)⟩
    have h := rationalUnramifiedOperator_eq_of_eqOn_isOpen Lχ hp hL hD hne
      (Set.subset_univ D) _ _ hA hB (fun z hz => by
        have h1 := p.clears ⟨z, hDΩ hz⟩
        have h2 := P.clears ⟨z, hz⟩
        change P.denominator.val z • p.numerator z = p.denominator.val z • P.numerator z
        rw [h1, h2, smul_smul, smul_smul, mul_comm]
        rfl)
    exact fun z => h ⟨z, Set.mem_univ _⟩
  have hdense : Dense {z : (Set.univ : Set Xχ) | P.denominator.val z.val ≠ 0} :=
    rationalUnramifiedRegular_dense_nonzero_on_open Lχ hp hL P.denominator hPne isOpen_univ
  refine ⟨⟨pres.denominator, pres.factors, pres.numerator, pres.polynomial, fun z => ?_⟩⟩
  refine LinearMap.ext fun v => ?_
  have hfun := polynomial_eq_of_regular_smul_eq P.denominator hdense
    (f := fun z : (Set.univ : Set Xχ) => p.denominator.val z.val • pres.numerator z.val v)
    (g := fun z : (Set.univ : Set Xχ) => pres.denominator.val z.val • p.numerator z.val v)
    ((pres.polynomial v).regular_smul p.denominator)
    ((p.polynomial v).regular_smul pres.denominator) (fun w => by
      have h1 := LinearMap.congr_fun (pres.cross w.val) v
      have h2 := LinearMap.congr_fun (hcross₀ w.val) v
      simp only [LinearMap.smul_apply] at h1 h2
      calc P.denominator.val w.val • p.denominator.val w.val • pres.numerator w.val v
          = p.denominator.val w.val • (P.denominator.val w.val • pres.numerator w.val v) :=
            smul_comm _ _ _
        _ = p.denominator.val w.val • (pres.denominator.val w.val • P.numerator w.val v) := by
            rw [h1]
        _ = pres.denominator.val w.val • (p.denominator.val w.val • P.numerator w.val v) :=
            smul_comm _ _ _
        _ = pres.denominator.val w.val • (P.denominator.val w.val • p.numerator w.val v) := by
            rw [h2]
        _ = P.denominator.val w.val • pres.denominator.val w.val • p.numerator w.val v :=
            smul_comm _ _ _)
  exact congrFun hfun ⟨z, Set.mem_univ _⟩

variable (hδ' : SquaredModulusCompatibility (commonDecomposition χ ψ' hψ') (radical_isClosed ψ')
    (commonDecomposition χ ψ hψ) (radical_isClosed ψ))

set_option hygiene false in
local notation "ι" => algebraMap Rχ (rationalUnramifiedFunctionField Lχ
  (parameterProjection_continuous χ) (parameterScheme_isConnectedReductive χ hG))

/-- The coefficient of a scalar endomorphism is its scalar. -/
private theorem coefficient_of_smul_id {V : Type*} [AddCommGroup V] [Module ℂ V] (v : V)
    (ℓ : V →ₗ[ℂ] ℂ) (hℓ : ℓ v = 1) (c : ℂ) :
    endomorphismScalarCoefficient v ℓ (c • LinearMap.id) = c := by
  change ℓ (c • v) = c
  rw [map_smul, hℓ, smul_eq_mul, mul_one]

set_option maxHeartbeats 1600000 in
/-- **One fraction for both continued round trips.** If both continued round trips of `p₁`
and `p₂` are the same scalar on a nonempty open set where both are regular, then the fraction
extracted from `p₂ ∘ p₁` gives both round trips at every common regular parameter. -/
theorem exists_roundTrip_fraction (Y : SmoothRep.{0, u, uV} ℂ (levi χ))
    (p₁ : RationalOperatorContinuationData (pairFullDomainRegion χ K hK ψ hψ ψ' Y)
      (compactFamily χ hG K hK ψ hψ hψK ψ' hψ' hψ'K hδ Y))
    (p₂ : RationalOperatorContinuationData (pairFullDomainRegion χ K hK ψ' hψ' ψ Y)
      (compactFamily χ hG K hK ψ' hψ' hψ'K ψ hψ hψK hδ' Y))
    (hΩ₁ : (pairFullDomainRegion χ K hK ψ hψ ψ' Y).Nonempty)
    (hΩ₂ : (pairFullDomainRegion χ K hK ψ' hψ' ψ Y).Nonempty)
    {E : Set Xχ} (hE : IsOpen E) (hneE : E.Nonempty)
    (hE₁ : E ⊆ p₁.regularRegion) (hE₂ : E ⊆ p₂.regularRegion)
    (hscalar : ∀ y (hy : y ∈ E), ∃ c : ℂ,
      (p₂.continuedOperator ⟨y, hE₂ hy⟩).comp (p₁.continuedOperator ⟨y, hE₁ hy⟩) =
          c • LinearMap.id ∧
        (p₁.continuedOperator ⟨y, hE₁ hy⟩).comp (p₂.continuedOperator ⟨y, hE₂ hy⟩) =
          c • LinearMap.id)
    (v : CompactInductionPicture (commonDecomposition χ ψ hψ) K Y)
    (ℓ : CompactInductionPicture (commonDecomposition χ ψ hψ) K Y →ₗ[ℂ] ℂ) (hℓ : ℓ v = 1)
    (v' : CompactInductionPicture (commonDecomposition χ ψ' hψ') K Y)
    (ℓ' : CompactInductionPicture (commonDecomposition χ ψ' hψ') K Y →ₗ[ℂ] ℂ)
    (hℓ' : ℓ' v' = 1) :
    ∃ a b : Rχ, b ≠ 0 ∧
      continuedCompositeRationalScalar Lχ (parameterProjection_continuous χ)
        (parameterScheme_isConnectedReductive χ hG) p₁ p₂ hΩ₁ hΩ₂ v ℓ = ι a / ι b ∧
      ∀ (y : Xχ) (hy₁ : y ∈ p₁.regularRegion) (hy₂ : y ∈ p₂.regularRegion),
        b.val y ≠ 0 ∧
        (p₂.continuedOperator ⟨y, hy₂⟩).comp (p₁.continuedOperator ⟨y, hy₁⟩) =
            (a.val y / b.val y) • LinearMap.id ∧
          (p₁.continuedOperator ⟨y, hy₁⟩).comp (p₂.continuedOperator ⟨y, hy₂⟩) =
            (a.val y / b.val y) • LinearMap.id := by
  let hL := parameterScheme_isConnectedReductive χ hG
  let hp := parameterProjection_continuous χ
  obtain ⟨a, b, hb, hbR, hS, hval⟩ :=
    continuedCompositeRationalScalar_spec Lχ hp hL p₁ p₂ hΩ₁ hΩ₂ v ℓ
  obtain ⟨a', b', -, hbR', -, hval'⟩ :=
    continuedCompositeRationalScalar_spec Lχ hp hL p₂ p₁ hΩ₂ hΩ₁ v' ℓ'
  have hEc : E ⊆ p₁.regularRegion ∩ p₂.regularRegion := fun y hy => ⟨hE₁ hy, hE₂ hy⟩
  have hEc' : E ⊆ p₂.regularRegion ∩ p₁.regularRegion := fun y hy => ⟨hE₂ hy, hE₁ hy⟩
  have h₂₁ := rationalUnramifiedScalarContinuation Lχ hp hL hE hneE hEc
    (p₁.continuedComposite p₂) (p₁.continuedComposite_rational p₂) v ℓ hℓ
    (fun y hy => ⟨_, (hscalar y hy).choose_spec.1⟩)
  have h₁₂ := rationalUnramifiedScalarContinuation Lχ hp hL hE hneE hEc'
    (p₂.continuedComposite p₁) (p₂.continuedComposite_rational p₁) v' ℓ' hℓ'
    (fun y hy => ⟨_, (hscalar y hy).choose_spec.2⟩)
  -- the two fractions agree on `E`, hence everywhere
  have hagree : a * b' - a' * b = 0 := by
    apply rationalUnramifiedRegular_eq_zero_of_isOpen Lχ hp hL _ hE hneE
    intro y hy
    obtain ⟨c, hc₁, hc₂⟩ := hscalar y hy
    have e₁ : a.val y / b.val y = c := by
      rw [← hval ⟨y, hEc hy⟩]
      change endomorphismScalarCoefficient v ℓ ((p₂.continuedOperator ⟨y, (hEc hy).2⟩).comp
        (p₁.continuedOperator ⟨y, (hEc hy).1⟩)) = c
      rw [hc₁]
      exact coefficient_of_smul_id v ℓ hℓ c
    have e₂ : a'.val y / b'.val y = c := by
      rw [← hval' ⟨y, hEc' hy⟩]
      change endomorphismScalarCoefficient v' ℓ' ((p₁.continuedOperator ⟨y, (hEc' hy).2⟩).comp
        (p₂.continuedOperator ⟨y, (hEc' hy).1⟩)) = c
      rw [hc₂]
      exact coefficient_of_smul_id v' ℓ' hℓ' c
    have hb₁ := hbR ⟨y, hEc hy⟩
    have hb₂ := hbR' ⟨y, hEc' hy⟩
    change a.val y * b'.val y - a'.val y * b.val y = 0
    rw [div_eq_iff hb₁] at e₁
    rw [div_eq_iff hb₂] at e₂
    rw [e₁, e₂]
    ring
  refine ⟨a, b, hb, hS, fun y hy₁ hy₂ => ⟨hbR ⟨y, hy₁, hy₂⟩, ?_, ?_⟩⟩
  · have h := h₂₁ ⟨y, hy₁, hy₂⟩
    rw [show endomorphismScalarCoefficient v ℓ (p₁.continuedComposite p₂ ⟨y, hy₁, hy₂⟩) =
      a.val y / b.val y from hval ⟨y, hy₁, hy₂⟩] at h
    exact h
  · have h := h₁₂ ⟨y, hy₂, hy₁⟩
    have hb₁ := hbR ⟨y, hy₁, hy₂⟩
    have hb₂ := hbR' ⟨y, hy₂, hy₁⟩
    have hq : a'.val y / b'.val y = a.val y / b.val y := by
      have he := congrArg (fun t : Rχ => t.val y) hagree
      change a.val y * b'.val y - a'.val y * b.val y = 0 at he
      rw [div_eq_div_iff hb₂ hb₁]
      linear_combination -he
    rw [show endomorphismScalarCoefficient v' ℓ' (p₂.continuedComposite p₁ ⟨y, hy₂, hy₁⟩) =
      a'.val y / b'.val y from hval' ⟨y, hy₂, hy₁⟩, hq] at h
    exact h

set_option maxHeartbeats 1600000 in
/-- Under the hypotheses of `exists_roundTrip_fraction`, the fraction extracted from the round
trip `p₁ ∘ p₂` on the other compact picture is the same rational function. -/
theorem continuedCompositeRationalScalar_swap (Y : SmoothRep.{0, u, uV} ℂ (levi χ))
    (p₁ : RationalOperatorContinuationData (pairFullDomainRegion χ K hK ψ hψ ψ' Y)
      (compactFamily χ hG K hK ψ hψ hψK ψ' hψ' hψ'K hδ Y))
    (p₂ : RationalOperatorContinuationData (pairFullDomainRegion χ K hK ψ' hψ' ψ Y)
      (compactFamily χ hG K hK ψ' hψ' hψ'K ψ hψ hψK hδ' Y))
    (hΩ₁ : (pairFullDomainRegion χ K hK ψ hψ ψ' Y).Nonempty)
    (hΩ₂ : (pairFullDomainRegion χ K hK ψ' hψ' ψ Y).Nonempty)
    {E : Set Xχ} (hE : IsOpen E) (hneE : E.Nonempty)
    (hE₁ : E ⊆ p₁.regularRegion) (hE₂ : E ⊆ p₂.regularRegion)
    (hscalar : ∀ y (hy : y ∈ E), ∃ c : ℂ,
      (p₂.continuedOperator ⟨y, hE₂ hy⟩).comp (p₁.continuedOperator ⟨y, hE₁ hy⟩) =
          c • LinearMap.id ∧
        (p₁.continuedOperator ⟨y, hE₁ hy⟩).comp (p₂.continuedOperator ⟨y, hE₂ hy⟩) =
          c • LinearMap.id)
    (v : CompactInductionPicture (commonDecomposition χ ψ hψ) K Y)
    (ℓ : CompactInductionPicture (commonDecomposition χ ψ hψ) K Y →ₗ[ℂ] ℂ) (hℓ : ℓ v = 1)
    (v' : CompactInductionPicture (commonDecomposition χ ψ' hψ') K Y)
    (ℓ' : CompactInductionPicture (commonDecomposition χ ψ' hψ') K Y →ₗ[ℂ] ℂ)
    (hℓ' : ℓ' v' = 1) :
    continuedCompositeRationalScalar Lχ (parameterProjection_continuous χ)
        (parameterScheme_isConnectedReductive χ hG) p₂ p₁ hΩ₂ hΩ₁ v' ℓ' =
      continuedCompositeRationalScalar Lχ (parameterProjection_continuous χ)
        (parameterScheme_isConnectedReductive χ hG) p₁ p₂ hΩ₁ hΩ₂ v ℓ := by
  let hL := parameterScheme_isConnectedReductive χ hG
  let hp := parameterProjection_continuous χ
  have hinj := rationalUnramifiedFunctionField_algebraMap_injective Lχ hp hL
  obtain ⟨a, b, hb, hbR, hS, hval⟩ :=
    continuedCompositeRationalScalar_spec Lχ hp hL p₁ p₂ hΩ₁ hΩ₂ v ℓ
  obtain ⟨a', b', hb', hbR', hS', hval'⟩ :=
    continuedCompositeRationalScalar_spec Lχ hp hL p₂ p₁ hΩ₂ hΩ₁ v' ℓ'
  have hEc : E ⊆ p₁.regularRegion ∩ p₂.regularRegion := fun y hy => ⟨hE₁ hy, hE₂ hy⟩
  have hEc' : E ⊆ p₂.regularRegion ∩ p₁.regularRegion := fun y hy => ⟨hE₂ hy, hE₁ hy⟩
  have hagree : a * b' - a' * b = 0 := by
    apply rationalUnramifiedRegular_eq_zero_of_isOpen Lχ hp hL _ hE hneE
    intro y hy
    obtain ⟨c, hc₁, hc₂⟩ := hscalar y hy
    have e₁ : a.val y / b.val y = c := by
      rw [← hval ⟨y, hEc hy⟩]
      change endomorphismScalarCoefficient v ℓ ((p₂.continuedOperator ⟨y, (hEc hy).2⟩).comp
        (p₁.continuedOperator ⟨y, (hEc hy).1⟩)) = c
      rw [hc₁]
      exact coefficient_of_smul_id v ℓ hℓ c
    have e₂ : a'.val y / b'.val y = c := by
      rw [← hval' ⟨y, hEc' hy⟩]
      change endomorphismScalarCoefficient v' ℓ' ((p₁.continuedOperator ⟨y, (hEc' hy).2⟩).comp
        (p₂.continuedOperator ⟨y, (hEc' hy).1⟩)) = c
      rw [hc₂]
      exact coefficient_of_smul_id v' ℓ' hℓ' c
    have hb₁ := hbR ⟨y, hEc hy⟩
    have hb₂ := hbR' ⟨y, hEc' hy⟩
    change a.val y * b'.val y - a'.val y * b.val y = 0
    rw [div_eq_iff hb₁] at e₁
    rw [div_eq_iff hb₂] at e₂
    rw [e₁, e₂]
    ring
  have hbι : ι b ≠ 0 := fun h0 => hb (hinj (h0.trans (map_zero _).symm))
  have hbι' : ι b' ≠ 0 := fun h0 => hb' (hinj (h0.trans (map_zero _).symm))
  rw [hS, hS', div_eq_div_iff hbι' hbι, ← map_mul, ← map_mul]
  congr 1
  linear_combination -hagree

set_option hygiene false in
local notation "Γ" => RationalPoint F G.X
set_option hygiene false in
local notation "Uχ" => unitaryUnramifiedCharacters (normCharacters χ)

set_option maxHeartbeats 6400000 in
/-- **Pole data of an irreducible unitary common-Levi pair** (Waldspurger VI.4.1(ii), p. 312).
Let `Y` be irreducible and admissible with an invariant positive definite form, `K` stable
under both Levi projections, and `p₁`, `p₂` full-domain continuations of the compact integrals
from `P(ψ)` to `P(ψ')` and back, whose round trips are the same scalar on a nonempty open set
of common regular parameters. Let `S` be the fraction extracted from `p₂ ∘ p₁`; assume `S ≠ 0`
and `S⁻¹` regular at every unitary parameter. Then there are unitary pole presentations of
`p₁` and `p₂`, a product `Q` of unitary basis-coordinate roots clearing both, and a
presentation `n / d` of `S⁻¹` with `d` free of unitary zeros and `Q² ∣ n`. Moreover
`|Q|² |d| ≤ C |n|` at every unitary parameter. -/
theorem exists_pairPoleData
    (hbot : radical ψ ⊓ radical ψ' = ⊥)
    (hrec : ∀ m : levi χ,
      HaarModulus.closedRestrictCharacter (radical ψ) (radical_isClosed ψ) (levi χ)
          (commonDecomposition χ ψ hψ).levi_le_normalizer m *
        HaarModulus.closedRestrictCharacter (radical ψ') (radical_isClosed ψ') (levi χ)
          (commonDecomposition χ ψ' hψ').levi_le_normalizer m = 1)
    (hKsplit : ∀ p : parabolic ψ, (p : Γ) ∈ K →
      ((commonDecomposition χ ψ hψ).projection p : Γ) ∈ K)
    (hK'split : ∀ p : parabolic ψ', (p : Γ) ∈ K →
      ((commonDecomposition χ ψ' hψ').projection p : Γ) ∈ K)
    (Y : SmoothRep.{0, u, uV} ℂ (levi χ)) (hirr : Y.IsIrreducible) (hadm : Y.IsAdmissible)
    (bY : InvariantPositiveForm Y.representation)
    (p₁ : RationalOperatorContinuationData (pairFullDomainRegion χ K hK ψ hψ ψ' Y)
      (compactFamily χ hG K hK ψ hψ hψK ψ' hψ' hψ'K hδ Y))
    (p₂ : RationalOperatorContinuationData (pairFullDomainRegion χ K hK ψ' hψ' ψ Y)
      (compactFamily χ hG K hK ψ' hψ' hψ'K ψ hψ hψK hδ' Y))
    {D₁ D₂ : Set Xχ} (hD₁ : IsOpen D₁) (hne₁ : D₁.Nonempty)
    (hD₁Ω : D₁ ⊆ pairFullDomainRegion χ K hK ψ hψ ψ' Y)
    (hD₂ : IsOpen D₂) (hne₂ : D₂.Nonempty)
    (hD₂Ω : D₂ ⊆ pairFullDomainRegion χ K hK ψ' hψ' ψ Y)
    {E : Set Xχ} (hE : IsOpen E) (hneE : E.Nonempty)
    (hE₁ : E ⊆ p₁.regularRegion) (hE₂ : E ⊆ p₂.regularRegion)
    (hscalar : ∀ y (hy : y ∈ E), ∃ c : ℂ,
      (p₂.continuedOperator ⟨y, hE₂ hy⟩).comp (p₁.continuedOperator ⟨y, hE₁ hy⟩) =
          c • LinearMap.id ∧
        (p₁.continuedOperator ⟨y, hE₁ hy⟩).comp (p₂.continuedOperator ⟨y, hE₂ hy⟩) =
          c • LinearMap.id)
    (v : CompactInductionPicture (commonDecomposition χ ψ hψ) K Y)
    (ℓ : CompactInductionPicture (commonDecomposition χ ψ hψ) K Y →ₗ[ℂ] ℂ) (hℓ : ℓ v = 1)
    (v' : CompactInductionPicture (commonDecomposition χ ψ' hψ') K Y)
    (ℓ' : CompactInductionPicture (commonDecomposition χ ψ' hψ') K Y →ₗ[ℂ] ℂ)
    (hℓ' : ℓ' v' = 1)
    (hS : continuedCompositeRationalScalar Lχ (parameterProjection_continuous χ)
      (parameterScheme_isConnectedReductive χ hG) p₁ p₂ (hne₁.mono hD₁Ω) (hne₂.mono hD₂Ω)
        v ℓ ≠ 0)
    (hreg : RationalFunctionUnitaryRegular Lχ (parameterScheme_isConnectedReductive χ hG)
      (continuedCompositeRationalScalar Lχ (parameterProjection_continuous χ)
        (parameterScheme_isConnectedReductive χ hG) p₁ p₂ (hne₁.mono hD₁Ω) (hne₂.mono hD₂Ω)
          v ℓ)⁻¹) :
    ∃ (pres₁ : RationalOperatorPolePresentation Lχ p₁.denominator p₁.numerator)
      (pres₂ : RationalOperatorPolePresentation Lχ p₂.denominator p₂.numerator)
      (qs : List (RationalUnitaryBasisPole Lχ))
      (N₁ : Xχ → CompactInductionPicture (commonDecomposition χ ψ hψ) K Y →ₗ[ℂ]
        CompactInductionPicture (commonDecomposition χ ψ' hψ') K Y)
      (N₂ : Xχ → CompactInductionPicture (commonDecomposition χ ψ' hψ') K Y →ₗ[ℂ]
        CompactInductionPicture (commonDecomposition χ ψ hψ) K Y)
      (n d : Rχ),
      (∀ z : Uχ, d.val (unitaryToUnramified Lχ z) ≠ 0) ∧
      ι n / ι d = (continuedCompositeRationalScalar Lχ (parameterProjection_continuous χ)
        (parameterScheme_isConnectedReductive χ hG) p₁ p₂ (hne₁.mono hD₁Ω) (hne₂.mono hD₂Ω)
          v ℓ)⁻¹ ∧
      IsPolynomialOperatorOn Set.univ (fun z => N₁ z.val) ∧
      IsPolynomialOperatorOn Set.univ (fun z => N₂ z.val) ∧
      (∀ z, pres₁.factors.remainder.val z • (rationalUnitaryPoleProduct Lχ qs).val z •
        pres₁.numerator z = pres₁.denominator.val z • N₁ z) ∧
      (∀ z, pres₂.factors.remainder.val z • (rationalUnitaryPoleProduct Lχ qs).val z •
        pres₂.numerator z = pres₂.denominator.val z • N₂ z) ∧
      rationalUnitaryPoleProduct Lχ qs ^ 2 ∣ n ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Uχ,
        ‖(rationalUnitaryPoleProduct Lχ qs).val (unitaryToUnramified Lχ z)‖ ^ 2 *
            ‖d.val (unitaryToUnramified Lχ z)‖ ≤ C * ‖n.val (unitaryToUnramified Lχ z)‖ := by
  let hL := parameterScheme_isConnectedReductive χ hG
  let hp := parameterProjection_continuous χ
  let := rationalUnramifiedRegularFunctions_isDomain Lχ hp hL
  have hinj := rationalUnramifiedFunctionField_algebraMap_injective Lχ hp hL
  obtain ⟨pres₁⟩ := nonempty_polePresentation χ hG K hK ψ hψ hψK ψ' hψ' hψ'K hδ Y hirr hadm p₁
    hD₁ ⟨_, hne₁.some_mem⟩ hD₁Ω
  obtain ⟨pres₂⟩ := nonempty_polePresentation χ hG K hK ψ' hψ' hψ'K ψ hψ hψK hδ' Y hirr hadm p₂
    hD₂ ⟨_, hne₂.some_mem⟩ hD₂Ω
  obtain ⟨a, b, hb, hSab, hall⟩ := exists_roundTrip_fraction χ hG K hK ψ hψ hψK ψ' hψ' hψ'K hδ
    hδ' Y p₁ p₂ (hne₁.mono hD₁Ω) (hne₂.mono hD₂Ω) hE hneE hE₁ hE₂ hscalar v ℓ hℓ v' ℓ' hℓ'
  have ha : a ≠ 0 := by
    rintro rfl
    apply hS
    rw [hSab, map_zero, zero_div]
  have hbι : ι b ≠ 0 := fun h0 => hb (hinj (h0.trans (map_zero _).symm))
  have haι : ι a ≠ 0 := fun h0 => ha (hinj (h0.trans (map_zero _).symm))
  have hinv : (continuedCompositeRationalScalar Lχ hp hL p₁ p₂ (hne₁.mono hD₁Ω)
      (hne₂.mono hD₂Ω) v ℓ)⁻¹ = ι b / ι a := by
    rw [hSab, inv_div]
  have hreg' : RationalFunctionUnitaryRegular Lχ hL (ι b / ι a) := by
    rw [← hinv]
    exact hreg
  obtain ⟨nn, dd, hdd, hcross⟩ := UnitaryRegularScalarPresentation.ofUnitaryRegular Lχ hL b a ha
    hreg'
  have hnd : nn * a = dd * b := by
    rw [mul_comm]
    exact hcross
  have hv : v ≠ 0 := by
    rintro rfl
    rw [map_zero] at hℓ
    exact zero_ne_one hℓ
  obtain ⟨qs, N₁, N₂, hN₁, hN₂, hc₁, hc₂, hdiv, hbd⟩ := exists_pairPoleClearing χ hG K hK ψ hψ
    hψK ψ' hψ' hψ'K hbot hrec hδ hδ' hKsplit hK'split Y hadm bY p₁ p₂ hD₁ hne₁ hD₁Ω hD₂ hne₂
    hD₂Ω pres₁ pres₂ a b hb (fun y hy₁ hy₂ _ => (hall y hy₁ hy₂).2) nn dd hdd hnd v hv
  refine ⟨pres₁, pres₂, qs, N₁, N₂, nn, dd, hdd, ?_, hN₁, hN₂, hc₁, hc₂, hdiv, hbd⟩
  rw [hinv]
  have hdι : ι dd ≠ 0 := by
    intro h0
    apply hdd 1
    have hd0 : dd = 0 := hinj (h0.trans (map_zero _).symm)
    rw [hd0]
    rfl
  rw [div_eq_div_iff hdι haι, ← map_mul, ← map_mul, hnd, mul_comm]

set_option maxHeartbeats 6400000 in
/-- **A given root product clears an irreducible unitary common-Levi pair.** In the setting of
`exists_pairPoleData`, let `Q` be a regular function with `|Q(y)|² ≤ C |S⁻¹(y)|` at every
unitary parameter `y`. Then there are unitary pole presentations of `p₁` and `p₂` whose unitary
poles are both cleared by `Q`: the cleared quotients have the presentation remainders, free of
unitary zeros, as denominators. -/
theorem exists_pairPoleData_of_sqBound
    (hbot : radical ψ ⊓ radical ψ' = ⊥)
    (hrec : ∀ m : levi χ,
      HaarModulus.closedRestrictCharacter (radical ψ) (radical_isClosed ψ) (levi χ)
          (commonDecomposition χ ψ hψ).levi_le_normalizer m *
        HaarModulus.closedRestrictCharacter (radical ψ') (radical_isClosed ψ') (levi χ)
          (commonDecomposition χ ψ' hψ').levi_le_normalizer m = 1)
    (hKsplit : ∀ p : parabolic ψ, (p : Γ) ∈ K →
      ((commonDecomposition χ ψ hψ).projection p : Γ) ∈ K)
    (hK'split : ∀ p : parabolic ψ', (p : Γ) ∈ K →
      ((commonDecomposition χ ψ' hψ').projection p : Γ) ∈ K)
    (Y : SmoothRep.{0, u, uV} ℂ (levi χ)) (hirr : Y.IsIrreducible) (hadm : Y.IsAdmissible)
    (bY : InvariantPositiveForm Y.representation)
    (p₁ : RationalOperatorContinuationData (pairFullDomainRegion χ K hK ψ hψ ψ' Y)
      (compactFamily χ hG K hK ψ hψ hψK ψ' hψ' hψ'K hδ Y))
    (p₂ : RationalOperatorContinuationData (pairFullDomainRegion χ K hK ψ' hψ' ψ Y)
      (compactFamily χ hG K hK ψ' hψ' hψ'K ψ hψ hψK hδ' Y))
    {D₁ D₂ : Set Xχ} (hD₁ : IsOpen D₁) (hne₁ : D₁.Nonempty)
    (hD₁Ω : D₁ ⊆ pairFullDomainRegion χ K hK ψ hψ ψ' Y)
    (hD₂ : IsOpen D₂) (hne₂ : D₂.Nonempty)
    (hD₂Ω : D₂ ⊆ pairFullDomainRegion χ K hK ψ' hψ' ψ Y)
    {E : Set Xχ} (hE : IsOpen E) (hneE : E.Nonempty)
    (hE₁ : E ⊆ p₁.regularRegion) (hE₂ : E ⊆ p₂.regularRegion)
    (hscalar : ∀ y (hy : y ∈ E), ∃ c : ℂ,
      (p₂.continuedOperator ⟨y, hE₂ hy⟩).comp (p₁.continuedOperator ⟨y, hE₁ hy⟩) =
          c • LinearMap.id ∧
        (p₁.continuedOperator ⟨y, hE₁ hy⟩).comp (p₂.continuedOperator ⟨y, hE₂ hy⟩) =
          c • LinearMap.id)
    (v : CompactInductionPicture (commonDecomposition χ ψ hψ) K Y)
    (ℓ : CompactInductionPicture (commonDecomposition χ ψ hψ) K Y →ₗ[ℂ] ℂ) (hℓ : ℓ v = 1)
    (v' : CompactInductionPicture (commonDecomposition χ ψ' hψ') K Y)
    (ℓ' : CompactInductionPicture (commonDecomposition χ ψ' hψ') K Y →ₗ[ℂ] ℂ)
    (hℓ' : ℓ' v' = 1)
    (hS : continuedCompositeRationalScalar Lχ (parameterProjection_continuous χ)
      (parameterScheme_isConnectedReductive χ hG) p₁ p₂ (hne₁.mono hD₁Ω) (hne₂.mono hD₂Ω)
        v ℓ ≠ 0)
    (hreg : RationalFunctionUnitaryRegular Lχ (parameterScheme_isConnectedReductive χ hG)
      (continuedCompositeRationalScalar Lχ (parameterProjection_continuous χ)
        (parameterScheme_isConnectedReductive χ hG) p₁ p₂ (hne₁.mono hD₁Ω) (hne₂.mono hD₂Ω)
          v ℓ)⁻¹)
    (Q : Rχ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ z : Uχ, ‖Q.val (unitaryToUnramified Lχ z)‖ ^ 2 ≤
      C * ‖rationalUnitaryValue Lχ (parameterScheme_isConnectedReductive χ hG) _ hreg z‖) :
    ∃ (pres₁ : RationalOperatorPolePresentation Lχ p₁.denominator p₁.numerator)
      (pres₂ : RationalOperatorPolePresentation Lχ p₂.denominator p₂.numerator)
      (N₁ : Xχ → CompactInductionPicture (commonDecomposition χ ψ hψ) K Y →ₗ[ℂ]
        CompactInductionPicture (commonDecomposition χ ψ' hψ') K Y)
      (N₂ : Xχ → CompactInductionPicture (commonDecomposition χ ψ' hψ') K Y →ₗ[ℂ]
        CompactInductionPicture (commonDecomposition χ ψ hψ) K Y),
      IsPolynomialOperatorOn Set.univ (fun z => N₁ z.val) ∧
      IsPolynomialOperatorOn Set.univ (fun z => N₂ z.val) ∧
      (∀ z, pres₁.factors.remainder.val z • Q.val z • pres₁.numerator z =
        pres₁.denominator.val z • N₁ z) ∧
      (∀ z, pres₂.factors.remainder.val z • Q.val z • pres₂.numerator z =
        pres₂.denominator.val z • N₂ z) := by
  let hL := parameterScheme_isConnectedReductive χ hG
  let hp := parameterProjection_continuous χ
  let := rationalUnramifiedRegularFunctions_isDomain Lχ hp hL
  have hinj := rationalUnramifiedFunctionField_algebraMap_injective Lχ hp hL
  obtain ⟨pres₁⟩ := nonempty_polePresentation χ hG K hK ψ hψ hψK ψ' hψ' hψ'K hδ Y hirr hadm p₁
    hD₁ ⟨_, hne₁.some_mem⟩ hD₁Ω
  obtain ⟨pres₂⟩ := nonempty_polePresentation χ hG K hK ψ' hψ' hψ'K ψ hψ hψK hδ' Y hirr hadm p₂
    hD₂ ⟨_, hne₂.some_mem⟩ hD₂Ω
  obtain ⟨a, b, hb, hSab, hall⟩ := exists_roundTrip_fraction χ hG K hK ψ hψ hψK ψ' hψ' hψ'K hδ
    hδ' Y p₁ p₂ (hne₁.mono hD₁Ω) (hne₂.mono hD₂Ω) hE hneE hE₁ hE₂ hscalar v ℓ hℓ v' ℓ' hℓ'
  have ha : a ≠ 0 := by
    rintro rfl
    apply hS
    rw [hSab, map_zero, zero_div]
  have hinv : (continuedCompositeRationalScalar Lχ hp hL p₁ p₂ (hne₁.mono hD₁Ω)
      (hne₂.mono hD₂Ω) v ℓ)⁻¹ = ι b / ι a := by
    rw [hSab, inv_div]
  have hreg' : RationalFunctionUnitaryRegular Lχ hL (ι b / ι a) := by
    rw [← hinv]
    exact hreg
  obtain ⟨nn, dd, hdd, hcross⟩ := UnitaryRegularScalarPresentation.ofUnitaryRegular Lχ hL b a ha
    hreg'
  have hnd : nn * a = dd * b := by
    rw [mul_comm]
    exact hcross
  have haι : ι a ≠ 0 := fun h0 => ha (hinj (h0.trans (map_zero _).symm))
  have hdι : ι dd ≠ 0 := by
    intro h0
    apply hdd 1
    have hd0 : dd = 0 := hinj (h0.trans (map_zero _).symm)
    rw [hd0]
    rfl
  have hpres : (continuedCompositeRationalScalar Lχ hp hL p₁ p₂ (hne₁.mono hD₁Ω)
      (hne₂.mono hD₂Ω) v ℓ)⁻¹ = ι nn / ι dd := by
    rw [hinv, div_eq_div_iff haι hdι, ← map_mul, ← map_mul, hnd, mul_comm]
  have hbound' : ∀ z : Uχ, ‖Q.val (unitaryToUnramified Lχ z)‖ ^ 2 *
      ‖dd.val (unitaryToUnramified Lχ z)‖ ≤ C * ‖nn.val (unitaryToUnramified Lχ z)‖ := by
    intro z
    have hval := rationalUnitaryValue_eq Lχ hL hreg z (hdd z) hpres
    have hz := hbound z
    rw [hval, norm_div] at hz
    have hdpos : 0 < ‖dd.val (unitaryToUnramified Lχ z)‖ := norm_pos_iff.mpr (hdd z)
    calc ‖Q.val (unitaryToUnramified Lχ z)‖ ^ 2 * ‖dd.val (unitaryToUnramified Lχ z)‖ ≤
          C * (‖nn.val (unitaryToUnramified Lχ z)‖ / ‖dd.val (unitaryToUnramified Lχ z)‖) *
            ‖dd.val (unitaryToUnramified Lχ z)‖ :=
          mul_le_mul_of_nonneg_right hz hdpos.le
      _ = C * ‖nn.val (unitaryToUnramified Lχ z)‖ := by
          field_simp
  obtain ⟨N₁, N₂, hN₁, hN₂, hc₁, hc₂⟩ := exists_pairPoleClearing_of_sqBound χ hG K hK ψ hψ
    hψK ψ' hψ' hψ'K hbot hrec hδ hδ' hKsplit hK'split Y hadm bY p₁ p₂ hD₁ hne₁ hD₁Ω hD₂ hne₂
    hD₂Ω pres₁ pres₂ a b hb (fun y hy₁ hy₂ _ => (hall y hy₁ hy₂).2) nn dd hdd hnd Q C hC
    hbound'
  exact ⟨pres₁, pres₂, N₁, N₂, hN₁, hN₂, hc₁, hc₂⟩

end Langlands.Plancherel.DynamicCommonLeviPairPoleData
