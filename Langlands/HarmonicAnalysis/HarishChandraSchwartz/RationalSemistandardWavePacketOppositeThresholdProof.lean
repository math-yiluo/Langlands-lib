import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntegralReduction
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalOrbitConstantTermThresholdProof
import Langlands.Representation.Plancherel.NormalizedCompactPicture
import Langlands.Representation.Jacquet.DynamicFixedDimensionThreshold

/-! # The uniform constant-term threshold along the opposite parabolic

Proof of `OppositeConstantTermThresholdStatement` (Waldspurger, proof of Proposition VI.4.1,
printed p. 307, from I.5 and Proposition I.4.3). For a good compact open subgroup `K₂` of the
Casselman data of `P̄' = P(χ⁻¹)` inside `H` and inside the compact subgroup of the compact
picture, every orbit coefficient `E^G_P Y_ω` of a section `Y` fixed by `H` in both factors lies
in the span of the coefficients of `K₂`-fixed vectors and `K₂`-fixed smooth functionals of the
induced representation `I_P^G(π ⊗ χ_ω)`. All these induced representations restrict to one
compact picture, so their `K₂`-fixed vectors have one common dimension `N`, and the dimension
threshold of `Jacquet.dynamicConstantTerm_pow_of_mem_span_fixedCoefficients` gives the identity
for every `n ≥ N`.
-/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj NNReal
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Haar Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

open WeylOrbits WeylSections WeylDescent InvariantComparison

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G} {hG : IsConnectedReductive G}

variable {T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F))}
  {a : ∀ p, (T p).toGrp ⟶ (chosenLeviModel p).scheme} {ha : ∀ p, IsSplitComponent (a p)}
  [∀ p, ((chosenLeviModel p).splitCenter (a p)).Normal]
  [∀ p, MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  {mu : ∀ p, Measure (levi p ⧸ (chosenLeviModel p).splitCenter (a p))}
  [∀ p, (mu p).IsHaarMeasure]
  {d : ∀ p : SemistandardSpectralIndex i, CompactData p}
  (C : WeylSectionComparisonData.{u, uV} a ha mu d hG)

set_option hygiene false in
local notation "Theta" => RationalSemistandardTheta.{u, uV} a ha mu
set_option hygiene false in
local notation "Sections" => rationalSemistandardThetaComponentSpace.{u, uV} a ha mu d
set_option hygiene false in
local notation "Model" t:max => chosenLeviModel t.1
set_option hygiene false in
local notation "rep" t:max => orbitRepresentative (Model t) (a t.1) (ha t.1) (mu t.1) t.2
set_option hygiene false in
local notation "sq" t:max => orbitRepresentative_isSquareIntegrable
  (Model t) (a t.1) (ha t.1) (mu t.1) t.2
set_option hygiene false in
local notation "center" t:max => (Model t).splitCenter (a t.1)
set_option hygiene false in
local notation "central" t:max => (Model t).splitCenter_le_center (a t.1) (ha t.1)
set_option hygiene false in
local notation "act" t:max => SourceForm.smoothAction (Model t) (d t.1) (rep t)

/-- An orbit coefficient `E^G_P Y_ω` of a section `Y` fixed by a subgroup `H` in both factors of
the smooth action is invariant under left and right translation by `H`. -/
theorem componentCoefficient_biInvariant (t : Theta) (H : Subgroup (rationalPoints G))
    (Y : Sections t) (hY₁ : ∀ h ∈ H, (act t) (h, 1) Y = Y) (hY₂ : ∀ h ∈ H, (act t) (1, h) Y = Y)
    (ω : GlobalForm.OrbitPoint a ha mu t) {k l : rationalPoints G} (hk : k ∈ H) (hl : l ∈ H)
    (g : rationalPoints G) :
    C.componentCoefficient t Y ω (k * g * l) = C.componentCoefficient t Y ω g := by
  have h₁ := componentCoefficient_act C t (l, 1) Y ω (k * g)
  have h₂ := componentCoefficient_act C t (1, k⁻¹) Y ω g
  rw [hY₁ l hl] at h₁
  rw [hY₂ k⁻¹ (H.inv_mem hk)] at h₂
  simp only [inv_one, one_mul, inv_inv, mul_one] at h₁ h₂
  rw [← h₁, h₂]

/-- **Orbit coefficients are coefficients of the induced representation.** At an orbit point
`ω` with representative `A`, the orbit coefficient `E^G_P Y_ω` lies in Waldspurger's coefficient
space of the normalized induced representation `I_P^G A`. -/
theorem componentCoefficient_mem_coefficientFunctionSpace (t : Theta) (Y : Sections t)
    (A : UnitaryOrbitRepresentative (Model t).normCharacters (rep t)) :
    have : LocallyCompactSpace (parabolic t.1) := (isClosed_parabolic t.1).locallyCompactSpace
    (⇑(C.componentCoefficient t Y (unitaryOrbitRepresentativeDiscreteSeriesOrbit
        (Model t).normCharacters (rep t) (center t) (central t) (mu t.1) (sq t) A)) :
          rationalPoints G → ℂ) ∈
      coefficientFunctionSpace
        ((normalizedInductionFunctor (decomposition t.1) (isClosed_radical t.1)).obj A.val.obj) := by
  intro
  have hcover : ∀ g : rationalPoints G, ∃ p ∈ parabolic t.1, ∃ k ∈ ((d t.1).compact : Set _),
      g = p * k := fun g => by
    obtain ⟨p, k, hg⟩ := (d t.1).factorization g
    exact ⟨p, p.property, k, k.property, hg⟩
  have hrep := congrArg (fun f : LocallyConstant (rationalPoints G) ℂ =>
    (⇑f : rationalPoints G → ℂ))
    (SourcePacket.coefficientMap_representative hG (Model t) (C.presentation t.1) (d t.1) (rep t)
      (center t) (central t) (mu t.1) (sq t) Y A)
  refine (congrArg (fun f : rationalPoints G → ℂ => f ∈ coefficientFunctionSpace
    ((normalizedInductionFunctor (decomposition t.1) (isClosed_radical t.1)).obj A.val.obj))
    hrep).mpr ?_
  have hmem := (CompactInduction.range_coefficientMap (decomposition t.1) (isClosed_radical t.1)
    A.val.obj (d t.1).compact (d t.1).isCompact (isClosed_parabolic t.1)
    (d t.1).projection_continuous hcover (ambient_modularCharacter hG)
    (parabolic_modularCharacter hG (Model t) (C.presentation t.1) (d t.1))
    A.val.property.2).le (LinearMap.mem_range_self _ (Y.val A))
  obtain ⟨s, hs⟩ := hmem
  rw [coefficientFunctionSpace_eq_map]
  refine ⟨_, ⟨s, rfl⟩, ?_⟩
  exact (congrArg DFunLike.coe hs).trans rfl

variable [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  [∀ p, IsAffine (T p).X.left] [∀ p, (rationalPoints.map (a p)).range.Normal]
  (hindex : ∀ p, (RenardCartan.splitValuationImage (a p)).FiniteIndex)
  (Q : ∀ t : Theta, OrbitPacketData (C.presentation t.1) (base a ha mu t))

variable {ν : cocharacterLattice S} {K : OpenSubgroup (rationalPoints G)}
  (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup)
  {N : ℕ} [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N))
  (hi : IsMaximalSplitTorus i)

/-- **The uniform constant-term threshold along the opposite parabolic** (Waldspurger, proof of
Proposition VI.4.1, p. 307, from I.5 and Proposition I.4.3): `OppositeConstantTermThresholdStatement`
holds for all its data. -/
theorem oppositeConstantTermThreshold :
    OppositeConstantTermThresholdStatement C hindex Q hK hPK ρ hi := by
  classical
  intro _ _ _ _ _ _ τ hτ t q H _
  have := hG.smooth
  let : LocallyCompactSpace (parabolic t.1) := (isClosed_parabolic t.1).locallyCompactSpace
  have hcover : ∀ g : rationalPoints G, ∃ p ∈ parabolic t.1, ∃ k ∈ ((d t.1).compact : Set _),
      g = p * k := fun g => by
    obtain ⟨p, k, hg⟩ := (d t.1).factorization g
    exact ⟨p, p.property, k, k.property, hg⟩
  let : CompactSpace (Induction.LeftQuotient (parabolic t.1)) :=
    Induction.compactSpace_leftQuotient_of_compact_representatives (parabolic t.1)
      (d t.1).isCompact hcover
  -- a good subgroup of the Casselman data of `P(χ⁻¹)` inside `H` and the compact subgroup
  obtain ⟨K₂, hK₂, hK₂le⟩ := (Jacquet.dynamicCasselmanPairingData
    (Dynamic.inverseCocharacter (C.presentation q).hom) τ hτ).exists_good_le
      (H ⊓ (d t.1).compact)
  have hK₂c : IsCompact (K₂ : Set (rationalPoints G)) :=
    (Jacquet.dynamicCasselmanPairingData
      (Dynamic.inverseCocharacter (C.presentation q).hom) τ hτ).isCompact K₂ hK₂
  have hK₂H : ∀ x ∈ K₂, x ∈ H := fun x hx => (hK₂le hx).1
  have hK₂K : K₂.toSubgroup ≤ (d t.1).compact.toSubgroup := fun x hx => (hK₂le hx).2
  -- the common dimension of the `K₂`-fixed vectors of the compact picture
  refine ⟨Module.finrank ℂ (fixedVectors
    (Induction.smoothInduced ((parabolic t.1).comap (d t.1).compact.toSubgroup.subtype)
      (compactPictureInducingRepresentation (decomposition t.1) (d t.1).compact (rep t).obj))
    (K₂.toSubgroup.comap (d t.1).compact.toSubgroup.subtype)), ?_⟩
  intro Y hY₁ hY₂ ω n hn
  obtain ⟨ψ, hψ⟩ := ω.property
  let R : UnitaryOrbitRepresentative (Model t).normCharacters (rep t) :=
    ⟨IrreducibleAdmissibleRep.twist
      (unitaryUnramifiedInclusion (Model t).normCharacters ψ).val.toMonoidHom
      (unramifiedCharacter_isOpen_ker (Model t).normCharacters
        (unitaryUnramifiedInclusion (Model t).normCharacters ψ)) (rep t),
      ψ, rfl⟩
  have hω : unitaryOrbitRepresentativeDiscreteSeriesOrbit (Model t).normCharacters (rep t)
      (center t) (central t) (mu t.1) (sq t) R = ω :=
    Subtype.ext hψ
  have hf := componentCoefficient_mem_coefficientFunctionSpace C t Y R
  rw [hω] at hf
  have hspan := mem_span_fixedCoefficients_of_biInvariant _ K₂ hK₂c hf
    (fun k hk l hl g => componentCoefficient_biInvariant C t H Y hY₁ hY₂ ω (hK₂H k hk)
      (hK₂H l hl) g)
  have hX := normalizedInductionFunctor_obj_isAdmissible (decomposition t.1)
    (isClosed_radical t.1) (d t.1).projection_continuous R.val.obj R.val.property.2
  have hd := (finrank_fixedVectors_eq_of_equiv_comp hK₂K _ _
    (unramifiedNormalizedInductionCompactEquiv (decomposition t.1) (d t.1).compact
      (isClosed_radical t.1) (isClosed_parabolic t.1) (d t.1).isCompact (d t.1).factorization
      (Model t).normCharacters (Model t).continuous_normCharacters (d t.1).projection_continuous
      (unitaryUnramifiedInclusion (Model t).normCharacters ψ) (rep t).obj)).le
  exact (Jacquet.dynamicConstantTerm_pow_of_mem_span_fixedCoefficients
    (Dynamic.inverseCocharacter (C.presentation q).hom) τ hτ _ hX K₂ hK₂ hd hspan).2 n hn

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
