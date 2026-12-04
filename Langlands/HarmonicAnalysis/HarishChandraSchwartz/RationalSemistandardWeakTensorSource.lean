import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalDynamicWeakCoefficientTensor
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketOppositeThresholdProof

/-! # The source coefficient tensor of a semistandard weak packet -/

noncomputable section

set_option maxRecDepth 4096

universe u uV

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Topology
open scoped CategoryTheory.MonObj
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Plancherel
open Langlands.Jacquet

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

open WeylOrbits InvariantComparison

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G} {hG : IsConnectedReductive G}

local instance weakTensorParabolicLocallyCompact (p : SemistandardSpectralIndex i) :
    LocallyCompactSpace (parabolic p) := (isClosed_parabolic p).locallyCompactSpace

/-- Reading a coefficient tensor at the dynamic opposite Levi point gives
the original weak constant term on the literal Levi. -/
theorem oppositeWeakConstantTerm_eq_dynamicWeakCoefficientTensor
    {q : SemistandardSpectralIndex i} (rq : CocharacterPresentation hG q)
    (τ : Fˣ) (hτ : Tendsto (fun n : ℕ => (τ : F) ^ n) atTop (𝓝 0))
    (π : SmoothRep.{0, u, uV} ℂ (rationalPoints G)) (hπ : π.IsAdmissible)
    (w : CoefficientTensor π) (x : levi q) :
    letI := hG.smooth
    oppositeWeakConstantTerm rq τ (fun g => coefficientTensorMap π w g) x =
      dynamicWeakCoefficientTensor (Dynamic.inverseCocharacter rq.hom) τ hτ π hπ w
        ⟨x.val, levi_le_oppositeDynamicLevi rq x.property⟩ :=
  rfl

/-- The weak term may be evaluated using any presentation of exactly the
inverse cocharacter and the corresponding point of its Levi. -/
theorem oppositeWeakConstantTerm_eq_dynamicWeakCoefficientTensor_of_cocharacter_eq
    {q : SemistandardSpectralIndex i} (rq : CocharacterPresentation hG q)
    (ξ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (hξ : ξ = Dynamic.inverseCocharacter rq.hom)
    (τ : Fˣ) (hτ : Tendsto (fun n : ℕ => (τ : F) ^ n) atTop (𝓝 0))
    (π : SmoothRep.{0, u, uV} ℂ (rationalPoints G)) (hπ : π.IsAdmissible)
    (w : CoefficientTensor π) (x : levi q)
    (y : DynamicOppositeStandardIntertwining.levi ξ) (hy : y.val = x.val) :
    letI := hG.smooth
    oppositeWeakConstantTerm rq τ (fun g => coefficientTensorMap π w g) x =
      dynamicWeakCoefficientTensor ξ τ hτ π hπ w y := by
  subst ξ
  let := hG.smooth
  exact (oppositeWeakConstantTerm_eq_dynamicWeakCoefficientTensor rq τ hτ π hπ w x).trans
    (congrArg (dynamicWeakCoefficientTensor _ τ hτ π hπ w) (Subtype.ext hy.symm))

variable {T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F))}
  {a : ∀ p, (T p).toGrp ⟶ (chosenLeviModel p).scheme} {ha : ∀ p, IsSplitComponent (a p)}
  [∀ p, ((chosenLeviModel p).splitCenter (a p)).Normal]
  [∀ p, MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  {mu : ∀ p, Measure (levi p ⧸ (chosenLeviModel p).splitCenter (a p))}
  [∀ p, (mu p).IsHaarMeasure]
  {d : ∀ p : SemistandardSpectralIndex i, CompactData p}
  (C : WeylSectionComparisonData.{u, uV} a ha mu d hG)
  (t : RationalSemistandardTheta.{u, uV} a ha mu)

set_option hygiene false in
local notation "M" => chosenLeviModel t.1
set_option hygiene false in
local notation "Z" => (M).splitCenter (a t.1)
set_option hygiene false in
local notation "hZ" => (M).splitCenter_le_center (a t.1) (ha t.1)
set_option hygiene false in
local notation "π₀" => orbitRepresentative M (a t.1) (ha t.1) (mu t.1) t.2
set_option hygiene false in
local notation "hsq" => orbitRepresentative_isSquareIntegrable M (a t.1) (ha t.1) (mu t.1) t.2
set_option hygiene false in
local notation "ω" => discreteSeriesOrbitMap Z hZ (mu t.1) (M).normCharacters
  (discreteSeriesClass Z hZ (mu t.1) π₀ hsq)

variable (z : unitaryUnramifiedCharacters (M).normCharacters)

/-- The literal inducing object at the indicated unitary parameter. -/
abbrev weakPacketTwist :=
  IrreducibleAdmissibleRep.twist
    (unitaryUnramifiedInclusion (M).normCharacters z).val.toMonoidHom
    (unramifiedCharacter_isOpen_ker (M).normCharacters
      (unitaryUnramifiedInclusion (M).normCharacters z)) π₀

/-- The actual twisted inducing object, regarded as an index of the
coherent section space. -/
def weakPacketRepresentative :
    UnitaryOrbitRepresentative (M).normCharacters π₀ :=
  ⟨weakPacketTwist t z, z, rfl⟩

/-- The explicit twist and the orbit map give the same discrete-series
class. -/
theorem weakPacketRepresentative_orbit :
    unitaryOrbitRepresentativeDiscreteSeriesOrbit (M).normCharacters π₀ Z hZ (mu t.1)
      hsq (weakPacketRepresentative t z) = ω z := by
  apply Subtype.ext
  rw [discreteSeriesOrbitMap_val]
  apply Subtype.ext
  rfl

set_option maxHeartbeats 3200000 in
/-- The orbit coefficient at the unitary parameter is a tensor coefficient
of the induction of the literal twist. -/
theorem exists_coefficientTensor_eq_componentCoefficient_twist
    (Y : rationalSemistandardThetaComponentSpace.{u, uV} a ha mu d t) :
    let I := (normalizedInductionFunctor (decomposition t.1) (isClosed_radical t.1)).obj
      (weakPacketTwist t z).obj
    ∃ w : CoefficientTensor I,
      coefficientTensorMap I w = C.componentCoefficient t Y (ω z) := by
  dsimp only
  have : LocallyCompactSpace (parabolic t.1) :=
    (isClosed_parabolic t.1).locallyCompactSpace
  have h := componentCoefficient_mem_coefficientFunctionSpace C t Y
    (weakPacketRepresentative t z)
  rw [weakPacketRepresentative_orbit] at h
  rw [coefficientFunctionSpace_eq_map] at h
  obtain ⟨_, ⟨w, rfl⟩, hw⟩ := h
  exact ⟨w, LocallyConstant.ext fun x => congrFun hw x⟩

set_option maxHeartbeats 1600000 in
/-- Reading a literal section at the circle coordinates of a unitary
character gives its coefficient at the corresponding orbit point. -/
theorem componentCoefficient_eq_parameter_coefficient
    (Y : rationalSemistandardThetaComponentSpace.{u, uV} a ha mu d t) :
    let m := M
    let p := t.1
    let compact := d p
    let A := unitaryOrbitParameterRepresentative m.normCharacters π₀
      m.unitaryCoordinates.toMulEquiv (m.unitaryCoordinates z)
    C.componentCoefficient t Y (ω z) =
      CompactInduction.coefficientMap (decomposition p) (isClosed_radical p) A.val.obj
        compact.compact compact.isCompact (isClosed_parabolic p) compact.projection_continuous
        compact.factorization_mem (RationalSemistandard.ambient_modularCharacter hG)
        (RationalSemistandard.parabolic_modularCharacter hG m (C.presentation p) compact)
        A.val.property.2 (Y.val A) := by
  dsimp only
  obtain ⟨A, hA'⟩ : ∃ A, A = unitaryOrbitParameterRepresentative (M).normCharacters π₀
      (M).unitaryCoordinates.toMulEquiv ((M).unitaryCoordinates z) := ⟨_, rfl⟩
  rw [← hA']
  have hz : unitaryTorusParameter (M).normCharacters (M).unitaryCoordinates.toMulEquiv
      ((M).unitaryCoordinates z) = unitaryUnramifiedInclusion (M).normCharacters z :=
    congrArg (unitaryUnramifiedInclusion (M).normCharacters)
      ((M).unitaryCoordinates.toMulEquiv.symm_apply_apply z)
  have hA : A = weakPacketRepresentative t z := by
    rw [hA']
    apply Subtype.ext
    show IrreducibleAdmissibleRep.twist
        (unitaryTorusParameter (M).normCharacters (M).unitaryCoordinates.toMulEquiv
          ((M).unitaryCoordinates z)).val.toMonoidHom _ π₀ =
      IrreducibleAdmissibleRep.twist (unitaryUnramifiedInclusion (M).normCharacters z).val.toMonoidHom
        _ π₀
    exact congrArg (fun c : unramifiedCharacters (M).normCharacters =>
      IrreducibleAdmissibleRep.twist c.val.toMonoidHom
        (unramifiedCharacter_isOpen_ker (M).normCharacters c) π₀) hz
  have hOrbit :
      unitaryOrbitRepresentativeDiscreteSeriesOrbit (M).normCharacters π₀ Z hZ (mu t.1)
        hsq A = ω z := by
    rw [hA]
    exact weakPacketRepresentative_orbit t z
  rw [← hOrbit]
  have h1 := SourcePacket.coefficientMap_representative hG (M) (C.presentation t.1) (d t.1)
    π₀ Z hZ (mu t.1) hsq Y A
  have hmap : unitaryOrbitRepresentativeCoefficientMap (decomposition t.1) (isClosed_radical t.1)
      (isClosed_parabolic t.1) (d t.1).compact (d t.1).isCompact (d t.1).factorization
      (RationalSemistandard.ambient_modularCharacter hG)
      (RationalSemistandard.parabolic_modularCharacter hG (M) (C.presentation t.1) (d t.1))
      (M).normCharacters π₀ (d t.1).projection_continuous A =
    CompactInduction.coefficientMap (decomposition t.1) (isClosed_radical t.1) A.val.obj
      (d t.1).compact (d t.1).isCompact (isClosed_parabolic t.1) (d t.1).projection_continuous
      (d t.1).factorization_mem (RationalSemistandard.ambient_modularCharacter hG)
      (RationalSemistandard.parabolic_modularCharacter hG (M) (C.presentation t.1) (d t.1))
      A.val.property.2 := rfl
  rw [hmap] at h1
  exact h1

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
