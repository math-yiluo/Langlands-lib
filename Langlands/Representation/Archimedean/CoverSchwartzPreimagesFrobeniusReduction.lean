import Langlands.Representation.Archimedean.CoverJacquetFrobeniusSmooth
import Langlands.Representation.Archimedean.CoverSchwartzPreimagesLeviQuotient
import Langlands.Representation.RealReductive.AdjointTorusCentralizerProof
import Langlands.Representation.RealReductive.Bridge.ZeroLeviInnerType
import Langlands.Representation.RealReductive.LeviInnerType

/-!
# Frobenius quotients and holomorphic Schwartz preimages

For a full pair, covariance determines a section by its value at the identity.
The Frobenius image therefore fills the full section space in the finite-dimensional case.
Transporting the compact Jacquet inducing data along the refinement inclusion lets the
smooth Frobenius quotient serve as the input to the Levi quotient theorem.
-/

noncomputable section

open Function MeasureTheory MeasureTheory.Measure TopologicalSpace Langlands.Archimedean
open scoped _root_.Topology

namespace Langlands.RealReductive

namespace RealReductiveGroup.CoverJacquetEigenquotient

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {p : E →* G} {hp : IsFiniteCentralCover p}
  {π : IrreducibleUnitaryHilbertRepresentation E (R.coverMaximalCompact p)}
  {P : ParabolicPair R} (d : CoverJacquetEigenquotient R p hp π P)
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  (ν : Measure (R.coverMaximalCompact p)) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
  (μ : Measure E) [μ.IsHaarMeasure] (hP : IsMinimalParabolicPair P) (hR : R.IsInnerType)

/-- In a finite-dimensional Hilbert representation the smooth Frobenius lift onto
sections for a full pair is surjective. -/
theorem surjective_frobeniusSmoothLift_of_finiteDimensional [FiniteDimensional ℂ π.Space]
    {D : ParabolicPair R} (hD : D.splitPart = ⊥) (hM : D.coverM p = ⊤) :
    Surjective (d.frobeniusSmoothLift ν μ hP hR hD) := by
  let j := R.coverCompactFiniteInclusion p hp π
  have hj : Surjective j := by
    have hc : IsClosed (Set.range j) := Submodule.closed_of_finiteDimensional j.range
    intro v
    change v ∈ Set.range j
    rw [← hc.closure_eq]
    exact R.denseRange_coverCompactFiniteInclusion p hp π ν μ v
  intro J
  obtain ⟨v, hv⟩ := hj (J.val 1)
  obtain ⟨F, hF⟩ := d.exists_frobeniusSectionEvaluation_eq_compactFinite ν μ hP hR v
  refine ⟨F, Subtype.ext (funext fun g => ?_)⟩
  let m : D.coverM p := ⟨g, hM ▸ Subgroup.mem_top g⟩
  have hJ := J.property.2 1 m 0 1
  simp only [one_mul, D.coverA_zero p hp, mul_one, map_zero, Complex.ofReal_zero,
    add_zero, neg_zero, Complex.exp_zero, one_smul, Subgroup.coe_one] at hJ
  change J.val g = π.action g⁻¹ (J.val 1) at hJ
  rw [d.frobeniusSmoothLift_apply ν μ hP hR hD, hF, hv, hJ]

end RealReductiveGroup.CoverJacquetEigenquotient

namespace ParabolicPair

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P S : ParabolicPair R}
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (p : E →* G) (h : P.IsMinimalRefinement S)

local notation "M" => P.coverM p
local notation "q" => subgroupCover p P.zeroLeviSubgroup
local notation "T" => zeroLeviRefinement h
local notation "Full" => P.zeroLeviFullParabolic
local notation "K" => P.zeroLevi.coverMaximalCompact q

omit [TopologicalSpace E] [IsTopologicalGroup E] in
/-- The two compact inducing groups in a minimal refinement identify by inclusion. -/
def coverMRefinementEquiv : (T).coverM q ≃* S.coverM p :=
  MulEquiv.ofBijective (coverMRefinementInclusion p h) <| by
    constructor
    · intro a b hab
      exact Subtype.ext (Subtype.ext (congrArg (fun m : S.coverM p => (m : E)) hab))
    · intro b
      have hb : (b : E) ∈ ((T).coverM q).map (P.coverM p).subtype :=
        (P.map_zeroLeviRefinement_coverM p h).symm ▸ b.property
      obtain ⟨m, hm, hmb⟩ := hb
      exact ⟨⟨m, hm⟩, Subtype.ext hmb⟩

section Frobenius

variable (hp : IsFiniteCentralCover p)
  (π : IrreducibleUnitaryHilbertRepresentation (P.coverM p)
    (P.zeroLevi.coverMaximalCompact (subgroupCover p P.zeroLeviSubgroup)))
  [MeasurableSpace ↥(P.zeroLeviSubgroup.comap p)] [BorelSpace ↥(P.zeroLeviSubgroup.comap p)]
  [SecondCountableTopology ↥(P.zeroLeviSubgroup.comap p)]
  (ν : Measure (P.zeroLevi.coverMaximalCompact (subgroupCover p P.zeroLeviSubgroup)))
  [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
  (μ : Measure ↥(P.zeroLeviSubgroup.comap p)) [μ.IsHaarMeasure]
  (hT : IsMinimalParabolicPair (zeroLeviRefinement h)) (hR : P.zeroLevi.IsInnerType)
  (d : P.zeroLevi.CoverJacquetEigenquotient (subgroupCover p P.zeroLeviSubgroup)
    (hp.subgroupCover P.zeroLeviSubgroup) π (zeroLeviRefinement h))

local notation "σD" => P.zeroLeviFullParabolicRep p π.action
local notation "η" => ParabolicPair.hermitianDualExponent d.normalizedExponent

set_option maxHeartbeats 1500000 in
/-- Smooth surjectivity of the Frobenius map on the covering Levi gives holomorphic
Schwartz preimages for the ambient parabolic pair. -/
theorem hasHolomorphicSchwartzPreimages_of_frobeniusSurjection
    (hAsurj : Surjective (d.frobeniusSmoothLift ν μ hT hR
      (D := Full) (show (Full).splitPart = ⊥ from rfl))) :
    HasHolomorphicSchwartzPreimages p P π.action := by
  let e := coverMRefinementEquiv p h
  let τ := d.inducing.action.comp e.symm.toMonoidHom
  let τT := τ.comp (coverMRefinementInclusion p h)
  have hcoe (b : S.coverM p) : ((e.symm b).val : E) = (b : E) :=
    congrArg Subtype.val (e.apply_symm_apply b)
  have he : Continuous e.symm := by
    apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
    apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
    exact continuous_subtype_val.congr fun b => (hcoe b).symm
  have hτ : IsAdmissibleUnitaryInducingData p S τ := by
    let : FiniteDimensional ℂ d.inducing.Space := d.inducing_finiteDimensional
    refine ⟨d.inducing.continuous_action.comp (he.prodMap continuous_id), ?_, ?_, ?_⟩
    · obtain ⟨hne, hirr⟩ := d.inducing_irreducible
      refine ⟨hne, fun W hc hi => hirr W hc fun m w hw => ?_⟩
      simpa only [τ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e.symm_apply_apply]
        using hi (e m) w hw
    · intro n ξ _
      infer_instance
    · intro m v
      change ‖d.inducing.action (e.symm m) v‖ = ‖v‖
      rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), d.inducing_unitary,
        ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]
  have hunit (m : M) (v : π.Space) : ‖π.action m v‖ = ‖v‖ := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), π.unitary, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]
  have hτT : τT = d.inducing.action := by
    ext m v
    change d.inducing.action (e.symm (e m)) v = d.inducing.action m v
    rw [e.symm_apply_apply]
  suffices hquot : ∃ A : (T).inducedSmooth q τT η →ₗ[ℂ] (Full).inducedSmooth q σD 0,
      Continuous[coverInducedSectionTopology q T τT η, coverInducedSectionTopology q Full σD 0] A ∧
      (∀ (l : M) F, A ((T).inducedSectionLeftTranslate q τT η l F) =
        (Full).inducedSectionLeftTranslate q σD 0 l (A F)) ∧ Surjective A by
    obtain ⟨A, hA, hAg, hsurj⟩ := hquot
    exact P.hasHolomorphicSchwartzPreimages_of_leviSurjection p h π.action τ hp hτ hunit
      A hA hAg hsurj
  rw [hτT]
  let hD : (Full).splitPart = ⊥ := rfl
  exact ⟨d.frobeniusSmoothLift ν μ hT hR hD, d.continuous_frobeniusSmoothLift ν μ hT hR hD,
    fun l F => d.frobeniusSmoothLift_translate ν μ hT hR hD F l, hAsurj⟩

end Frobenius

set_option maxHeartbeats 1500000 in
/-- The holomorphic Schwartz preimage conclusion holds for finite-dimensional
admissible unitary inducing data on any parabolic pair. -/
theorem hasHolomorphicSchwartzPreimages_of_finiteDimensional
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [FiniteDimensional ℂ V] (σ : P.coverM p →* (V →L[ℂ] V))
    (hInner : R.IsInnerType) (hp : IsFiniteCentralCover p)
    (hσ : IsAdmissibleUnitaryInducingData p P σ) :
    HasHolomorphicSchwartzPreimages p P σ := by
  obtain ⟨S, h⟩ := exists_minimal_refinement P
  let hq := hp.subgroupCover P.zeroLeviSubgroup
  let T₀ := zeroLeviRefinement h
  let : T2Space ↥P.zeroLeviSubgroup := P.zeroLevi.t2Space
  let : LocallyCompactSpace ↥P.zeroLeviSubgroup := P.zeroLevi.locallyCompactSpace
  let : SecondCountableTopology ↥P.zeroLeviSubgroup := P.zeroLevi.secondCountableTopology
  let : T2Space ↥(P.zeroLeviSubgroup.comap p) := hq.t2Space
  let : LocallyCompactSpace ↥(P.zeroLeviSubgroup.comap p) := hq.locallyCompactSpace
  let : SecondCountableTopology ↥(P.zeroLeviSubgroup.comap p) := hq.secondCountableTopology
  let : MeasurableSpace ↥(P.zeroLeviSubgroup.comap p) := borel _
  let : BorelSpace ↥(P.zeroLeviSubgroup.comap p) := ⟨rfl⟩
  let : CompactSpace ↥K :=
    isCompact_iff_compactSpace.mp (P.zeroLevi.isCompact_coverMaximalCompact q hq)
  let ν : Measure ↥K := haarMeasure (⊤ : PositiveCompacts ↥K)
  let : ν.IsHaarMeasure := isHaarMeasure_haarMeasure _
  let : IsProbabilityMeasure ν :=
    Langlands.HarmonicAnalysis.Distribution.RenardHecke.isProbabilityMeasure_haarMeasure_top
  let μ : Measure ↥(P.zeroLeviSubgroup.comap p) := Measure.haar
  let : μ.IsHaarMeasure := inferInstanceAs (IsHaarMeasure Measure.haar)
  have hK : K = inducingCompact p P := by
    ext m
    change q m ∈ P.zeroLevi.maximalCompact ↔ (m : E) ∈ R.coverMaximalCompact p
    rw [P.zeroLevi_maximalCompact]
    rfl
  let π : IrreducibleUnitaryHilbertRepresentation M K :=
    { Space := V
      action := σ
      continuous_action := hσ.1
      unitary := fun g x y =>
        (⟨(σ g).toLinearMap, hσ.2.2.2 g⟩ : V →ₗᵢ[ℂ] V).inner_map_map x y
      irreducible := hσ.2.1
      admissible := hK.symm ▸ hσ.2.2.1 }
  let : FiniteDimensional ℂ π.Space := inferInstanceAs (FiniteDimensional ℂ V)
  have hInnerM : P.zeroLevi.IsInnerType :=
    P.zeroLevi_isInnerType (P.leviGroup_isInnerType adjointTorusCentralizerStatement hInner)
  have hmin : T₀.IsMinimal := isMinimal_zeroLeviRefinement h
  have hT : IsMinimalParabolicPair T₀ := (isMinimal_iff_isMinimalParabolicPair T₀).mp hmin
  obtain ⟨d⟩ := RealReductiveGroup.nonempty_coverJacquetEigenquotient.{_, _, _, _, 0}
    P.zeroLevi q hq π T₀ ν μ hInnerM hmin
  exact hasHolomorphicSchwartzPreimages_of_frobeniusSurjection p h hp π ν μ hT hInnerM d
    (d.surjective_frobeniusSmoothLift_of_finiteDimensional ν μ hT hInnerM
      (D := Full) rfl (P.zeroLeviFullParabolic_coverM p))

end ParabolicPair

end Langlands.RealReductive
