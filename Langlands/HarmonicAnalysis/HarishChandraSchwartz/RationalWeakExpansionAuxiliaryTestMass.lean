import Langlands.Representation.Plancherel.CompactTestSupportMass
import Langlands.Representation.Plancherel.CompactPictureTestPairing
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceCompactCellPairing
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionAuxiliaryOuterCell
import Langlands.Representation.Plancherel.DynamicCommonLeviComposition

/-! # The mass of the test support for the auxiliary parabolics -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure Topology
open scoped CategoryTheory.MonObj ENNReal Pointwise
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Aubert.General.IsSemidirectDecomposition

/-- **Levi points of `P Q`.** Let `P_b = M_b ⋉ U_b` be a semidirect decomposition, `P` a
subgroup with `U_b ≤ P ≤ P_b`, and `Q` a subgroup whose points in `P_b` have their
`M_b`-components in `Q`. A point `m ∈ M_b` lies in `P Q` exactly when it lies in
`(P ∩ M_b)(Q ∩ M_b)`. -/
theorem levi_mem_mul_iff {G : Type*} [Group G] {P Pb Mb Ub Q : Subgroup G}
    (hb : IsSemidirectDecomposition Pb Mb Ub) (hPPb : P ≤ Pb) (hUbP : Ub ≤ P)
    (hQM : ∀ k : Pb, (k : G) ∈ Q → ((hb.projection k : Mb) : G) ∈ Q)
    {m : G} (hm : m ∈ Mb) :
    (∃ p ∈ P, ∃ k ∈ Q, m = p * k) ↔ ∃ p ∈ P, p ∈ Mb ∧ ∃ k ∈ Q, k ∈ Mb ∧ m = p * k := by
  constructor
  · rintro ⟨p, hp, k, hk, hpk⟩
    have hpP : p ∈ Pb := hPPb hp
    have hkP : k ∈ Pb := by
      have := Pb.mul_mem (Pb.inv_mem hpP) (hb.levi_le hm)
      rwa [hpk, inv_mul_cancel_left] at this
    have hproj : (⟨m, hb.levi_le hm⟩ : Pb) = ⟨p, hpP⟩ * ⟨k, hkP⟩ := Subtype.ext hpk
    have hpm := congrArg (fun y : Pb => ((hb.projection y : Mb) : G)) hproj
    simp only [map_mul, Subgroup.coe_mul] at hpm
    rw [hb.projection_levi ⟨m, hm⟩] at hpm
    refine ⟨((hb.projection ⟨p, hpP⟩ : Mb) : G), ?_, (hb.projection _).2,
      ((hb.projection ⟨k, hkP⟩ : Mb) : G), hQM ⟨k, hkP⟩ hk, (hb.projection _).2, hpm⟩
    have hu := hb.projection_inv_mul_mem ⟨p, hpP⟩
    have : ((hb.projection ⟨p, hpP⟩ : Mb) : G) =
        p * (((hb.projection ⟨p, hpP⟩ : Mb) : G)⁻¹ * p)⁻¹ := by group
    rw [this]
    exact P.mul_mem hp (P.inv_mem (hUbP hu))
  · rintro ⟨p, hp, -, k, hk, -, hpk⟩
    exact ⟨p, hp, k, hk, hpk⟩

end Langlands.Aubert.General.IsSemidirectDecomposition

namespace Langlands.Plancherel

section CellSet

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- For open subgroups `Q ≤ K` and any subgroup `P`, the subset `(P ∩ K) Q` of `K`
(`compactTestSupport`), viewed in the ambient group, is `compactCellSet K P Q = K ∩ P Q`. -/
theorem image_compactTestSupport (P : Subgroup G) (K Q : OpenSubgroup G) (hQK : Q ≤ K) :
    Subtype.val '' compactTestSupport P K (Q.toSubgroup.subgroupOf K.toSubgroup) =
      compactCellSet K.toSubgroup P Q.toSubgroup := by
  ext x
  constructor
  · rintro ⟨k, ⟨p, hp, q, hq, rfl⟩, rfl⟩
    exact ⟨(p * q).2, p, hp, q, hq, rfl⟩
  · rintro ⟨hxK, p, hp, q, hq, rfl⟩
    have hqK : q ∈ K := hQK hq
    have hpK : p ∈ K := by
      have := K.mul_mem hxK (K.inv_mem hqK)
      rwa [mul_inv_cancel_right] at this
    exact ⟨⟨p * q, hxK⟩, ⟨⟨p, hpK⟩, hp, ⟨q, hqK⟩, hq, rfl⟩, rfl⟩

/-- `compactCellSet K P Q = K ∩ P Q` is open for open subgroups `K` and `Q`. -/
theorem isOpen_compactCellSet [IsTopologicalGroup G] (P : Subgroup G) (K Q : OpenSubgroup G) :
    IsOpen (compactCellSet K.toSubgroup P Q.toSubgroup) := by
  have he : compactCellSet K.toSubgroup P Q.toSubgroup =
      (K : Set G) ∩ ((P : Set G) * (Q : Set G)) := by
    ext x
    constructor
    · rintro ⟨hx, p, hp, q, hq, rfl⟩
      exact ⟨hx, Set.mem_mul.mpr ⟨p, hp, q, hq, rfl⟩⟩
    · rintro ⟨hx, hm⟩
      obtain ⟨p, hp, q, hq, rfl⟩ := Set.mem_mul.mp hm
      exact ⟨hx, p, hp, q, hq, rfl⟩
  rw [he]
  exact K.isOpen.inter Q.isOpen.mul_left

/-- For a compact open subgroup `K` and an open subgroup `Q ≤ K`, the Haar probability
`CompactInduction.measure K` of `K` gives the subset `(P ∩ K) Q` of `K` the mass of
`K ∩ P Q` for the Haar measure of the ambient group normalized by `μ(K) = 1`. -/
theorem measure_compactTestSupport [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (P : Subgroup G) (K Q : OpenSubgroup G) (hK : IsCompact (K : Set G)) (hQK : Q ≤ K) :
    CompactInduction.measure K hK
        (compactTestSupport P K (Q.toSubgroup.subgroupOf K.toSubgroup)) =
      RankinSelberg.normalizedCompactOpenHaar K hK
        (compactCellSet K.toSubgroup P Q.toSubgroup) := by
  rw [← image_compactTestSupport P K Q hQK]
  exact comap_subtype_coe_apply K.isOpen.measurableSet _ _

end CellSet

end Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.WeakExpansion

open Langlands.Plancherel Langlands.Plancherel.StandardIntertwining
open Langlands.Plancherel.DynamicOppositeStandardIntertwining
open Langlands.Plancherel.DynamicCommonLeviComposition
open Langlands.BruhatTits.DynamicUnipotentContainment

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {i : T.toGrp ⟶ G} {α β : cocharacterLattice T}

local instance auxiliaryTestMassIsAffine : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
local instance auxiliaryTestMassTopology : TopologicalSpace (RationalPoint F G.X) :=
  rationalPointTopology F G.X
local instance auxiliaryTestMassMeasurable : MeasurableSpace (RationalPoint F G.X) := borel _
local instance auxiliaryTestMassBorel : BorelSpace (RationalPoint F G.X) := ⟨rfl⟩
local instance auxiliaryTestMassT2F : T2Space F := BruhatTits.localField_t2Space F
local instance auxiliaryTestMassTopologicalGroup : IsTopologicalGroup (RationalPoint F G.X) :=
  rationalPoint_isTopologicalGroup F G
local instance auxiliaryTestMassT2 : T2Space (RationalPoint F G.X) := rationalPoint_t2Space F G
local instance auxiliaryTestMassLocallyCompact : LocallyCompactSpace (RationalPoint F G.X) :=
  rationalPoint_locallyCompactSpace F G
local instance auxiliaryTestMassNonarchimedean : NonarchimedeanGroup (RationalPoint F G.X) :=
  Aubert.General.RationalPointFamily.affineRationalPoint_nonarchimedeanGroup G
local instance auxiliaryTestMassSecondCountableF : SecondCountableTopology F :=
  Aubert.General.localField_secondCountableTopology F
local instance auxiliaryTestMassSecondCountable : SecondCountableTopology (RationalPoint F G.X) :=
  Aubert.General.rationalPoint_secondCountableTopology F G

set_option maxHeartbeats 1600000 in
/-- **The mass of the test support.** Let `G` be connected reductive, `i` a maximal split
torus, `ψ₊ = aux(α, β)` and `ψ₋ = aux(-α, β)`. Let `K` be a compact open subgroup such that
`K ∩ U(ψ₋)` splits along `ψ₊`, and `Q ≤ K` an outer test subgroup. Let `e : H → G(F)` be a
measurable homomorphism into `K ∩ P(α)` with a right invariant probability measure `μ'` on `H`,
such that `K ∩ P(α) = e(H) (K ∩ U(α))`. Then the Haar probability of the subset
`(P(ψ₊) ∩ K) Q` of `K` is `γ⁻¹ · q · μ'(e⁻¹(K ∩ P(ψ₊) Q))`, where `γ = gammaReal` of `α` at
`K` and `q` is the mass of the image of `Q ∩ U(ψ₋)` in `(U(ψ₊) ∩ U(ψ₋)) \ U(ψ₋)` for the
quotient measure `pairQuotientMeasure K hK ψ₊ ψ₋`. -/
theorem compactTestSupport_measure_eq (hG : IsConnectedReductive G)
    (hi : IsMaximalSplitTorus i)
    (K : OpenSubgroup (RationalPoint F G.X)) (hK : IsCompact (K : Set (RationalPoint F G.X)))
    (hKs : CommonLeviSplitting.SplitsAlong K
      (CommGroupScheme.groupHom (auxiliaryCocharacter i α β) ≫ i)
      (CommGroupScheme.groupHom (auxiliaryCocharacter i (-α) β) ≫ i))
    (Q : OpenSubgroup (RationalPoint F G.X)) (hQK : Q ≤ K) (hQ : IsOuterTestSubgroup i α β Q)
    {H : Type*} [Group H] [MeasurableSpace H] [MeasurableMul H]
    (e : H →* RationalPoint F G.X) (he : Measurable e) (μ' : Measure H)
    [IsProbabilityMeasure μ'] [IsMulRightInvariant μ']
    (heK : ∀ h, e h ∈ K) (heP : ∀ h, e h ∈ parabolic (CommGroupScheme.groupHom α ≫ i))
    (hPK : ∀ p ∈ parabolic (CommGroupScheme.groupHom α ≫ i), p ∈ K →
      ∃ h, (e h)⁻¹ * p ∈ radical (CommGroupScheme.groupHom α ≫ i)) :
    ((CompactInduction.measure K hK (compactTestSupport
        (parabolic (CommGroupScheme.groupHom (auxiliaryCocharacter i α β) ≫ i)) K
        (Q.toSubgroup.subgroupOf K.toSubgroup))).toReal : ℂ) =
      ((RationalDynamicSource.gammaReal (CommGroupScheme.groupHom α ≫ i) K hK : ℝ) : ℂ)⁻¹ *
        (((pairQuotientMeasure K hK (CommGroupScheme.groupHom (auxiliaryCocharacter i α β) ≫ i)
            (CommGroupScheme.groupHom (auxiliaryCocharacter i (-α) β) ≫ i)
            (sourceTestOrbit
              (radical (CommGroupScheme.groupHom (auxiliaryCocharacter i α β) ≫ i))
              (radical (CommGroupScheme.groupHom (auxiliaryCocharacter i (-α) β) ≫ i)) Q)).toReal :
            ℂ) *
          (μ'.real (e ⁻¹' compactCellSet K.toSubgroup
            (parabolic (CommGroupScheme.groupHom (auxiliaryCocharacter i α β) ≫ i))
            Q.toSubgroup) : ℂ)) := by
  have hopp : CommGroupScheme.groupHom (-α) ≫ i =
      RationalDynamicSource.oppositeCocharacter (CommGroupScheme.groupHom α ≫ i) :=
    groupHom_neg_comp_eq_oppositeCocharacter i α
  have hN : ∀ x : RationalPoint F G.X, x ∈ radical (CommGroupScheme.groupHom (-α) ≫ i) ↔
      x ∈ unipotentPoints
        (RationalDynamicSource.oppositeCocharacter (CommGroupScheme.groupHom α ≫ i)) := by
    intro x
    rw [hopp]
  have hQc : IsCompact (Q : Set (RationalPoint F G.X)) :=
    hK.of_isClosed_subset Q.isClosed hQK
  -- the cell mass
  have h1 := measureReal_compactCellSet_eq (RationalDynamicSource.ambientHaar K hK)
    (K := K.toSubgroup) (P := parabolic (CommGroupScheme.groupHom α ≫ i))
    (O := unipotentPoints
      (RationalDynamicSource.oppositeCocharacter (CommGroupScheme.groupHom α ≫ i)))
    (Pp := parabolic (CommGroupScheme.groupHom (auxiliaryCocharacter i α β) ≫ i))
    (U := radical (CommGroupScheme.groupHom α ≫ i)) (Q := Q.toSubgroup)
    ((RationalDynamicSource.ambientHaar_self K hK).trans_ne ENNReal.one_ne_top)
    K.isOpen.measurableSet
    (RationalDynamicSource.radicalHaar
      (RationalDynamicSource.oppositeCocharacter (CommGroupScheme.groupHom α ≫ i)) K hK)
    (((RationalDynamicSource.gammaReal (CommGroupScheme.groupHom α ≫ i) K hK : ℝ) : ℂ)⁻¹)
    (RationalDynamicSource.compactOppositeCellIntegral (CommGroupScheme.groupHom α ≫ i) K hK hG)
    e he μ' heK heP (auxiliaryParabolic_le_outer i α β) hQK
    (fun x hx hu => eq_one_of_mem_outerParabolic_of_mem_negRadical i α hx ((hN x).2 hu))
    (fun q hq => by
      obtain ⟨k₁, hk₁Q, hk₁P, k₂, hk₂Q, hk₂N, hk⟩ := hQ.exists_mul_negRadical hG hi hq
      exact ⟨k₁, ⟨hk₁P, hk₁Q⟩, k₂, ⟨(hN k₂).1 hk₂N, hk₂Q⟩, hk⟩)
    (outerRadical_le_auxiliaryParabolic i α β)
    (fun h u hu => (Subgroup.mem_normalizer_iff.mp
      ((decomposition (CommGroupScheme.groupHom α ≫ i)).le_normalizer (heP h)) u).mp hu)
    hPK ((isOpen_compactCellSet _ K Q).measurableSet) Q.isOpen.measurableSet
  -- the quotient mass of the test orbit
  let _ms1 : MeasurableSpace
      (radical (CommGroupScheme.groupHom (auxiliaryCocharacter i (-α) β) ≫ i)) := borel _
  have : BorelSpace
      (radical (CommGroupScheme.groupHom (auxiliaryCocharacter i (-α) β) ≫ i)) := ⟨rfl⟩
  let _ms2 : MeasurableSpace
      ((radical (CommGroupScheme.groupHom (auxiliaryCocharacter i α β) ≫ i)).subgroupOf
        (radical (CommGroupScheme.groupHom (auxiliaryCocharacter i (-α) β) ≫ i))) := borel _
  have : BorelSpace
      ((radical (CommGroupScheme.groupHom (auxiliaryCocharacter i α β) ≫ i)).subgroupOf
        (radical (CommGroupScheme.groupHom (auxiliaryCocharacter i (-α) β) ≫ i))) := ⟨rfl⟩
  let _ms3 : MeasurableSpace (Induction.LeftQuotient
      ((radical (CommGroupScheme.groupHom (auxiliaryCocharacter i α β) ≫ i)).subgroupOf
        (radical (CommGroupScheme.groupHom (auxiliaryCocharacter i (-α) β) ≫ i)))) := borel _
  have : BorelSpace (Induction.LeftQuotient
      ((radical (CommGroupScheme.groupHom (auxiliaryCocharacter i α β) ≫ i)).subgroupOf
        (radical (CommGroupScheme.groupHom (auxiliaryCocharacter i (-α) β) ≫ i)))) := ⟨rfl⟩
  have h2 := measureReal_sourceTestOrbit_eq
    (U := radical (CommGroupScheme.groupHom (auxiliaryCocharacter i α β) ≫ i))
    (U' := radical (CommGroupScheme.groupHom (auxiliaryCocharacter i (-α) β) ≫ i))
    (N := unipotentPoints
      (RationalDynamicSource.oppositeCocharacter (CommGroupScheme.groupHom α ≫ i)))
    (radical_isClosed _) (radical_isClosed _) (isClosed_unipotentPoints _)
    (fun x hx => negRadical_le_auxiliaryRadical i α β ((hN x).2 hx))
    (fun x hx n hn => (hN _).1 (auxiliaryRadical_conj_mem_negRadical i α β hx ((hN n).2 hn)))
    (fun x hx hn => eq_one_of_mem_auxiliaryRadical_of_mem_negRadical i α β hx ((hN x).2 hn))
    K Q hK hQK
    (fun x hx => by
      obtain ⟨b, hb, n, hn, hx'⟩ := auxiliary_targetRadical_decomposition hG hi hKs x hx
      exact ⟨b, hb, n, ⟨hn.1, (hN n).1 hn.2⟩, hx'⟩)
    (fun x hx => by
      obtain ⟨b, hb, n, hn, hx'⟩ := auxiliary_targetRadical_decomposition hG hi hQ.2.left x hx
      exact ⟨b, hb, n, ⟨hn.1, (hN n).1 hn.2⟩, hx'⟩)
    (radicalHaar (CommGroupScheme.groupHom (auxiliaryCocharacter i (-α) β) ≫ i) K hK)
    (pairIntersectionHaar K hK (CommGroupScheme.groupHom (auxiliaryCocharacter i α β) ≫ i)
      (CommGroupScheme.groupHom (auxiliaryCocharacter i (-α) β) ≫ i))
    (RationalDynamicSource.radicalHaar
      (RationalDynamicSource.oppositeCocharacter (CommGroupScheme.groupHom α ≫ i)) K hK)
    (Haar.subgroupCompactOpenHaar_mass _ _ _ _)
    (OrderedSubgroupFactorization.sourceIntersectionHaar_mass _ _ _ _ _ _)
    (Haar.subgroupCompactOpenHaar_mass _ _ _ _)
    (pairQuotientMeasure K hK (CommGroupScheme.groupHom (auxiliaryCocharacter i α β) ≫ i)
      (CommGroupScheme.groupHom (auxiliaryCocharacter i (-α) β) ≫ i))
    (pairQuotientMeasure_isCompatible K hK _ _)
  rw [measure_compactTestSupport _ K Q hK hQK, h2]
  exact h1

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
/-- **Levi points of the test support.** For an outer test subgroup `Q`, a point `m` of the
Levi subgroup `M(α)` lies in `P(aux(α, β)) Q` exactly when it lies in
`(P(aux(α, β)) ∩ M(α))(Q ∩ M(α))`. -/
theorem IsOuterTestSubgroup.levi_mem_mul_iff (hG : IsConnectedReductive G)
    (hi : IsMaximalSplitTorus i) {Q : OpenSubgroup (RationalPoint F G.X)}
    (hQ : IsOuterTestSubgroup i α β Q) {m : RationalPoint F G.X}
    (hm : m ∈ levi (CommGroupScheme.groupHom α ≫ i)) :
    (∃ p ∈ parabolic (CommGroupScheme.groupHom (auxiliaryCocharacter i α β) ≫ i),
        ∃ k ∈ Q, m = p * k) ↔
      ∃ p ∈ parabolic (CommGroupScheme.groupHom (auxiliaryCocharacter i α β) ≫ i),
        p ∈ levi (CommGroupScheme.groupHom α ≫ i) ∧
        ∃ k ∈ Q, k ∈ levi (CommGroupScheme.groupHom α ≫ i) ∧ m = p * k :=
  (decomposition (CommGroupScheme.groupHom α ≫ i)).levi_mem_mul_iff
    (auxiliaryParabolic_le_outer i α β) (outerRadical_le_auxiliaryParabolic i α β)
    (fun k hk => hQ.projection_mem hG hi k hk) hm

end Langlands.HarishChandraSchwartz.WeakExpansion
