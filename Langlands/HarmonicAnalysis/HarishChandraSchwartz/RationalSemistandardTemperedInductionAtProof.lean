import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardTemperedInductionAt
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalCompactHeightAdaptationProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardConstantTermEstimate
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSpecialPacketCompact
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionSpecialCompact
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.StandardLeviCentralSubgroupCoefficientBound
import Langlands.BruhatTits.SpecialCompact.StandardLeviBasisInheritance

/-! # Tempered induction at the prescribed semistandard compact -/

noncomputable section

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj NNReal Pointwise
open Langlands.Aubert.General Langlands.BruhatTits.SpecialCompact
open Langlands.GroupScheme Langlands.Haar Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.RationalSemistandard

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} {i : S.toGrp ⟶ G}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [LocallyOfFiniteType G.X.hom] in
private theorem hasParabolicFactorization_changeChamber
    (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    {ν ξ : cocharacterLattice S} (hν : IsGenericCocharacter i ν) (hξ : IsGenericCocharacter i ξ)
    {K : Subgroup (rationalPoints G)} (hW : HasWeylRepresentatives i K)
    (hfac : HasParabolicFactorization i ν K) : HasParabolicFactorization i ξ K := by
  intro J hJ
  obtain ⟨⟨ζ, hζ⟩, hcompare⟩ := standardCocharacter F G hG S i hi ξ hξ J hJ
  obtain ⟨_, hL, hU⟩ := hcompare ζ hζ
  let dec := isSemidirectDecomposition_standard hG hi hξ hJ
  ext x
  constructor
  · intro hx
    let y : standardParabolicPoints i ξ J := ⟨x, hx.2⟩
    let m := dec.projection y
    let u : standardUnipotentPoints i ξ J := ⟨(m : rationalPoints G)⁻¹ * x,
      dec.projection_inv_mul_mem y⟩
    have hmul : (m : rationalPoints G) * (u : rationalPoints G) = x := mul_inv_cancel_left _ _
    have hm : (m : rationalPoints G) ∈
        (Dynamic.centralizer (CommGroupScheme.groupHom ζ ≫ i)).carrier (Over.mk (𝟙 _)) :=
      hL ▸ m.property
    have hu : (u : rationalPoints G) ∈
        (Dynamic.unipotent (CommGroupScheme.groupHom ζ ≫ i)).carrier (Over.mk (𝟙 _)) :=
      hU ▸ u.property
    have hK := (mul_mem_iff_of_weylRepresentatives hG hi hν hW hfac ζ hm hu).mp
      (hmul ▸ hx.1)
    exact Set.mem_mul.mpr ⟨m, ⟨hK.1, m.property⟩, u, ⟨hK.2, u.property⟩, hmul⟩
  · rintro ⟨m, hm, u, hu, rfl⟩
    exact ⟨K.mul_mem hm.1 hu.1,
      (standardParabolicPoints i ξ J).mul_mem (dec.levi_le hm.2) (dec.unipotent_le hu.2)⟩

variable {ν : cocharacterLattice S} {K : OpenSubgroup (rationalPoints G)}
  (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup)
  {N : ℕ} [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N))
  {p : SemistandardSpectralIndex i}
  (A : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p))
  (C : Subgroup (levi p)) [C.Normal] (hC : C ≤ Subgroup.center (levi p))
  [MeasurableSpace (levi p ⧸ C)] (μC : Measure (levi p ⧸ C)) [μC.IsHaarMeasure]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Use a chamber in which the same parabolic is standard and a
basis in which the same special compact preserves the standard lattice. -/
theorem temperedInductionAt [BorelSpace (levi p ⧸ C)] :
    TemperedInductionAtStatement hK hPK ρ A C hC μC := by
  classical
  intro hG hi hν hspecial hρ hsq
  obtain ⟨ξ, hξ, J, hJ, hp⟩ := exists_standard_presentation hG hi p
  let : Fintype (RationalPointFamily.SimpleRoot i ξ) :=
    (hi.isSplitSubtorus.1.finite_simpleRelativeRoots i ξ).fintype
  let I : Finset (RationalPointFamily.SimpleRoot i ξ) :=
    Finset.univ.filter (fun α => (α : characterLattice S) ∈ J)
  have hI : RationalPointFamily.rootSet i ξ I = J := by
    ext α
    constructor
    · rintro ⟨β, hβ, rfl⟩
      exact (Finset.mem_filter.mp hβ).2
    · intro hα
      exact ⟨⟨α, hJ hα⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα⟩, rfl⟩
  have hJI := RationalPointFamily.rootSet_subset i ξ I
  have hp' : p = SemistandardSpectralIndex.ofStandard hG hi ξ hξ _ hJI :=
    hp.trans (SemistandardSpectralIndex.ext
      (congrArg (standardParabolic i ξ) hI.symm)
      (congrArg (standardLevi i ξ) hI.symm)
      (congrArg (standardUnipotent i ξ) hI.symm))
  clear hp
  subst p
  let JI := RationalPointFamily.rootSet i ξ I
  change Subgroup (standardLeviPoints i ξ JI) at C
  have hKξ := IsIwasawaPair.rationalChangeMinimal hG hi hν hξ hPK
  have hfac := hasParabolicFactorization_changeChamber hG hi hν hξ hspecial.2.2.1 hspecial.2.2.2
  let hMK := standardLeviIwasawaFactorsAt_of_factorization hG hi hξ K.toSubgroup hKξ hfac JI hJI
  obtain ⟨K0, hK0, _, _, hbasis, _, hLeviCover⟩ := hasSpecialPacketCompact hi ξ hG hξ
  have hLbasis := SimultaneousStandardBasisAt.leviScheme i ξ JI hG hi hξ hJI hbasis
  have hLcover := finiteCartanCovering_leviScheme i ξ JI hG hi hξ hJI (hLeviCover JI hJI)
  have hbound := hasXiBoundedCoefficients_standardLeviCentralSubgroupSquareIntegrable
    hG hi hξ I A C hC μC hsq hK hMK (isCompact_leviSchemeCompact hK0) hLbasis hLcover
  obtain ⟨g, hg, hKg⟩ := rationalCompactHeightAdaptation F G N ρ hρ K.toSubgroup hK
  let ρK := ρ.conjugate g
  have htempered : HasTemperedCoefficients (rationalLeviXi hK hMK)
      (fun x => rationalHeight (F := F) ρK (x : rationalPoints G)) A.obj.representation := by
    intro v ell
    obtain ⟨c, _, hc⟩ := hbound v ell
    exact ⟨c, 0, fun x => by simpa only [Real.rpow_zero, mul_one] using hc x⟩
  have hind := rationalHasTemperedCoefficients_normalizedInduction ρK hG hi hξ hJI I rfl
    K hK hKξ hMK hg hKg A.obj A.property.2 htempered
  rw [funext (rationalXi_changeMinimal hG hi hν hξ K.isOpen hK hPK hKξ)] at hind
  exact (isRationalTempered_iff hK ρK hPK ρ hg hρ _).mp hind

end Langlands.HarishChandraSchwartz.RationalSemistandard
