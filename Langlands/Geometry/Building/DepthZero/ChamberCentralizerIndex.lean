import Langlands.Geometry.Building.DepthZero.RankOneVertexQuotientOrder
import Langlands.BruhatTits.MaximalProP.AvailableNormalizerQuotient
import Langlands.BruhatTits.MaximalProP.AvailableClassification
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-! # The finite reductive quotient at a chamber as an index in `Z(F)^0`

For KP building data `D` satisfying the group axioms and a chamber `C`, the order of the finite
reductive quotient `Ḡ_C(𝓀)` is the index in `Z(F)^0` of the preimage of the positive subgroup of
an apartment chamber conjugate to `C`; this index is prime to the residue characteristic, and the
preimage has no nontrivial element of order prime to the residue characteristic.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel Pointwise
open Langlands.GroupScheme Langlands.BruhatTits.IntegralModels Langlands.BruhatTits.MaximalProP
  Langlands.AlgebraicGeometry.PointTopology Langlands.Cohomology

namespace Langlands.Cohomology

/-- **Pro-`p` subgroups have no torsion prime to `p`.** In a Hausdorff topological group, an
element of a pro-`p` subgroup whose `m`-th power is trivial, for `m` prime to `p`, is trivial. -/
theorem IsProPSubgroup.eq_one_of_pow_eq_one {X : Type*} [Group X] [TopologicalSpace X]
    [IsTopologicalGroup X] [T2Space X] {p : ℕ} {H : Subgroup X}
    (hH : IsProPSubgroup p H) {x : X} (hx : x ∈ H) {m : ℕ} (hm : m.Coprime p)
    (hxm : x ^ m = 1) : x = 1 := by
  have : CompactSpace H := hH.compactSpace
  have : TotallyDisconnectedSpace H := hH.totallyDisconnectedSpace
  by_contra hne
  set y : H := ⟨x, hx⟩ with hy_def
  have hy : y ≠ 1 := fun h => hne (congrArg Subtype.val h)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (G := H) (isOpen_compl_singleton (x := y)) (Ne.symm hy)
  have hp := hH.isPGroup N
  have hym : (QuotientGroup.mk y : H ⧸ N.toSubgroup) ^ m = 1 := by
    rw [← QuotientGroup.mk_pow]
    have : y ^ m = 1 := Subtype.ext (by simpa using hxm)
    rw [this, QuotientGroup.mk_one]
  have h1 : orderOf (QuotientGroup.mk y : H ⧸ N.toSubgroup) = 1 :=
    Nat.Coprime.eq_one_of_dvd (hp.orderOf_coprime hm.symm _) (orderOf_dvd_of_pow_eq_one hym)
  rw [orderOf_eq_one_iff, QuotientGroup.eq_one_iff] at h1
  exact hN h1 rfl

end Langlands.Cohomology

namespace Langlands.Geometry.Building.KPBuildingDatum

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {D : KPBuildingDatum G}

local instance chamberIndexAffine : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
local instance chamberIndexPointTopology : TopologicalSpace (rationalPoints G) :=
  rationalPointTopology F G.X
local instance chamberIndexT2 : T2Space (rationalPoints G) := rationalPoint_t2Space F G

/-- **The order at a chamber is prime to `p`.** Under the group axioms, the residue
characteristic does not divide `#Ḡ_C(𝓀)` for a chamber `C`: the positive subgroup of `C` is
maximal open pro-`p` in `G(F)^0` and lies in the kernel of the reduction, so the trivial subgroup
is a Sylow `p`-subgroup of `Ḡ_C(𝓀)`. -/
theorem not_dvd_card_reductiveQuotientPoints_chamber (hD : D.SatisfiesGroupAxioms)
    (C : BuildingFacet D.base.toValuationBuildingData) (hC : D.base.IsChamber C.val) :
    ¬ ringChar 𝓀[F] ∣ Nat.card (D.reductiveQuotientPoints C) := by
  let : HenselianLocalRing 𝒪[F] := henselianLocalRing_integer
  have hpos := isProP_facetPositiveSubgroup hD localFieldPositiveProP C
  have hmax := (facetPositive_maximal_iff_isChamber hD C).2 hC
  let P := facetReductionSylow hD C (facetPositiveSubgroup D C) hmax
    (facetPositiveSubgroup_le_facetZeroFixer D C hD) hpos
  have : Fact (ringChar 𝓀[F]).Prime := ⟨hpos.prime⟩
  have : Finite (D.reductiveQuotientPoints C) := finite_reductiveQuotientPoints hD C
  have hbot : (P : Subgroup (D.reductiveQuotientPoints C)) = ⊥ := by
    rw [facetReductionSylow_toSubgroup]
    obtain ⟨-, hquot, -⟩ := hD.reductiveQuotients.facets.reductive_quotients C
    have hker : (D.parahoricReduction C).ker = D.parahoricRadical C :=
      (D.quotients.quotient C).ker_parahoricReduction hquot
    rw [Subgroup.map_eq_bot_iff]
    exact hker.ge
  have h := P.not_dvd_index
  rwa [hbot, Subgroup.index_bot] at h

/-- **Index at an apartment chamber.** For an apartment chamber `C₀` with fixer `P_{C₀}` and
positive subgroup `P⁺`, `[P_{C₀} : P⁺] = [Z(F)^0 : Z(F)^0 ∩ j⁻¹(P⁺)]`: every element of `P_{C₀}`
is `u · j(z)` with `u ∈ P⁺` and `z ∈ Z(F)^0` (KP Axiom 4.1.16), and `j(Z(F)^0) ⊆ P_{C₀}`. -/
theorem relIndex_chamberFacet_eq_relIndex_centralizerZero (hD : D.SatisfiesGroupAxioms)
    {Ca : Set D.base.Apartment} (hCa : AffineRootSystem.IsChamber D.base.affineRoots Ca) :
    (facetPositiveSubgroup D (ParahoricBuildingData.chamberFacet hCa.isFacet)).relIndex
        (facetZeroFixer D (ParahoricBuildingData.chamberFacet hCa.isFacet)) =
      ((facetPositiveSubgroup D (ParahoricBuildingData.chamberFacet hCa.isFacet)).comap
        (rationalPoints.map D.base.centralizer.j)).relIndex D.base.centralizerZero := by
  obtain ⟨ν, hν, -⟩ := D.base.exists_genericCocharacter_eval_nonneg 0
  have hfix := zeroStabilizer_eq_chamberFacetZeroFixer hD hCa
  have hA : D.base.centralizerZero.map (rationalPoints.map D.base.centralizer.j) ≤
      facetZeroFixer D (ParahoricBuildingData.chamberFacet hCa.isFacet) := by
    intro c hc
    rw [← hfix]
    exact (hD.iwahoriDecomposition Ca hCa ν hν).map_centralizerZero_le hc
  rw [Subgroup.relIndex_comap]
  apply relIndex_eq_relIndex_of_forall_exists hA
  intro b hb
  obtain ⟨q, hq⟩ := exists_chamber_positive_mul_centralizerZero hD hCa ν hν
    (isProP_chamber_unipotent_factor hD hCa ν) (isProP_chamber_unipotent_factor hD hCa (-ν))
    b⁻¹ (Subgroup.inv_mem _ hb)
  refine ⟨rationalPoints.map D.base.centralizer.j
    ((q.2⁻¹ : D.base.centralizerZero) : rationalPoints D.base.centralizer.Z),
    Subgroup.mem_map_of_mem _ (q.2⁻¹).2, ?_⟩
  have hb' : b = (rationalPoints.map D.base.centralizer.j
      (q.2 : rationalPoints D.base.centralizer.Z))⁻¹ * (q.1 : rationalPoints G)⁻¹ := by
    rw [← mul_inv_rev, ← hq, inv_inv]
  have hu : rationalPoints.map D.base.centralizer.j
      ((q.2⁻¹ : D.base.centralizerZero) : rationalPoints D.base.centralizer.Z) =
      (rationalPoints.map D.base.centralizer.j
        (q.2 : rationalPoints D.base.centralizer.Z))⁻¹ := by
    rw [Subgroup.coe_inv, map_inv]
  rw [hu, hb', inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
  exact Subgroup.inv_mem _ q.1.2

/-- **The order at a chamber as an index in `Z(F)^0`.** Under the group axioms, for every chamber
`C` there is an apartment chamber `Ca` such that `#Ḡ_C(𝓀)` is the index in `Z(F)^0` of the
preimage under `j : Z → G` of the positive subgroup of `Ca`. -/
theorem exists_card_reductiveQuotientPoints_chamber_eq_relIndex (hD : D.SatisfiesGroupAxioms)
    (C : BuildingFacet D.base.toValuationBuildingData) (hC : D.base.IsChamber C.val) :
    ∃ (Ca : Set D.base.Apartment) (hCa : AffineRootSystem.IsChamber D.base.affineRoots Ca),
      Nat.card (D.reductiveQuotientPoints C) =
        ((facetPositiveSubgroup D (ParahoricBuildingData.chamberFacet hCa.isFacet)).comap
          (rationalPoints.map D.base.centralizer.j)).relIndex D.base.centralizerZero := by
  obtain ⟨g, Ca, hCaC, hCval⟩ := id hC
  refine ⟨Ca, hCaC, ?_⟩
  have hC₀ch : D.base.IsChamber (ParahoricBuildingData.chamberFacet hCaC.isFacet).val :=
    isChamber_chamberFacet hCaC
  have hCC₀ : C = D.base.toValuationBuildingData.facetTranslateEquiv g
      (ParahoricBuildingData.chamberFacet hCaC.isFacet) := by
    apply Subtype.ext
    rw [D.base.toValuationBuildingData.facetTranslateEquiv_val, hCval]
    change _ = (g • ·) '' (D.base.apartmentMap '' Ca)
    rw [Set.image_image]
  rw [card_reductiveQuotientPoints_eq_relIndex hD, hCC₀, facetZeroFixer_translateFacet,
    facetPositiveSubgroup_translateFacet hD g _ hC₀ch, relIndex_conjugateSubgroup,
    relIndex_chamberFacet_eq_relIndex_centralizerZero hD hCaC]

/-- **The chamber order through `Z(F)^0`.** Under the group axioms, for every chamber `C` there
is a subgroup `N` of `Z(F)` such that `#Ḡ_C(𝓀) = [Z(F)^0 : Z(F)^0 ∩ N]`, the residue
characteristic `p` does not divide this index, and `N` has no nontrivial element whose order
is prime to `p`. -/
theorem exists_card_reductiveQuotientPoints_chamber_eq_relIndex_of_noTorsion
    (hD : D.SatisfiesGroupAxioms)
    (C : BuildingFacet D.base.toValuationBuildingData) (hC : D.base.IsChamber C.val) :
    ∃ N : Subgroup (rationalPoints D.base.centralizer.Z),
      Nat.card (D.reductiveQuotientPoints C) = N.relIndex D.base.centralizerZero ∧
      ¬ ringChar 𝓀[F] ∣ N.relIndex D.base.centralizerZero ∧
      ∀ z ∈ N, ∀ m : ℕ, m.Coprime (ringChar 𝓀[F]) → z ^ m = 1 → z = 1 := by
  let : Smooth G.X.hom := D.base.isConnectedReductive.smooth
  let : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  obtain ⟨Ca, hCa, hcard⟩ := exists_card_reductiveQuotientPoints_chamber_eq_relIndex hD C hC
  refine ⟨_, hcard, hcard ▸ not_dvd_card_reductiveQuotientPoints_chamber hD C hC, ?_⟩
  intro z hz m hm hzm
  have hpos := isProP_facetPositiveSubgroup hD localFieldPositiveProP
    (ParahoricBuildingData.chamberFacet hCa.isFacet)
  have hj : rationalPoints.map D.base.centralizer.j z = 1 :=
    hpos.eq_one_of_pow_eq_one hz hm (by rw [← map_pow, hzm, map_one])
  have : Mono D.base.centralizer.j.hom.hom := D.base.centralizer.isRepresentedBy.1
  exact (cancel_mono D.base.centralizer.j.hom.hom).mp
    (hj.trans (map_one (rationalPoints.map D.base.centralizer.j)).symm)

end Langlands.Geometry.Building.KPBuildingDatum
