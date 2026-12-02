import Langlands.Geometry.Building.Admissible.StabilizerStatement
import Langlands.Geometry.Building.Kottwitz.ZeroKernelProof
import Langlands.Geometry.Building.Kottwitz.ReductiveFunctorialityProof
import Langlands.Geometry.Building.Kottwitz.ZExtensionKernelProof
import Langlands.Geometry.Building.Kottwitz.ZExtensionRationalKernelReduction
import Langlands.Geometry.Building.KPZeroNormKernel
import Langlands.Geometry.Building.RootGroupZeroFixer

/-!
# Stabilizers and parahoric subgroups under admissible embeddings: proof

This module proves `AdmissibleEmbeddingStabilizerStatement`. Part 1 is the equivariance of an
admissible map. Part 2 combines part 1 with three facts about parahoric subgroups of a point:
their elements lie in `G(F)^0` and fix the point (`parahoric_le_zeroFixer`, from KP Axiom 4.1.6);
conversely an element of `H(F)^0` fixing a point lies in its parahoric subgroups (KP Axiom
4.1.8 (2)); and `e(G(F)^0) ⊆ H(F)^0`, because both are kernels of rational Kottwitz
homomorphisms (KP Proposition 11.5.4), which are functorial (KP Lemma 11.5.1).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme

namespace Langlands.Geometry.Building

namespace ParahoricBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

/-- `G(F)^0` is the kernel of the rational Kottwitz homomorphism (KP Proposition 11.5.4). -/
theorem zeroSubgroup_eq_ker_reductiveKottwitzRational (P : ParahoricBuildingData G)
    (hG : IsConnectedReductive G) :
    P.zeroSubgroup = (Kottwitz.reductiveKottwitzRational F G hG).ker :=
  Kottwitz.zeroKernel F G hG _ _ _ _ P.zeroDatum

/-- `G(F)^0` is a normal subgroup of `G(F)`, as the kernel of a homomorphism. -/
theorem zeroSubgroup_normal_of_isConnectedReductive (P : ParahoricBuildingData G)
    (hG : IsConnectedReductive G) : P.zeroSubgroup.Normal := by
  rw [P.zeroSubgroup_eq_ker_reductiveKottwitzRational hG]
  exact MonoidHom.normal_ker _

/-- Every homomorphism `e : G → H` of connected reductive groups maps `G(F)^0` into `H(F)^0`,
for any parahoric data `P` of `G` and `Q` of `H`: both are kernels of rational Kottwitz
homomorphisms, which are functorial (KP Lemma 11.5.1). -/
theorem zeroSubgroup_le_comap_zeroSubgroup (P : ParahoricBuildingData G)
    (Q : ParahoricBuildingData H) (hG : IsConnectedReductive G) (hH : IsConnectedReductive H)
    (e : G ⟶ H) : P.zeroSubgroup ≤ Q.zeroSubgroup.comap (rationalPoints.map e) := by
  intro g hg
  have hg' : Kottwitz.reductiveKottwitzRational F G hG g = 1 := by
    rw [P.zeroSubgroup_eq_ker_reductiveKottwitzRational hG] at hg
    exact hg
  have hQ : Q.zeroSubgroup = (Kottwitz.reductiveKottwitzRational F H hH).ker :=
    Q.zeroSubgroup_eq_ker_reductiveKottwitzRational hH
  rw [Subgroup.mem_comap, hQ, MonoidHom.mem_ker]
  apply Kottwitz.reductiveInvariantInclusion_injective F H hH
  rw [map_one]
  apply Multiplicative.toAdd.injective
  rw [toAdd_one, Kottwitz.rationalKottwitz_map_of_inputs Kottwitz.reductiveKottwitzFunctoriality
    Kottwitz.reductiveKottwitzDescent_assembled F G H hG hH e g, hg', map_one, toAdd_one,
    map_zero]

/-- Under KP Axiom 4.1.6 (`P.SatisfiesApartmentAxioms`), every element of a parahoric subgroup
`Q = g P_x g⁻¹` of the point `y = g · x` lies in `G(F)^0` and fixes `y`. -/
theorem IsParahoricAt.mem_zeroSubgroup_and_smul_eq (P : ParahoricBuildingData G)
    (hP : P.SatisfiesApartmentAxioms) (hG : IsConnectedReductive G) {y : P.ReducedBuilding}
    {Q : Subgroup (rationalPoints G)} (hQ : P.IsParahoricAt y Q) {q : rationalPoints G}
    (hq : q ∈ Q) : q ∈ P.zeroSubgroup ∧ q • y = y := by
  obtain ⟨g, x, rfl, rfl⟩ := hQ
  obtain ⟨p, hp, rfl⟩ := Subgroup.mem_map.1 hq
  obtain ⟨hp0, hpx⟩ := P.mem_zeroFixer.1 (P.parahoric_le_zeroFixer hP {x} hp)
  refine ⟨(P.zeroSubgroup_normal_of_isConnectedReductive hG).conj_mem p hp0 g, ?_⟩
  change (g * p * g⁻¹) • g • P.apartmentMap x = g • P.apartmentMap x
  rw [mul_smul, mul_smul, inv_smul_smul, hpx x (Set.mem_singleton x)]

/-- Under KP Axiom 4.1.8 (2) (`P.HasZeroFixerGenerators`), an element of `G(F)^0` fixing the
point `y = h · x` lies in the parahoric subgroup `Q = h P_x h⁻¹` of `y`. -/
theorem IsParahoricAt.mem_of_mem_zeroSubgroup (P : ParahoricBuildingData G)
    (hgen : P.HasZeroFixerGenerators) (hG : IsConnectedReductive G) {y : P.ReducedBuilding}
    {Q : Subgroup (rationalPoints G)} (hQ : P.IsParahoricAt y Q) {r : rationalPoints G}
    (hr0 : r ∈ P.zeroSubgroup) (hry : r • y = y) : r ∈ Q := by
  obtain ⟨h, x, rfl, rfl⟩ := hQ
  have hfix : h⁻¹ * r * h ∈ P.zeroFixer {x} := by
    refine P.mem_zeroFixer.2 ⟨?_, fun x' hx' => ?_⟩
    · have := (P.zeroSubgroup_normal_of_isConnectedReductive hG).conj_mem r hr0 h⁻¹
      rwa [inv_inv] at this
    · rw [Set.mem_singleton_iff.1 hx', mul_smul, mul_smul, hry, inv_smul_smul]
  have hb : P.IsBoundedSubset {x} := fun f => by
    rw [Set.image_singleton]
    exact bddAbove_singleton
  refine Subgroup.mem_map.2
    ⟨h⁻¹ * r * h, hgen.zeroFixer_le_parahoric (Set.singleton_nonempty x) hb hfix, ?_⟩
  change h * (h⁻¹ * r * h) * h⁻¹ = r
  group

end ParahoricBuildingData

/-- **Stabilizers and parahoric subgroups under admissible embeddings.** For an admissible
embedding `θ` of enlarged buildings along a closed immersion `e : G ⟶ H`, `e` maps the full
stabilizer of `z` into that of `θ z` and every parahoric subgroup of `G(F)` at `z` into every
parahoric subgroup of `H(F)` at `θ z`. -/
theorem admissibleEmbeddingStabilizer : AdmissibleEmbeddingStabilizerStatement.{u} := by
  intro 𝔅 h𝔅 F _ _ _ _ G H _ _ hG hH e _ BG BH θ hθ z
  have part1 : BG.enlargedStabilizer z ≤
      (BH.enlargedStabilizer (θ z)).comap (rationalPoints.map e) := by
    intro g hg
    have hg' : g • z = z := hg
    change rationalPoints.map e g • θ z = θ z
    rw [← hθ.map_smul, hg']
  refine ⟨part1, fun QG QH hQG hQH q hq => ?_⟩
  obtain ⟨hq0, hqz⟩ := ParahoricBuildingData.IsParahoricAt.mem_zeroSubgroup_and_smul_eq _
    (h𝔅 F G hG).affineRootSystem.apartmentAxioms hG hQG hq
  have hqst : q ∈ BG.enlargedStabilizer z :=
    BG.mem_enlargedStabilizer.2
      ⟨(𝔅.datum F G hG).base.zeroDatum.zeroSubgroup_le_rationalCommonNormKernel hq0, hqz⟩
  exact ParahoricBuildingData.IsParahoricAt.mem_of_mem_zeroSubgroup _
    (h𝔅 F H hH).rootGroupAction.zeroFixerGenerators hH hQH
    ((𝔅.datum F G hG).base.zeroSubgroup_le_comap_zeroSubgroup _ hG hH e hq0)
    (BH.mem_enlargedStabilizer.1 (part1 hqst)).2

end Langlands.Geometry.Building
