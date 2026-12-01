import Langlands.Representation.Plancherel.ParabolicPointUniformNumerator

/-! # An opposite Iwahori contraction basis at a prescribed cocharacter point -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Plancherel

open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {G : GroupScheme (Spec (CommRingCat.of k))}
  [Smooth G.X.hom] [IsAffineHom G.X.hom] [IsSeparated G.X.hom]

local instance dynamicCentralBasisAffine : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
local instance dynamicCentralBasisTopology : TopologicalSpace (RationalPoint k G.X) :=
  rationalPointTopology k G.X

/-- For a cocharacter `χ` and a unit `t` whose powers tend to zero, the point
`χ(t)` lies in the centralizer and has an opposite Iwahori contraction basis for
the dynamic radical, the centralizer and the opposite dynamic radical. -/
theorem dynamic_oppositeIwahoriContractionBasis_cocharPoint
    [LocallyCompactSpace (RationalPoint k G.X)] [NonarchimedeanGroup (RationalPoint k G.X)]
    (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G) (t : kˣ)
    (ht : Tendsto (fun n : ℕ => (t : k) ^ n) atTop (𝓝 0)) :
    BruhatTits.DynamicUnipotentContainment.cocharPoint χ t ∈
        (Dynamic.centralizer χ).carrier (Over.mk (𝟙 _)) ∧
      Jacquet.HasOppositeIwahoriContractionBasis
        ((Dynamic.unipotent χ).carrier (Over.mk (𝟙 _)))
        ((Dynamic.centralizer χ).carrier (Over.mk (𝟙 _)))
        ((Dynamic.unipotent (Dynamic.inverseCocharacter χ)).carrier (Over.mk (𝟙 _)))
        (BruhatTits.DynamicUnipotentContainment.cocharPoint χ t) := by
  have : T2Space k := Langlands.BruhatTits.localField_t2Space k
  have hOc : IsClosed (((Dynamic.unipotent (Dynamic.inverseCocharacter χ)).carrier
      (Over.mk (𝟙 _)) : Subgroup (RationalPoint k G.X)) : Set (RationalPoint k G.X)) :=
    isClosed_rationalPoint_subgroup k _ (Dynamic.Affine.unipotentHom _)
      (Dynamic.Affine.isRepresentedBy_unipotentHom _)
      (Dynamic.Affine.isClosedSubgroup_unipotentHom _)
  have hUc : IsClosed (((Dynamic.unipotent χ).carrier
      (Over.mk (𝟙 _)) : Subgroup (RationalPoint k G.X)) : Set (RationalPoint k G.X)) :=
    isClosed_rationalPoint_subgroup k _ (Dynamic.Affine.unipotentHom _)
      (Dynamic.Affine.isRepresentedBy_unipotentHom _)
      (Dynamic.Affine.isClosedSubgroup_unipotentHom _)
  have hgM := BruhatTits.DynamicUnipotentContainment.cocharPoint_mem_centralizer χ t
  have hcomm : ∀ m ∈ (Dynamic.centralizer χ).carrier (Over.mk (𝟙 _)),
      m * BruhatTits.DynamicUnipotentContainment.cocharPoint χ t =
        BruhatTits.DynamicUnipotentContainment.cocharPoint χ t * m :=
    fun m hm => (BruhatTits.DynamicUnipotentContainment.commute_cocharPoint χ hm t).eq
  have hcontrU := BruhatTits.DynamicUnipotentContainment.eventually_cocharPoint_pow_conj_mem_ambient
    χ t ht
  have hcontrO : ∀ C : Set (RationalPoint k G.X), IsCompact C →
      C ⊆ (((Dynamic.unipotent (Dynamic.inverseCocharacter χ)).carrier (Over.mk (𝟙 _)) :
        Subgroup (RationalPoint k G.X)) : Set (RationalPoint k G.X)) →
      ∀ W ∈ 𝓝 (1 : RationalPoint k G.X), ∀ᶠ n : ℕ in atTop, ∀ c ∈ C,
        (BruhatTits.DynamicUnipotentContainment.cocharPoint χ t ^ n)⁻¹ * c *
          BruhatTits.DynamicUnipotentContainment.cocharPoint χ t ^ n ∈ W := by
    intro C hC hCO W hW
    have h := BruhatTits.DynamicUnipotentContainment.eventually_cocharPoint_pow_conj_mem_ambient
      (Dynamic.inverseCocharacter χ) t ht C hC hCO W hW
    simpa only [BruhatTits.DynamicUnipotentContainment.cocharPoint_inverseCocharacter, inv_pow,
      inv_inv] using h
  refine ⟨hgM, ?_⟩
  have htop : (rationalPointTopology k G.X) = rationalSchemeTopology k G.X :=
    rationalPointTopology_eq_rationalSchemeTopology k G.X
  refine Jacquet.hasOppositeIwahoriContractionBasis_of_contraction hOc hUc hgM hcomm ?_ ?_
    (Aubert.General.RationalPointFamily.dynamic_opposite_factorization_unique χ) ?_
    hcontrU hcontrO
  · rw [← Dynamic.centralizer_inverseCocharacter χ]
    exact Dynamic.centralizer_le_normalizer_unipotent _ _
  · exact Dynamic.centralizer_le_normalizer_unipotent _ _
  · have hcell := Dynamic.opposite_cell_mem_nhds_one k G χ
    rw [← htop] at hcell
    exact hcell

end Langlands.Plancherel
