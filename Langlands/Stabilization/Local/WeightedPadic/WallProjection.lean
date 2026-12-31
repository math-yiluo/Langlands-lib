import Langlands.Stabilization.Local.WeightedPadic.WallDeterminant
import Langlands.GroupScheme.Dynamic.CommonTorusIntersections
import Langlands.GroupScheme.Dynamic.ParabolicProduct
import Langlands.GroupScheme.Dynamic.ParabolicCharacters
import Langlands.GroupScheme.Rational.UnipotentParabolicContainment
import Langlands.GroupScheme.Rational.RootSignUnipotentInclusion
import Langlands.GroupScheme.Rational.CentralizerRootSupport
import Langlands.Representation.Plancherel.RationalCharacterTopology

/-! # Projection of a compact product to a wall Levi -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise ValuativeRel

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Plancherel

universe u

/-- Root signs for containment in a common face and opposition in its Levi. -/
structure WallRootSigns {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {S : CommGroupScheme (Spec (CommRingCat.of F))} (i : S.toGrp ⟶ G) [IsAffineHom G.X.hom]
    (ξ ψ ζ : cocharacterLattice S) : Prop where
  face : ∀ α ∈ relativeRoots i,
    0 ≤ latticePairing S α ξ ∨ 0 ≤ latticePairing S α ψ → 0 ≤ latticePairing S α ζ
  opposite : ∀ α ∈ relativeRoots i, latticePairing S α ζ = 0 →
    0 < latticePairing S α ψ → latticePairing S α ξ < 0

namespace SemistandardCompact

variable {F : Type u} [Field F] {G H M : GroupScheme (Spec (CommRingCat.of F))}
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {i : S.toGrp ⟶ G}
  {j : H ⟶ G} {s : S.toGrp ⟶ H} {l : M ⟶ H}

private theorem project_unipotent [IsAffine G.X.left] [IsSeparated G.X.hom]
    (ξ ζ : cocharacterLattice S)
    (hj : (Dynamic.centralizer (CommGroupScheme.groupHom ζ ≫ i)).IsRepresentedBy j)
    (hs : s ≫ j = i)
    (hu : Dynamic.unipotent (CommGroupScheme.groupHom ξ ≫ i) ≤
      Dynamic.parabolic (CommGroupScheme.groupHom ζ ≫ i))
    {u : rationalPoints G}
    (hx : u ∈ (Dynamic.unipotent (CommGroupScheme.groupHom ξ ≫ i)).carrier (Over.mk (𝟙 _))) :
    ∃ x : rationalPoints H,
      x ∈ (Dynamic.unipotent (CommGroupScheme.groupHom ξ ≫ s)).carrier (Over.mk (𝟙 _)) ∧
      Dynamic.HasLimit (CommGroupScheme.groupHom ζ ≫ i) u (rationalPoints.map j x) := by
  have h : u ∈ (↑((Dynamic.unipotent (CommGroupScheme.groupHom ξ ≫ i) ⊓
      Dynamic.parabolic (CommGroupScheme.groupHom ζ ≫ i)).carrier (Over.mk (𝟙 _))) :
      Set (rationalPoints G)) := ⟨hx, hu _ hx⟩
  rw [Dynamic.unipotent_inf_parabolic_eq_mul] at h
  obtain ⟨z, ⟨hzu, hzz⟩, v, ⟨_, hv⟩, rfl⟩ := Set.mem_mul.mp h
  rw [← hj.2] at hzz
  obtain ⟨x, rfl⟩ := (SubgroupFunctor.mem_range (f := j) (x := z)).mp hzz
  refine ⟨x, ?_, Dynamic.hasLimit_centralizer_mul_unipotent _ ?_ hv⟩
  · have hc := Dynamic.Affine.isClosedSubgroup_of_isRepresentedBy_centralizer _ hj
    rw [Dynamic.unipotent_eq_comap_of_isClosedSubgroup _ j hc, Category.assoc, hs]
    exact hzu
  · rw [← hj.2]
    exact SubgroupFunctor.mem_range.mpr ⟨x, rfl⟩

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private theorem height_eq_one {x : rationalPoints H} (hx : x ∈ rationalCommonNormKernel H) :
    localHeight H x = 1 := by
  rw [← rationalNormLogarithm_ker, MonoidHom.mem_ker] at hx
  simp [localHeight, hx]

private theorem height_unipotent (ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ H)
    {x : rationalPoints H} (hx : x ∈ (Dynamic.unipotent ν).carrier (Over.mk (𝟙 _))) :
    localHeight H x = 1 := by
  apply height_eq_one
  rw [mem_rationalCommonNormKernel]
  intro χ
  have : IsSeparated (Gm (Spec (CommRingCat.of F))).X.hom := by
    have : IsSeparated Gm.overSpecZ.{u}.hom := by
      change IsSeparated (Spec.map _)
      infer_instance
    change IsSeparated (Limits.pullback.snd _ (Gm.toSpecZ _))
    infer_instance
  have he := Dynamic.comp_eq_comp_of_hasLimit_to_commutative ν (Gm _) χ.toMul
    ((Dynamic.mem_unipotent ν).mp hx)
  rw [rationalCharacterEval, MonoidHom.comp_apply, characterEval_apply, he,
    MonObj.one_comp, map_one, map_one, map_one]

variable [IsAffineHom G.X.hom] {K : Subgroup (rationalPoints G)}

omit [IsNonarchimedeanLocalField F] in
/-- A cocharacter limit of a point of the adapted compact stays in the compact. -/
theorem limit_mem (hK : SemistandardCompact i K) (ζ : cocharacterLattice S)
    {x y : rationalPoints G} (hx : x ∈ K)
    (hy : Dynamic.HasLimit (CommGroupScheme.groupHom ζ ≫ i) x y) : y ∈ K := by
  let ν := CommGroupScheme.groupHom ζ ≫ i
  have hz := hy.mem_centralizer ν
  have hu : y⁻¹ * x ∈ (Dynamic.unipotent ν).carrier (Over.mk (𝟙 _)) := by
    rw [Dynamic.mem_unipotent]
    simpa only [inv_mul_cancel] using ((Dynamic.hasLimit_of_mem_centralizer ν hz).inv).mul ν hy
  exact ((hK.split ζ hz hu).mp (by rwa [mul_inv_cancel_left])).1

variable [IsAffineHom H.X.hom]

/-- Project the two radicals to opposite radicals in a wall Levi, and test
the middle factor against both the Levi height and the opposite determinant. -/
theorem wall (hK : SemistandardCompact i K) (hG : IsConnectedReductive G)
    (hS : IsSplitTorus S.toGrp) (ξ ψ ζ : cocharacterLattice S)
    (hj : (Dynamic.centralizer (CommGroupScheme.groupHom ζ ≫ i)).IsRepresentedBy j)
    (hs : s ≫ j = i) (hH : SemistandardCompact s (K.comap (rationalPoints.map j)))
    [IsAffine M.X.left]
    (hl : (Dynamic.centralizer (CommGroupScheme.groupHom ξ ≫ s)).IsRepresentedBy l)
    (t : S.toGrp ⟶ M) (ht : t ≫ l = s)
    (signs : WallRootSigns i ξ ψ ζ)
    (m : rationalPoints M) (u w : rationalPoints G)
    (hu : u ∈ (Dynamic.unipotent (CommGroupScheme.groupHom ξ ≫ i)).carrier (Over.mk (𝟙 _)))
    (hw : w ∈ (Dynamic.unipotent (CommGroupScheme.groupHom ψ ≫ i)).carrier (Over.mk (𝟙 _)))
    (hk : u * rationalPoints.map (l ≫ j) m * w ∈ K) :
    localHeight H (rationalPoints.map l m) = 1 ∧
      ∃ χ : rationalCharacters M, characterRestrict t χ = positiveWeightCharacter s (-ξ) ∧
        (localHeight M m).toAdd χ ≤ 0 := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  have := hG.smooth
  have := hG.connectedSpace
  have hc := Dynamic.Affine.isClosedSubgroup_of_isRepresentedBy_centralizer _ hj
  have : LocallyOfFiniteType H.X.hom := hc.locallyOfFiniteType
  obtain ⟨x, hx, hx'⟩ := project_unipotent ξ ζ hj hs
    (RelativeRoot.unipotent_le_parabolic_of_nonnegative_rootSupport hS i ξ ζ
      fun α hα h => signs.face α hα (.inl h)) hu
  obtain ⟨y, hy, hy'⟩ := project_unipotent ψ ζ hj hs
    (RelativeRoot.unipotent_le_parabolic_of_nonnegative_rootSupport hS i ψ ζ
      fun α hα h => signs.face α hα (.inr h)) hw
  have hop : Dynamic.unipotent (CommGroupScheme.groupHom ψ ≫ s) ≤
      Dynamic.unipotent (CommGroupScheme.groupHom (-ξ) ≫ s) := by
    apply Dynamic.unipotent_le_of_positive_rootSigns hS s ψ (-ξ)
    intro α hα h
    rw [map_neg, neg_pos]
    exact signs.opposite α (relativeRoots_subset_of_factor hj s hs hα)
      (relativeRoot_pairing_eq_zero_of_le_dynamicCentralizer hj s hs ζ le_rfl hα) h
  let z := rationalPoints.map l m
  let ν := CommGroupScheme.groupHom ζ ≫ i
  have hz : rationalPoints.map j z ∈ (Dynamic.centralizer ν).carrier (Over.mk (𝟙 _)) := by
    rw [← hj.2]
    exact SubgroupFunctor.mem_range.mpr ⟨z, rfl⟩
  have hp : x * z * y ∈ K.comap (rationalPoints.map j) := by
    rw [Subgroup.mem_comap, map_mul, map_mul]
    rw [rationalPoints.map_apply, Grp.comp_hom_hom, ← Category.assoc] at hk
    exact hK.limit_mem ζ hk ((hx'.mul ν (Dynamic.hasLimit_of_mem_centralizer ν hz)).mul ν hy')
  constructor
  · have he := height_eq_one
      (compactSubgroup_le_rationalCommonNormKernel H _ hH.maximal.1 hp)
    rwa [map_mul, map_mul, height_unipotent _ hx, height_unipotent _ hy,
      one_mul, mul_one] at he
  · obtain ⟨χ, he, hn⟩ := hH.lattice.exists_wallCharacter s ξ hS hl t ht
    exact ⟨χ, he, hn m x y hx (hop _ hy) hp⟩

end SemistandardCompact
end Langlands.Stabilization.Local.WeightedPadic
