import Langlands.Representation.CuspidalInduction.RealOrder
/-! The actual middle group on every compact depth subgroup equals
the intersection with the algebraic dynamic centralizer. In particular
these middle groups are compact in the prescribed rational topology. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise NNReal
namespace CuspidalInduction.RootMotion
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.GroupScheme.RealTorusSpace
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {P : ParahoricBuildingData G}
open Langlands.AlgebraicGeometry.PointTopology
variable {v : TranslationSpace P.i} {lam : cocharacterLattice P.S}

theorem Signs.intersection (s : Signs (P := P) v lam) {K : Subgroup (rationalPoints G)}
    (ord : OrderedOnto K (positive P.i (-v) ⊓ K) (middle P.i v ⊓ K)
      (positive P.i v ⊓ K)) :
    middle P.i v ⊓ K =
      (Dynamic.centralizer (CommGroupScheme.groupHom lam ≫ P.i)).carrier (Over.mk (𝟙 _)) ⊓ K := by
  apply le_antisymm (inf_le_inf_right _ s.levi)
  intro g hg
  let _ : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let χ := CommGroupScheme.groupHom lam ≫ P.i
  let X : Over (Spec (CommRingCat.of F)) := Over.mk (𝟙 _)
  obtain ⟨q,hq,l,hl,a,ha,e⟩ := ord g hg.2
  have neg := radical_le (P := P) (v := -v) (m := -lam) (fun i => (s.neg i).1.mpr) hq.1
  rw [groupHom_neg_comp_eq_oppositeCocharacter] at neg
  have pos := radical_le (P := P) (v := v) (m := lam) (fun i => (s i).1.mpr) ha.1
  have lim : Dynamic.HasLimit χ (l*a) l := by
    simpa only [mul_one] using (Dynamic.hasLimit_of_mem_centralizer χ (s.levi hl.1)).mul χ pos
  have mem : l*a ∈ (Dynamic.parabolic χ).carrier X :=
    Subgroup.mul_mem _ (Dynamic.centralizer_le_parabolic _ _ (s.levi hl.1))
      (Dynamic.unipotent_le_parabolic _ _ pos)
  have eq : q = 1 := by
    apply Dynamic.eq_one_of_mem_opposite_unipotent_of_mem_parabolic χ neg
    rw [mul_assoc] at e
    have sub := ((Dynamic.parabolic χ).carrier X).mul_mem
      (Dynamic.centralizer_le_parabolic χ X hg.1) (Subgroup.inv_mem _ mem)
    rwa [← e,mul_inv_cancel_right] at sub
  rw [eq,one_mul] at e
  rw [e] at lim
  have h : l = g := lim.unique χ (Dynamic.hasLimit_of_mem_centralizer χ hg.1)
  exact h ▸ hl

theorem compact_middle (v : TranslationSpace P.i) {K : Subgroup (rationalPoints G)}
    (ord : OrderedOnto K (positive P.i (-v) ⊓ K) (middle P.i v ⊓ K)
      (positive P.i v ⊓ K)) :
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    IsCompact (K : Set (rationalPoints G)) →
      CompactSpace ↥(middle P.i v ⊓ K) := by
  let _ : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let _ : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  let _ : T2Space F := BruhatTits.localField_t2Space F
  obtain ⟨lam,s⟩ := integral (P := P) v
  let χ := CommGroupScheme.groupHom lam ≫ P.i
  have closed := isClosed_rationalPoint_subgroup F (Dynamic.centralizer χ) (Dynamic.Affine.centralizerHom χ)
    (Dynamic.Affine.isRepresentedBy_centralizerHom χ) (Dynamic.Affine.isClosedSubgroup_centralizerHom χ)
  intro compact
  rw [s.intersection ord]
  exact isCompact_iff_compactSpace.mp (compact.inter_left closed)

end CuspidalInduction.RootMotion
