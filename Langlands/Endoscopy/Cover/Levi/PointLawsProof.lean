import Langlands.Endoscopy.Cover.Levi.PointLaws
import Langlands.Endoscopy.Cover.PresentationProof
import Langlands.Endoscopy.Cover.CoverSquareProof
import Langlands.GroupScheme.AffinePointFiniteCoordinates
import Langlands.GroupScheme.Torus.SplittingAssembly

/-! # Exactness and cartesian lifts for the pullback to a twisted Levi -/

namespace Langlands.Endoscopy.Cover

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupTheory
open scoped _root_.CategoryTheory.MonObj

universe u v w

/-- Retain the two maps of the topological row when forgetting the topologies. -/
private def extensionOfRow {A E B : Type*} [Group A] [Group E] [Group B]
    [TopologicalSpace A] [TopologicalSpace E] [TopologicalSpace B]
    {i : A →* E} {p : E →* B} (h : TopologicalGroup.IsSES i p) : GroupExtension A E B where
  inl := i
  rightHom := p
  inl_injective := h.isClosedEmbedding.injective
  range_inl_eq_ker_rightHom := (MonoidHom.mulExact_iff.mp h.mulExact).symm
  rightHom_surjective := h.isOpenQuotientMap.surjective

/-- In a cartesian square, injectivity on the base gives injectivity on the
cover. The two coordinates also determine the comparison uniquely. -/
private theorem liftComparison {A E B E' B' : Type*} [CommGroup A] [Group E] [Group B]
    [Group E'] [Group B'] [TopologicalSpace A] [TopologicalSpace E] [TopologicalSpace B]
    [TopologicalSpace E'] [CompactSpace A] [IsTopologicalGroup E] [T2Space B] [T2Space E']
    (C : GroupExtension A E B) (D : GroupExtension A E' B')
    (hC : TopologicalGroup.IsSES C.inl C.rightHom) (j : B →* B') (l : E →* E')
    (hl : Continuous l) (hi : l.comp C.inl = D.inl) (hp : D.rightHom.comp l = j.comp C.rightHom) :
    (Function.Injective j → Function.Injective l) ∧
    ∃! e : E ≃ₜ* Pullback D.rightHom j, ∀ x, (e x).val = (l x, C.rightHom x) := by
  obtain ⟨_, e, h₁, h₂⟩ := cartesian_of_over C D hC j ⟨l, hl⟩
    ⟨DFunLike.congr_fun hi, DFunLike.congr_fun hp⟩
  have he (x : E) : (e x).val = (l x, C.rightHom x) := Prod.ext (h₁ x) (h₂ x)
  constructor
  · intro hj x y hxy
    have hbase : C.rightHom x = C.rightHom y := by
      apply hj
      calc
        j (C.rightHom x) = D.rightHom (l x) := (DFunLike.congr_fun hp x).symm
        _ = D.rightHom (l y) := congrArg D.rightHom hxy
        _ = j (C.rightHom y) := DFunLike.congr_fun hp y
    apply e.injective
    apply Subtype.ext
    rw [he, he, hxy, hbase]
  · refine ⟨e, he, ?_⟩
    intro e' he'
    exact DFunLike.ext _ _ fun x => Subtype.ext ((he' x).trans (he x).symm)

/-- The twisted Levi pullback is a central topological double cover, split
on the kernel, and a genuine torus lift gives the cartesian relative lift. -/
theorem leviPointLaws : LeviPointLawsStatement.{u,v,w} := by
  intro F K _ _ _ _ _ _ _ _ M hM T hT R _ D hD q
  let : TopologicalSpace (CommAlgCat.of F F) := inferInstanceAs (TopologicalSpace F)
  let : IsTopologicalRing (CommAlgCat.of F F) := inferInstanceAs (IsTopologicalRing F)
  let : T2Space (CommAlgCat.of F F) := inferInstanceAs (T2Space F)
  let : LocallyCompactSpace (CommAlgCat.of F F) := inferInstanceAs (LocallyCompactSpace F)
  have := hM.smooth
  have := hM.isAffineHom
  have : IsAffine M.X.left := isAffine_of_isAffineHom M.X.hom
  have : IsTopologicalGroup (ReductivePoints F M) :=
    affinePointsIsTopologicalGroup M (CommAlgCat.of F F)
  have : T2Space (ReductivePoints F M) := affinePointsT2Space M (CommAlgCat.of F F)
  have : LocallyCompactSpace (ReductivePoints F M) :=
    affinePointsLocallyCompactSpace M (CommAlgCat.of F F)
  have : IsAffine T.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus T.toGrp hT
  have : T2Space (Lie.AffinePoints T.toGrp F) := affinePointsT2Space T.toGrp (CommAlgCat.of F F)
  have hq : Continuous (leviQuotient q) := M.continuous_affinePointsTarget (CommAlgCat.of F F) q
  obtain ⟨-, -, ht, ht₂, hloc, hd, -⟩ := hD
  let E := extensionOfRow hd
  obtain ⟨hloc', he⟩ := pullback_ses E hd (leviQuotient q) hq
  have hses : TopologicalGroup.IsSES (D.leviInl q) (D.leviProjection q) := he
  have hdisc : IsDiscrete ((D.leviProjection q).ker : Set (D.LeviCover q)) := by
    rw [MonoidHom.mulExact_iff.mp hses.mulExact]
    exact (Set.finite_range (D.leviInl q)).isDiscrete
  have hquot := hses.isOpenQuotientMap.isQuotientMap
  have hcov := (hquot.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom hdisc).isCoveringMap
  have hc := pullbackExtension_central E (leviQuotient q) (by
    intro a _
    exact Subgroup.mem_center_iff.mpr fun b => mul_comm b a)
  have hfst : Continuous (D.leviToTorus q) := continuous_fst.comp continuous_subtype_val
  have hker : Continuous (D.leviKerLift q) :=
    ((continuous_const (y := (1 : D.DoubleCover))).prodMk continuous_subtype_val).subtype_mk _
  refine ⟨hq, inferInstance, inferInstance, hloc', hses, hcov, hc, hfst, hker,
    fun _ => rfl, fun _ => rfl, ?_⟩
  intro S hS I _ C hC j g hg h
  let l := D.leviLift q C j g.toMonoidHom h
  have : IsAffine S.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus S.toGrp hS
  have : T2Space (Lie.AffinePoints S.toGrp F) := affinePointsT2Space S.toGrp (CommAlgCat.of F F)
  have hj : Continuous (leviInclusion j) :=
    GroupScheme.continuous_affinePointsTarget S.toGrp (CommAlgCat.of F F) j
  obtain ⟨-, -, htC, -, -, hcC, -⟩ := hC
  have hl : Continuous l :=
    (g.continuous.prodMk (hj.comp hcC.isOpenQuotientMap.continuous)).subtype_mk _
  have hi : l.comp C.inl = D.leviInl q := by
    apply MonoidHom.ext
    intro a
    apply Subtype.ext
    refine Prod.ext (DFunLike.congr_fun hg a) ?_
    exact (congrArg (leviInclusion j) ((extensionOfRow hcC).rightHom_inl a)).trans (map_one _)
  exact ⟨hj, hl, hi, rfl, rfl,
    liftComparison (extensionOfRow hcC) (pullbackExtension E (leviQuotient q))
      hcC (leviInclusion j) l hl hi rfl⟩

end Langlands.Endoscopy.Cover
