import Langlands.GroupScheme.Reductive.RootGenerationProof
import Langlands.GroupScheme.Rational.RootSubgroupRepresentability
import Langlands.GroupScheme.Rational.SemigroupIntersectionGeometry
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.GroupScheme.NormalizerRepresentability

/-! # Commutation of semisimple subgroups from commutation of root subgroups -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- Over an algebraically closed field, a subgroup functor with a closed representative
contains the image of a semisimple group as soon as it contains the images of its root
subgroups for a split maximal torus. -/
theorem IsSemisimple.range_le_of_rootSubgroups_le
    {H G : GroupScheme (Spec (CommRingCat.of k))} (hH : IsSemisimple H)
    {S : CommGroupScheme (Spec (CommRingCat.of k))} (s : S.toGrp ⟶ H)
    (hs : IsSplitSubtorus s) (hsm : IsMaximalTorus s) (h : H ⟶ G)
    {F : SubgroupFunctor G} (hF : F.HasClosedRepresentative)
    (hroot : haveI := hH.isConnectedReductive.isAffineHom
      ∀ α ∈ relativeRoots s, RelativeRoot.subgroup s α ≤ F.comap h) :
    SubgroupFunctor.range h ≤ F := by
  let : IsAffineHom H.X.hom := hH.isConnectedReductive.isAffineHom
  obtain ⟨C, l, hlc, hl⟩ := hF
  have hq := hl.comap_subgroupIntersectionFst hlc h
  have hqc := isClosedSubgroup_subgroupIntersectionFst h hlc
  have htop := semisimpleRootGeneration k H hH S s hs hsm _ _ hqc
    (fun α hα => hq.2 ▸ hroot α hα)
  intro T x hx
  obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  have hy : y ∈ (SubgroupFunctor.range (subgroupIntersectionFst h l)).carrier T := by
    rw [htop]
    exact Subgroup.mem_top _
  rw [hq.2] at hy
  exact hy

/-- Over an algebraically closed field, let `H` and `A` be semisimple groups with split
maximal tori `s` and `t`, and `h : H ⟶ G`, `a : A ⟶ G` closed subgroups of an affine group.
If the images of every root subgroup of `H` and every root subgroup of `A` commute, then the
images of all points of `H` and `A` commute. -/
theorem IsSemisimple.commute_of_rootSubgroups_commute
    {H A G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (hH : IsSemisimple H) (hA : IsSemisimple A)
    {S T : CommGroupScheme (Spec (CommRingCat.of k))}
    (s : S.toGrp ⟶ H) (hs : IsSplitSubtorus s) (hsm : IsMaximalTorus s)
    (t : T.toGrp ⟶ A) (ht : IsSplitSubtorus t) (htm : IsMaximalTorus t)
    (h : H ⟶ G) (hh : IsClosedSubgroup h) (a : A ⟶ G) (ha : IsClosedSubgroup a)
    (hcomm : haveI := hH.isConnectedReductive.isAffineHom
      haveI := hA.isConnectedReductive.isAffineHom
      ∀ α ∈ relativeRoots s, ∀ β ∈ relativeRoots t, ∀ (U : Over (Spec (CommRingCat.of k)))
        (x : U ⟶ H.X) (y : U ⟶ A.X), x ∈ (RelativeRoot.subgroup s α).carrier U →
        y ∈ (RelativeRoot.subgroup t β).carrier U →
          Commute (x ≫ h.hom.hom) (y ≫ a.hom.hom))
    (U : Over (Spec (CommRingCat.of k))) (x : U ⟶ H.X) (y : U ⟶ A.X) :
    Commute (x ≫ h.hom.hom) (y ≫ a.hom.hom) := by
  let : IsAffineHom H.X.hom := hH.isConnectedReductive.isAffineHom
  let : IsAffineHom A.X.hom := hA.isConnectedReductive.isAffineHom
  let : Smooth A.X.hom := hA.isConnectedReductive.smooth
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  -- Every point of `H` commutes with the image of every root subgroup of `A`.
  have hstep : ∀ β ∈ relativeRoots t, ∀ (V : Over (Spec (CommRingCat.of k)))
      (w : V ⟶ H.X) (z : V ⟶ A.X), z ∈ (RelativeRoot.subgroup t β).carrier V →
        Commute (w ≫ h.hom.hom) (z ≫ a.hom.hom) := by
    intro β hβ
    obtain ⟨Uβ, jU, hjU, hjUc, _, _⟩ :=
      RelativeRoot.subgroup_has_smooth_closed_representative ht.1 t β
        ((mem_relativeRoots.mp hβ).1)
    have hF := (hasClosedRepresentative_normalizer_centralizer_range (jU ≫ a)
      (hjUc.comp ha)).2
    have hle := hH.range_le_of_rootSubgroups_le s hs hsm h hF (by
      intro α hα V x hx
      change x ≫ h.hom.hom ∈ (SubgroupFunctor.range (jU ≫ a)).centralizer.carrier V
      intro V' b z hz
      obtain ⟨z', rfl⟩ := SubgroupFunctor.mem_range.mp hz
      have hz' : z' ≫ jU.hom.hom ∈ (RelativeRoot.subgroup t β).carrier V' := by
        rw [← hjU.2]
        exact SubgroupFunctor.mem_range.mpr ⟨z', rfl⟩
      have hc := hcomm α hα β hβ V' (b ≫ x) (z' ≫ jU.hom.hom)
        ((RelativeRoot.subgroup s α).comp_mem b hx) hz'
      simpa only [Grp.comp_hom_hom, Category.assoc] using hc)
    intro V w z hz
    have hw := hle V (SubgroupFunctor.mem_range.mpr ⟨w, rfl⟩)
    have hz' : z ≫ a.hom.hom ∈ (SubgroupFunctor.range (jU ≫ a)).carrier V := by
      rw [← hjU.2] at hz
      obtain ⟨z', rfl⟩ := SubgroupFunctor.mem_range.mp hz
      exact SubgroupFunctor.mem_range.mpr ⟨z', by simp only [Grp.comp_hom_hom, Category.assoc]⟩
    simpa only [Category.id_comp] using hw V (𝟙 V) _ hz'
  -- Hence every point of `A` commutes with the image of `H`.
  have hF := (hasClosedRepresentative_normalizer_centralizer_range h hh).2
  have hle := hA.range_le_of_rootSubgroups_le t ht htm a hF (by
    intro β hβ V z hz
    change z ≫ a.hom.hom ∈ (SubgroupFunctor.range h).centralizer.carrier V
    intro V' b w hw
    obtain ⟨w', rfl⟩ := SubgroupFunctor.mem_range.mp hw
    have hc := hstep β hβ V' w' (b ≫ z) ((RelativeRoot.subgroup t β).comp_mem b hz)
    simpa only [Category.assoc] using hc.symm)
  have hy := hle U (SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩)
  simpa only [Category.id_comp] using (hy U (𝟙 U) _
    (SubgroupFunctor.mem_range.mpr ⟨x, rfl⟩)).symm

end Langlands.GroupScheme
