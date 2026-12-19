import Langlands.GroupScheme.FiniteFieldTorsorPoint.SmoothReduction
import Langlands.GroupScheme.CommutativeSubquotients
import Langlands.GroupScheme.ReducedSubgroup

/-! # Geometric points and the component quotient of the reduced subgroup -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.GaloisPoint

open IdentityComponent

universe u

/-- A geometric point is neutral precisely when its image lies in the connected
component of the identity in the original scheme. -/
theorem mem_neutralInclusion_range_iff (k : Type u) [Field k]
    (G : CommGroupScheme (Spec (.of k))) [LocallyOfFiniteType G.X.hom]
    (p : geometricPoints k G) :
    p ∈ (neutralInclusion k G).range ↔
      ∀ x, p.left x ∈ connectedComponent (identityPoint G.toGrp) := by
  rw [← FiniteType.range_finiteTypeIdentityComponentι]
  constructor
  · rintro ⟨q, rfl⟩ x
    exact ⟨q.left x, rfl⟩
  · intro hp
    let i := (finiteTypeIdentityComponentι G.toGrp).hom.hom
    have h : Set.range p.left ⊆ Set.range i.left := by
      rintro _ ⟨x, rfl⟩
      exact hp x
    exact ⟨FiniteEtaleImage.liftOver i p h, FiniteEtaleImage.liftOver_fac i p h⟩

/-- A surjective closed immersion of groups preserves and reflects neutrality
of geometric points. -/
theorem mem_neutralInclusion_range_iff_map {k : Type u} [Field k]
    {H G : CommGroupScheme (Spec (.of k))} [LocallyOfFiniteType H.X.hom]
    [LocallyOfFiniteType G.X.hom] (j : H.toGrp ⟶ G.toGrp)
    [IsClosedImmersion j.hom.hom.left] (hj : Set.range j.hom.hom.left = Set.univ)
    (p : geometricPoints k H) :
    p ∈ (neutralInclusion k H).range ↔
      affinePointsTarget H.toGrp j (CommAlgCat.of k (AlgebraicClosure k)) p ∈
        (neutralInclusion k G).range := by
  let e : H.X.left ≃ₜ G.X.left :=
    j.hom.hom.left.isClosedEmbedding.isEmbedding.toHomeomorphOfSurjective
      (Set.range_eq_univ.mp hj)
  have he : e (identityPoint H.toGrp) = identityPoint G.toGrp :=
    congrArg (fun f => f.left (basePoint k)) (IsMonHom.one_hom j.hom.hom)
  rw [mem_neutralInclusion_range_iff, mem_neutralInclusion_range_iff, ← he]
  apply forall_congr'
  intro x
  change p.left x ∈ connectedComponent _ ↔ e (p.left x) ∈ connectedComponent _
  refine ⟨fun h => e.continuous.mapsTo_connectedComponent _ h, fun h => ?_⟩
  simpa only [e.symm_apply_apply] using e.symm.continuous.mapsTo_connectedComponent _ h

/-- For a surjective closed immersion, a bijection on geometric points descends
to an isomorphism of component quotients. -/
theorem componentGroupEquiv_of_bijective {k : Type u} [Field k]
    {H G : CommGroupScheme (Spec (.of k))} [LocallyOfFiniteType H.X.hom]
    [LocallyOfFiniteType G.X.hom] (j : H.toGrp ⟶ G.toGrp)
    [IsClosedImmersion j.hom.hom.left] (hj : Set.range j.hom.hom.left = Set.univ) :
    let f := affinePointsTarget H.toGrp j (CommAlgCat.of k (AlgebraicClosure k))
    Function.Bijective f →
      ∃ e : componentGroup k H ≃* componentGroup k G,
        ∀ p : geometricPoints k H, e (componentProjection k H p) = componentProjection k G (f p) := by
  intro f hf
  have hm : (neutralInclusion k H).range.map f = (neutralInclusion k G).range := by
    apply Subgroup.ext
    intro y
    obtain ⟨p, rfl⟩ := hf.surjective y
    rw [Subgroup.mem_map_iff_mem hf.injective]
    exact mem_neutralInclusion_range_iff_map j hj p
  exact ⟨QuotientGroup.congr _ _ (MulEquiv.ofBijective f hf) hm, fun _ => rfl⟩

/-- The reduced subgroup realizes the geometric points and their component
quotient over a perfect field. -/
theorem smoothReduction : SmoothReductionStatement := by
  intro k _ _ G _
  have : Mono (reducedSubgroupι G.toGrp).hom.hom :=
    inferInstanceAs (Mono (ReducedSubgroup.redOverι G.toGrp))
  let H : CommGroupScheme (Spec (.of k)) :=
    { toGrp := reducedSubgroup G.toGrp
      comm := isCommMonObj_of_mono (reducedSubgroupι G.toGrp) }
  let j : H.toGrp ⟶ G.toGrp := reducedSubgroupι G.toGrp
  have h : LocallyOfFiniteType H.X.hom :=
    inferInstanceAs (LocallyOfFiniteType (ReducedSubgroup.redOver G.toGrp).hom)
  have hj : IsClosedImmersion j.hom.hom.left :=
    ReducedSubgroup.isClosedImmersion_reducedSubgroupι G.toGrp
  have hr : Set.range j.hom.hom.left = Set.univ := ReducedSubgroup.range_redι G.X.left
  let f : geometricPoints k H →* geometricPoints k G :=
    affinePointsTarget H.toGrp j (CommAlgCat.of k (AlgebraicClosure k))
  have hf : Function.Bijective f := by
    constructor
    · exact fun _ _ hxy => (cancel_mono j.hom.hom).mp hxy
    · intro p
      have : IsReduced ((algSpec (CommRingCat.of k)).obj
          (Opposite.op (CommAlgCat.of k (AlgebraicClosure k)))).left :=
        inferInstanceAs (IsReduced (Spec (CommRingCat.of (AlgebraicClosure k))))
      exact ⟨ReducedSubgroup.liftOver (S := G.toGrp) p,
        ReducedSubgroup.liftOver_fac (S := G.toGrp) p⟩
  refine ⟨H, j, h, ReducedSubgroup.smooth_reducedSubgroup G.toGrp, hj, hr, ?_, hf, ?_⟩
  · intro hqc
    exact inferInstanceAs (QuasiCompact (ReducedSubgroup.redι G.X.left ≫ G.X.hom))
  · exact componentGroupEquiv_of_bijective j hr hf

end Langlands.GroupScheme.GaloisPoint
