import Langlands.AlgebraicGeometry.ComponentMonodromyFundamentalGroupProof
import Langlands.AlgebraicGeometry.EtaleInertiaTestKernel

/-! # Detecting geometric inertia by one pointed finite étale cover -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v

namespace Langlands.AlgebraicGeometry

open FiniteEtale EtaleInertiaTest

/-- A single pointed finite étale cover detects the inertia of the component
of the given mark. -/
theorem etaleInertiaTest : EtaleInertiaTestStatement.{u,v} := by
  intro k _ _ X C x _ _ π _ _ G _ _ ρ hπ U _ hd ht c hc
  have : Smooth x := SmoothOfRelativeDimension.smooth 1 x
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian x
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian π
  refine ⟨fun _ f _ _ e he => test_bounds ρ π hπ c f e he, ?_⟩
  have hc' : Set.range (c ≫ π) ⊆ Set.range U.ι := by rwa [Scheme.Opens.range_ι]
  let s := IsOpenImmersion.lift U.ι (c ≫ π) hc'
  have hs : s ≫ U.ι = c ≫ π := IsOpenImmersion.lift_fac ..
  have hX := smoothNormalDomainStalks (CommRingCat.of k) x inferInstance
  have : IrreducibleSpace X := EtaleNormalLocallyIrreducible.irreducibleSpace_of_connectedSpace
    (TraitModel.isLocallyPreirreducible_of_stalk_isDomain (fun z => (hX z).1))
  have : Nonempty U.toScheme := ⟨s (IsLocalRing.closedPoint k)⟩
  have : IrreducibleSpace U.toScheme := U.ι.isOpenEmbedding.irreducibleSpace
  have : Etale (pullback.snd π U.ι) := by
    rw [← pullbackRestrictIsoRestrict_hom_morphismRestrict]; infer_instance
  have hd' : Dense (Set.range (pullback.fst π U.ι)) := by
    rwa [Scheme.Pullback.range_fst, Scheme.Opens.range_ι]
  have ht' : IsGeometricTorsorOver ρ π hπ U.ι := by
    intro K _ _ a b hab
    have hcomp (y : Spec (.of K) ⟶ pullback π U.ι) :
        (y ≫ pullback.fst π U.ι) ≫ π = (y ≫ pullback.snd π U.ι) ≫ U.ι := by
      rw [Category.assoc, pullback.condition, Category.assoc]
    obtain ⟨g, hg, hu⟩ := ht K (a ≫ pullback.fst π U.ι) (b ≫ pullback.fst π U.ι)
      (by rw [hcomp, hab, hcomp]) (by
        rw [hcomp, ← Scheme.Opens.range_ι]
        rintro _ ⟨z, rfl⟩
        exact ⟨(a ≫ pullback.snd π U.ι) z, rfl⟩)
    refine ⟨g, ?_, fun h hh => hu h ?_⟩
    · apply pullback.hom_ext
      · simpa [restrictedAction] using hg
      · simp [restrictedAction, hab]
    · rw [hh]; simp [restrictedAction]
  let p : Fiber s (cover (pullback.snd π U.ι)) :=
    Over.homMk (pullback.lift c s hs.symm) (pullback.lift_snd ..)
  have hp : p.left ≫ pullback.fst π U.ι = c := pullback.lift_fst ..
  let z := c (IsLocalRing.closedPoint k)
  have hz : z ∈ Set.range (p.left ≫ pullback.fst π U.ι) := by rw [hp]; exact ⟨_, rfl⟩
  have hi := (componentMonodromyFundamentalGroup k X U C x U.ι G ρ π hπ hd' ht' k s p z hz).2
  obtain ⟨Z, e, he⟩ := exists_test_eq_kernel ρ π hπ U.ι s p
  rw [hp, hi] at he
  exact ⟨Z.obj.left, Z.obj.hom, e.left, inferInstance, inferInstance, (Over.w e).trans hs, he⟩

end Langlands.AlgebraicGeometry
