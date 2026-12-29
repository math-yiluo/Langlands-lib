import Langlands.Endoscopy.Rigid.Global.GeometricKernel

/-! # Detecting the derived center on maximal tori -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.CoverDiagram

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.AlgebraicFundamentalGroup QuotientCoordinates
open scoped _root_.CategoryTheory.MonObj

universe u v

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  (B : CoverDiagram G) (a : CompatibleChoices B.p)

local notation "K" => AlgebraicClosure F
local notation "C" => CommAlgCat.of F K

theorem derivedCenter_point_iff (g : G.affinePoints (C)) :
    g ∈ pointSubgroup K B.derivedCenterInGroup ↔
      G.affinePointsTarget B.p (C) g = 1 ∧ g ∈ pointSubgroup K B.d := by
  constructor
  · rintro ⟨z, rfl⟩
    have hz : z ≫ B.derivedCenter.hom.hom ≫ (B.d ≫ B.p).hom.hom = 1 := by
      rw [← Category.assoc, ← mem_range_kernelι_iff]
      exact SubgroupFunctor.mem_range.mpr ⟨z, rfl⟩
    refine ⟨?_, z ≫ B.derivedCenter.hom.hom, rfl⟩
    simpa only [affinePointsTarget_apply, derivedCenterInGroup, Grp.comp_hom_hom,
      Category.assoc] using hz
  · rintro ⟨hg, z, rfl⟩
    have hz : z ≫ (B.d ≫ B.p).hom.hom = 1 := by
      simpa only [affinePointsTarget_apply, Grp.comp_hom_hom, Category.assoc] using hg
    obtain ⟨w, hw⟩ := SubgroupFunctor.mem_range.mp ((mem_range_kernelι_iff _ _).mpr hz)
    refine ⟨w, ?_⟩
    simp only [affinePointsTarget_apply, derivedCenterInGroup, Grp.comp_hom_hom,
      ← Category.assoc, derivedCenter, hw]

/-- A point in the derived group on the given maximal torus lifts to the
inverse image torus of its chosen simply connected cover. -/
theorem lift_derived_point (t : affinePoints a.source.torus.toGrp (C))
    (ht : affinePointsTarget _ a.source.inclusion (C) t ∈ pointSubgroup K B.d) :
    ∃ z, affinePointsTarget a.source.scTorus.toGrp
      (CommGroupScheme.groupHom a.source.scToTorus) (C) z = t := by
  have h : t ≫ a.source.inclusion.hom.hom ∈
      (SubgroupFunctor.range a.source.derivedInclusion).carrier _ := by
    rw [a.source.isCover.isDerivedSubgroup.2, ← B.cover.isDerivedSubgroup.2]
    exact ht
  obtain ⟨d, hd⟩ := SubgroupFunctor.mem_range.mp h
  have hπ := a.source.isCover.isSimplyConnectedCover.isCentralIsogeny
  have := hπ.surjective
  have := hπ.locallyOfFinitePresentation
  have := hπ.isFinite
  obtain ⟨x, hx⟩ := affinePointsTarget_surjective_of_isAlgClosed K a.source.covering d
  have hx' : x ≫ (a.source.covering ≫ a.source.derivedInclusion).hom.hom =
      t ≫ a.source.inclusion.hom.hom := by
    rw [Grp.comp_hom_hom, ← Category.assoc, ← hd]
    exact congrArg (fun z => z ≫ a.source.derivedInclusion.hom.hom) hx
  let P := subgroupIntersection_isPullback (a.source.covering ≫ a.source.derivedInclusion)
    a.source.inclusion
  exact ⟨P.lift x t hx', P.lift_snd _ _ hx'⟩

theorem derivedCenter_test (t : affinePoints a.source.torus.toGrp (C))
    (ht : affinePointsTarget _ a.source.inclusion (C) t ∈
      pointSubgroup K B.derivedCenterInGroup) :
    affinePointsTarget _ (CommGroupScheme.groupHom a.torusMap) (C) t = 1 ∧
      ∃ z, affinePointsTarget a.source.scTorus.toGrp
        (CommGroupScheme.groupHom a.source.scToTorus) (C) z = t := by
  obtain ⟨hp, hd⟩ := (B.derivedCenter_point_iff _).mp ht
  refine ⟨?_, B.lift_derived_point a t hd⟩
  have : Mono a.target.inclusion.hom.hom.left := a.target.isMaximal.2.1.mono
  have : Mono a.target.inclusion.hom.hom := Over.mono_of_mono_left _
  apply (cancel_mono a.target.inclusion.hom.hom).mp
  rw [affinePointsTarget_apply, Category.assoc, ← Grp.comp_hom_hom, ← a.comm,
    Grp.comp_hom_hom, ← Category.assoc, MonObj.one_comp]
  exact hp

variable {L : Type v} [Field L] {X : ReductiveObject L} (b : CompatibleChoices X.q)
  (e : b.source.lattice (AlgebraicClosure L) →ₗ[ℤ] a.source.lattice (AlgebraicClosure F))
  (ιK : (AlgebraicClosure F)ˣ →* (AlgebraicClosure L)ˣ)

local notation "M" => AlgebraicClosure L
local notation "D" => CommAlgCat.of L M

/-- The comparison carries the copy of the finite central subgroup of
the endoscopic group into the derived center of the ambient group. -/
def MapsCenter : Prop :=
  ∀ (x : b.source.lattice M) (ξ : Kˣ), IsOfFinOrder ξ →
    affinePointsTarget _ b.source.inclusion (D) (cocharacterEval x (ιK ξ)) ∈
      pointSubgroup M X.z →
    affinePointsTarget _ a.source.inclusion (C) (cocharacterEval (e x) ξ) ∈
      pointSubgroup K B.derivedCenterInGroup

theorem mapsKernel (h : X.IsValid M) (he : B.MapsCenter a b e ιK) : MapsKernel b a e ιK := by
  intro x ξ hξ hx
  apply B.derivedCenter_test a
  apply he x ξ hξ
  rw [← h.ker]
  have hx' : affinePointsTarget _ (CommGroupScheme.groupHom b.torusMap) (D)
      (cocharacterEval x (ιK ξ)) = 1 :=
    (cocharacterEvalHom_map b.torusMap x (ιK ξ)).symm.trans hx
  rw [affinePointsTarget_apply, affinePointsTarget_apply, Category.assoc,
    ← Grp.comp_hom_hom, b.comm, Grp.comp_hom_hom, ← Category.assoc]
  rw [affinePointsTarget_apply] at hx'
  rw [hx', MonObj.one_comp]

end Langlands.Endoscopy.Rigid.Global.CoverDiagram
