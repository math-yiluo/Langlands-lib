import Langlands.Endoscopy.Weighted.FacetGeometricSplit
import Langlands.GroupScheme.Torus.CharacterMapHom
import Langlands.GroupScheme.Torus.CharacterIsomorphism
import Langlands.GroupScheme.Torus.RelativeMonomorphismClosedImmersion
import Langlands.GroupScheme.Torus.SurjectionIsogenySectionProof
import Langlands.GroupScheme.Torus.SplitLatticeBaseChange

/-! # A split torus from the invariant integral directions -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.InvariantTorus

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard GradedNilpotent
open scoped CategoryTheory.MonObj GeometricLie RationalLie

universe i x y r
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 120000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]

local notation "kbar" => AlgebraicClosure k
local notation "base" => Spec (CommRingCat.of k)
local notation "b" => algebraBaseMap k kbar

/-- Evaluation on a lattice of integral directions has image of the same rank. -/
theorem rank_eval {X : Type x} [AddCommGroup X] [Module.Finite ℤ X] [Module.Free ℤ X]
    (U : Submodule ℤ (X →ₗ[ℤ] ℤ)) :
    Module.finrank ℤ (LinearMap.range U.subtype.flip) = Module.finrank ℤ U := by
  let A := LinearMap.range U.subtype.flip
  have hi : Function.Injective A.subtype.flip := by
    intro u v h
    apply Subtype.ext
    apply LinearMap.ext
    intro χ
    exact DFunLike.congr_fun h (U.subtype.flip.rangeRestrict χ)
  apply le_antisymm
  · have h := A.finrank_le
    rw [Module.finrank_linearMap_self] at h
    exact h
  · have h := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_linearMap_self] at h
    exact h

/-- A split torus with a surjection of the abstract characters onto its characters,
constant on tame orbits. -/
theorem exists_quotient (t : Transport R k) :
    ∃ (S : CommGroupScheme base) (q : D.X →ₗ[ℤ] characterLattice S),
      Function.Surjective q ∧ (∀ τ χ, q (t.weight τ χ) = q χ) ∧
        ∃ (I : Type r) (_ : Finite I), Nonempty (S.toGrp ≅ splitTorus base I) ∧
          Nat.card I = Module.finrank ℤ t.invariantDirections := by
  let I := ULift.{r} (Fin (Module.finrank ℤ t.invariantDirections))
  let S := splitTorus.commGroupScheme base I
  let f := t.invariantDirections.subtype.flip
  have h : Module.finrank ℤ (LinearMap.range f) = Module.finrank ℤ (I → ℤ) := by
    rw [Module.finrank_pi, rank_eval t.invariantDirections]
    simp [I]
  let e : LinearMap.range f ≃ₗ[ℤ] characterLattice S :=
    (LinearEquiv.ofFinrankEq _ _ h).trans (splitTorus.characterLatticeEquiv k I).symm.toIntLinearEquiv
  refine ⟨S, e.toLinearMap.comp f.rangeRestrict, e.surjective.comp f.surjective_rangeRestrict,
    ?_, I, inferInstance, ⟨Iso.refl _⟩, by simp [I]⟩
  intro τ χ
  apply congrArg e
  apply Subtype.ext
  apply LinearMap.ext
  intro ℓ
  exact ℓ.property τ χ

/-- A surjection on characters is realized by a closed embedding of split tori. -/
theorem exists_embedding {A T : CommGroupScheme (Spec (CommRingCat.of k))}
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus T.toGrp)
    (F : characterLattice T →ₗ[ℤ] characterLattice A) (hF : Function.Surjective F) :
    ∃ a : A ⟶ T, IsClosedSubgroup (CommGroupScheme.groupHom a) ∧
      ∀ χ : characterLattice T, a ≫ χ = F χ := by
  have := (TorusSurjectionIsogenySection.characterLattice_free_finite hA).1
  obtain ⟨s, hs⟩ := F.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hF)
  obtain ⟨a, ha⟩ := hT.exists_hom_of_characterMap F.toAddMonoidHom
  obtain ⟨c, hc⟩ := hA.exists_hom_of_characterMap s.toAddMonoidHom
  have e : a ≫ c = 𝟙 A := by
    apply hA.hom_ext_of_characters
    intro χ
    rw [Category.assoc, hc, ha, Category.id_comp]
    exact DFunLike.congr_fun hs χ
  have hm : (CommGroupScheme.groupHom a).hom.hom ≫ (CommGroupScheme.groupHom c).hom.hom =
      𝟙 A.X := congrArg (fun u => (CommGroupScheme.groupHom u).hom.hom) e
  have : Mono (CommGroupScheme.groupHom a).hom.hom := mono_of_mono_fac hm
  have := hT.isAffineHom
  have := hT.smooth
  exact ⟨a, hA.isClosedSubgroup_of_mono _, ha⟩

/-- Realize the quotient on the geometric pinned torus by base change on characters. -/
theorem realize (C : SplitChart R k) {S : CommGroupScheme (Spec (CommRingCat.of k))}
    (hS : IsSplitTorus S.toGrp) (q : D.X →ₗ[ℤ] characterLattice S) (hq : Function.Surjective q) :
    ∃ a : (CommGroupScheme.baseChange b).obj S ⟶ C.p.toSplitPinning.torus,
      IsClosedSubgroup (CommGroupScheme.groupHom a) ∧
        ∀ χ, a ≫ C.L.weight χ = characterLattice.baseChange b S (q χ) := by
  let e : characterLattice S ≃ₗ[ℤ] characterLattice ((CommGroupScheme.baseChange b).obj S) :=
    (characterLattice.baseChangeEquiv b S hS).toIntLinearEquiv
  let F := e.toLinearMap.comp (q.comp C.L.weight.symm.toLinearMap)
  obtain ⟨a, ha, he⟩ := exists_embedding (A := (CommGroupScheme.baseChange b).obj S)
    (hS.baseChange b) C.p.toSplitPinning.isSplitTorus F
    (e.surjective.comp (hq.comp C.L.weight.symm.surjective))
  refine ⟨a, ha, fun χ => ?_⟩
  rw [he]
  change e (q (C.L.weight.symm (C.L.weight χ))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

end Langlands.Endoscopy.Weighted.Facet.InvariantTorus
