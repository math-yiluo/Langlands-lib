import Langlands.Endoscopy.GeometricTransfer.KEnclosingAction
import Langlands.Endoscopy.GeometricTransfer.KGeometricLift
import Langlands.HarmonicAnalysis.CharacterSeparation

/-! # Integral image of the twisting difference on the enclosing torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Multiplicative
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Langlands.Endoscopy.GeometricTransfer
open SimultaneousTransfer RealPhase
local notation "L" => AlgebraicClosure ℝ
local notation "B" => CommAlgCat.of ℝ (AlgebraicClosure ℝ)

namespace RealPhase

private theorem mem_of_annihilator {A : Type} [CommGroup A] (S : Subgroup A) (x : A)
    (h : ∀ v : A →* ℂˣ, (∀ s ∈ S, v s = 1) → v x = 1) : x ∈ S := by
  by_contra hx
  let : TopologicalSpace (A ⧸ S) := ⊥
  let : DiscreteTopology (A ⧸ S) := ⟨rfl⟩
  have hne : QuotientGroup.mk' S x ≠ 1 := fun e => hx ((QuotientGroup.eq_one_iff x).mp e)
  obtain ⟨χ, hχ⟩ := HarmonicAnalysis.CharacterSeparation.exists_discrete_character _ hne
  apply hχ
  refine h (χ.toMonoidHom.comp (QuotientGroup.mk' S)) ?_
  intro s hs
  have hq : QuotientGroup.mk' S s = 1 := (QuotientGroup.eq_one_iff s).mpr hs
  rw [MonoidHom.comp_apply, hq, map_one]

namespace Presentation
variable {A M U : Type} [CommGroup A] [MulDistribMulAction (L ≃ₐ[ℝ] L) A]
  [CommGroup M] [CommGroup U] {D : Coordinates conjugation A U} (P : Presentation D M)

/-- An equivariant integral surjection from the presenting lattice to the relations. -/
structure Difference (P : Presentation D M) where
  q : M →* P.r.ker
  onto : Function.Surjective q
  equivariant : ∀ m, q (P.source.τ m) = P.relations.τ (q m)

theorem range_difference (a : M →* M)
    (h : ∀ v : M →* ℂˣ, v.comp a = v ↔ ∃ z, P.inclusion.incl z = v) :
    (MonoidHom.id M / a).range = P.r.ker := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    apply MonoidHom.mem_ker.mpr
    have hs : P.r (a x) = P.r x := by
      suffices hz : ∀ v : U →* ℂˣ, v (P.r (a x) / P.r x) = 1 by
        apply div_eq_one.mp
        exact (show P.r (a x) / P.r x ∈ (⊥ : Subgroup U) from
          mem_of_annihilator ⊥ _ fun v _ => hz v)
      intro v
      obtain ⟨z, rfl⟩ := D.eval.surjective v
      rw [map_div, div_eq_one]
      exact DFunLike.congr_fun ((h _).mpr ⟨z, rfl⟩) x
    change P.r (x / a x) = 1
    rw [map_div, div_eq_one, hs]
  · intro x hx
    apply mem_of_annihilator
    intro v hv
    have ha : v.comp a = v := by
      apply MonoidHom.ext
      intro y
      have he : v (y / a y) = 1 := hv _ ⟨y, rfl⟩
      rw [map_div, div_eq_one] at he
      exact he.symm
    obtain ⟨z, rfl⟩ := (h v).mp ha
    change D.eval z (P.r x) = 1
    rw [MonoidHom.mem_ker.mp hx, map_one]

end Presentation
end RealPhase

namespace KFrame
variable {K : MW.KSpace} {p : K.points} (m : RegularModel (K.θ p.1) p.2)
  (hθ : FiniteGeometricOuterOrder (K.θ p.1)) (E : m.EnclosingTorus)
  (R : EnclosingAction.Restriction m E)
local notation "P" => (enclosingPresentation m hθ E)
private local instance : LocallyOfFiniteType m.full.X.hom := inferInstanceAs (LocallyOfFiniteType m.Z.X.hom)
private local instance : IsAffineHom m.full.X.hom := m.affine

theorem fixed_iff (v : moduleOf E.T →* ℂˣ) :
    v.comp (restrict ℝ L R.act.hom) = v ↔ ∃ z, (P).inclusion.incl z = v := by
  obtain ⟨u, rfl⟩ := (torusCoordinates E.maximal.1).surjective v
  have h := EnclosingAction.fixed m E R
  have hmap : (torusCoordinates E.maximal.1 u).comp (restrict ℝ L R.act.hom) =
      torusCoordinates E.maximal.1 (u ≫ R.act.hom.hom.hom) :=
    torusCoordinates_map E.maximal.1 (Additive.ofMul R.act.hom) E.maximal.1 u
  rw [hmap, (torusCoordinates E.maximal.1).injective.eq_iff]
  have hu (z : affinePoints m.full.toGrp B) :
      (P).inclusion.incl z = torusCoordinates E.maximal.1
        (z ≫ (CommGroupScheme.groupHom E.j).hom.hom) :=
    (torusCoordinates_inclusion (full_multiplicative m hθ) E.j E.maximal.1 (enclosing_closed m E) z).symm
  simp only [hu, (torusCoordinates E.maximal.1).injective.eq_iff]
  rw [← mem_endomorphismFixedSubgroup, ← h.2, SubgroupFunctor.mem_range]

theorem difference_range : (MonoidHom.id _ / restrict ℝ L R.act.hom).range = (P).r.ker :=
  (P).range_difference _ (fixed_iff m hθ E R)

/-- Pullback by `1 − θ`, with codomain the characters of the quotient by the full centralizer. -/
def enclosingDifference : (P).Difference where
  q := (MonoidHom.id _ / restrict ℝ L R.act.hom).codRestrict (P).r.ker fun x =>
    (difference_range m hθ E R).le ⟨x, rfl⟩
  onto y := by
    obtain ⟨x, hx⟩ := (difference_range m hθ E R).ge y.property
    exact ⟨x, Subtype.ext hx⟩
  equivariant x := by
    apply Subtype.ext
    change (P).source.τ x / restrict ℝ L R.act.hom ((P).source.τ x) =
      (P).source.τ (x / restrict ℝ L R.act.hom x)
    rw [map_div]
    exact congrArg ((P).source.τ x / ·) (congrArg ofAdd
      (rationalCharacters.characterRestrict_galoisRepresentation ℝ L R.act.hom conjugation⁻¹ x.toAdd))

end KFrame
end Langlands.Endoscopy.GeometricTransfer
