import Langlands.Ngo.RelativeLieTwist
import Langlands.Ngo.EtaleTwistMapProof
import Langlands.Ngo.ToralTwistDilation

/-! # Descent of a characteristic morphism and its section -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme.Lie
universe u v

namespace Langlands.Ngo

variable {S : Scheme.{u}} {D : Type v} [Group D] {ρ : EtaleRightTorsor S D}
  {Y Z : Over S} {b : D →* Aut Y} {c : D →* Aut Z}

namespace TwistedSpace

/-- The two maps with their specified values in every frame. -/
structure SectionPair (B : TwistedSpace ρ b) (C : TwistedSpace ρ c)
    (χ : Y ⟶ Z) (ε : Z ⟶ Y) where
  characteristic : B.bundle ⟶ C.bundle
  sectionMap : C.bundle ⟶ B.bundle
  characteristic_chart : B.IsTwistOf C χ characteristic
  section_chart : C.IsTwistOf B ε sectionMap

namespace SectionPair

variable {B : TwistedSpace ρ b} {C : TwistedSpace ρ c}
  {χ : Y ⟶ Z} {ε : Z ⟶ Y} (P : SectionPair B C χ ε)

instance : Subsingleton (SectionPair B C χ ε) where
  allEq P Q := by
    have hχ := IsTwistOf.unique P.characteristic_chart Q.characteristic_chart
    have hε := IsTwistOf.unique P.section_chart Q.section_chart
    cases P
    cases Q
    congr

def descend (B : TwistedSpace ρ b) (C : TwistedSpace ρ c)
    (χ : Y ⟶ Z) (ε : Z ⟶ Y)
    (hχ : ∀ d, (b d).asIso.hom ≫ χ = χ ≫ (c d).asIso.hom)
    (hε : ∀ d, (c d).asIso.hom ≫ ε = ε ≫ (b d).asIso.hom) : SectionPair B C χ ε where
  characteristic := (twistMap B C χ hχ).exists.choose
  sectionMap := (twistMap C B ε hε).exists.choose
  characteristic_chart := (twistMap B C χ hχ).exists.choose_spec
  section_chart := (twistMap C B ε hε).exists.choose_spec

theorem section_comp (h : ε ≫ χ = 𝟙 _) : P.sectionMap ≫ P.characteristic = 𝟙 _ := by
  have hh : C.IsTwistOf C (ε ≫ χ) (P.sectionMap ≫ P.characteristic) :=
    IsTwistOf.comp P.section_chart P.characteristic_chart
  rw [h] at hh
  exact IsTwistOf.unique hh (IsTwistOf.id C)

theorem surjective (h : ε ≫ χ = 𝟙 _) (T : Over S) :
    Function.Surjective (fun x : T ⟶ B.bundle => x ≫ P.characteristic) :=
  fun x => ⟨x ≫ P.sectionMap, by simp only [Category.assoc, P.section_comp h, Category.comp_id]⟩

theorem fixed_iff {T : Over S} (s : ρ.F.obj (op T)) (x : T ⟶ Y) :
    (B.chart s x ≫ P.characteristic) ≫ P.sectionMap = B.chart s x ↔ (x ≫ χ) ≫ ε = x := by
  rw [P.characteristic_chart, P.section_chart, (B.chart s).injective.eq_iff]

/-- A point belongs to the section exactly when its coordinate does. -/
theorem image_iff (h : ε ≫ χ = 𝟙 _) {T : Over S} (s : ρ.F.obj (op T)) (x : T ⟶ Y) :
    (∃ y : T ⟶ C.bundle, y ≫ P.sectionMap = B.chart s x) ↔
      ∃ z : T ⟶ Z, z ≫ ε = x := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨x ≫ χ, (P.fixed_iff s x).mp ?_⟩
    rw [← hy, Category.assoc y P.sectionMap, P.section_comp h, Category.comp_id]
  · rintro ⟨z, rfl⟩
    exact ⟨C.chart s z, P.section_chart s z⟩

/-- The same chart laws after any base change. -/
def pullback {U : Scheme.{u}} (f : U ⟶ S) :
    SectionPair (B.pullback f) (C.pullback f) ((Over.pullback f).map χ) ((Over.pullback f).map ε) where
  characteristic := (Over.pullback f).map P.characteristic
  sectionMap := (Over.pullback f).map P.sectionMap
  characteristic_chart := IsTwistOf.pullback P.characteristic_chart f
  section_chart := IsTwistOf.pullback P.section_chart f

end SectionPair
end TwistedSpace

namespace TwistedGroup

variable {G : GroupScheme S} {a : D →* Aut G} (B : TwistedGroup ρ a)
  (V : RelativeVector G) (W : RelativeVector B.bundle) {C : TwistedSpace ρ c}
  {χ : V.X ⟶ Z} {q : W.X ⟶ C.bundle}

/-- The descended characteristic map is invariant under the actual adjoint action. -/
theorem adjoint_invariant (hq : (B.lieTwist V W).IsTwistOf C χ q)
    (hχ : ∀ {T : Over S} (g : T ⟶ G.X) (x : T ⟶ V.X), V.adjointAction.act g x ≫ χ = x ≫ χ)
    {T : Over S} (g : T ⟶ B.bundle.X) (x : T ⟶ W.X) :
    W.adjointAction.act g x ≫ q = x ≫ q := by
  apply ρ.hom_ext
  intro U f s
  rw [← Category.assoc, W.adjointAction.naturality, ← Category.assoc]
  obtain ⟨g', hg⟩ := (B.chart s).surjective (f ≫ g)
  obtain ⟨x', hx⟩ := (B.lieChart V W s).surjective (f ≫ x)
  rw [← hg, ← hx, ← B.lieChart_adjoint]
  exact (hq s _).trans ((congrArg (C.chart s) (hχ g' x')).trans (hq s x').symm)

end TwistedGroup
end Langlands.Ngo
