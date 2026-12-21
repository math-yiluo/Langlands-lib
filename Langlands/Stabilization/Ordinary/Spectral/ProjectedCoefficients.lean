import Langlands.Stabilization.Ordinary.Spectral.NormOneSquare
import Langlands.TraceFormula.Ordinary.ProjectedTrace

/-! # Coefficients of a projected ordinary trace -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.TraceFormula.Ordinary
open Langlands.QuotientIntegration

namespace Langlands.Stabilization.Ordinary.Spectral

universe v w u

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom]

variable (P : TraceFamily.{0,v,w} (normOneSubgroup F G))
    (s : Set (UnitaryClass.{0,v} (normOneSubgroup F G))) {Z : Subgroup (normOneSubgroup F G)}
    (Γ : Subgroup Z) (ζ : Z →* Circle) (m : Measure (normOneSubgroup F G)) [m.IsHaarMeasure]
    [MeasurableSpace (LeftQuotient Γ)] (ν : Measure (LeftQuotient Γ))
    {T : Type u} (lift : T → C_c(normOneSubgroup F G, ℂ)) (V : Set T)

/-- A character expansion of the central projection of a weighted trace family.
Only classes with nonzero coefficient need act by trace-class operators. -/
def GivesProjectedExpansion (b : UnitaryClass.{0,v} (normOneSubgroup F G) → ℂ) : Prop :=
  ∀ t ∈ V, (∀ π ∈ s, π.HasCharacter ζ → b π ≠ 0 → π.Traceable m (lift t)) ∧
    HasSum (fun π : {π // π ∈ s ∧ π.HasCharacter ζ} => b π * π.val.character m (lift t))
      (P.projected s Γ ζ m (lift t) ν)

variable [BorelSpace (LeftQuotient Γ)] [IsProbabilityMeasure ν]
    (hZ : Z ≤ Subgroup.center (normOneSubgroup F G)) (hΓ : P.TrivialOn Γ)
    (hν : ∀ g : Z, MeasurePreserving (rightTranslate Γ g) ν ν)
    (cζ : Continuous ζ) (hζ : ∀ r : Γ, ζ r = 1)
    (he : ∀ t ∈ V, P.Estimated s m (lift t))

include hZ hΓ hν cζ hζ he

theorem coefficient_givesProjectedExpansion :
    GivesProjectedExpansion P s Γ ζ m ν lift V P.coefficient := by
  intro t ht
  refine ⟨fun π hπ _ hn => ?_, ?_⟩
  · exact P.traceable s m (lift t) (he t ht) ⟨π, hπ, hn⟩
  · exact P.projected_expansion_all s Γ ζ m (lift t) ν hZ hΓ hν cζ hζ (he t ht)

/-- The projected trace determines its coefficients on the selected
central-character spectrum, assuming detection and closure of norm-one tests. -/
theorem givesProjectedExpansion_iff {d : ℕ} (hd : SmoothOfRelativeDimension d G.X.hom)
    (hdetect : NormOneDetectionStatement.{v}) (hclosed : NormOneSquareStatement)
    (D : TestCompacts F G) (mZ : Measure Z) [Measure.IsMulRightInvariant mZ]
    [MeasurableSpace (LeftQuotient Z)] {q : Measure (LeftQuotient Z)}
    (hq : IsCompatible Z m mZ q)
    (hV : ∀ f ∈ D.normOne, ∃ t ∈ V,
      CentralLift.project mZ ζ f = CentralLift.project mZ ζ (lift t))
    (b : UnitaryClass.{0,v} (normOneSubgroup F G) → ℂ) :
    GivesProjectedExpansion P s Γ ζ m ν lift V b ↔
      ∀ π ∈ s, π.HasCharacter ζ → b π = P.coefficient π := by
  let S := {π | π ∈ s ∧ π.HasCharacter ζ}
  have ha := coefficient_givesProjectedExpansion P s Γ ζ m ν lift V hZ hΓ hν cζ hζ he
  constructor
  · intro hb
    let R := {π | π ∈ S ∧ (b π ≠ 0 ∨ P.coefficient π ≠ 0)}
    have ht (i : R) (t : T) (ht : t ∈ V) : i.val.Traceable m (lift t) := by
      rcases i.property with ⟨⟨hs, hχ⟩, hn | hn⟩
      · exact (hb t ht).1 _ hs hχ hn
      · exact (ha t ht).1 _ hs hχ hn
    have hind := normOne_independentOn_of_lifts hd hdetect hclosed D m R hZ
      (fun i => i.property.1.2) mZ hq lift V hV ht
    let e : R → S := fun i => ⟨i.val, i.property.1⟩
    have hi : Function.Injective e :=
      fun _ _ h => Subtype.ext (congrArg (fun π : S => π.val) h)
    have restrict (a : UnitaryClass.{0,v} (normOneSubgroup F G) → ℂ)
        (h : GivesProjectedExpansion P s Γ ζ m ν lift V a)
        (hR : ∀ π ∈ S, a π ≠ 0 → π ∈ R) (t : T) (ht : t ∈ V) :
        HasSum (fun i : R => a i * i.val.character m (lift t)) (P.projected s Γ ζ m (lift t) ν) := by
      refine (hi.hasSum_iff (f := fun i : S => a i * i.val.character m (lift t))
        (fun i hn => ?_)).mpr (h t ht).2
      have hz : a i = 0 := by
        by_contra hne
        exact hn ⟨⟨_, hR i i.property hne⟩, rfl⟩
      rw [hz, zero_mul]
    have aR := restrict _ ha (fun _ hs hn => ⟨hs, Or.inr hn⟩)
    have bR := restrict _ hb (fun _ hs hn => ⟨hs, Or.inl hn⟩)
    have eq : (fun i : R => b i) = fun i : R => P.coefficient i :=
      coeff_eq_of_independentOn hind (fun t h => (aR t h).summable)
        (fun t h => (bR t h).summable)
        (fun t h => (bR t h).tsum_eq.trans (aR t h).tsum_eq.symm)
    intro π hπ hχ
    by_cases h : b π ≠ 0 ∨ P.coefficient π ≠ 0
    · exact congrFun eq ⟨π, ⟨hπ, hχ⟩, h⟩
    · push Not at h
      exact h.1.trans h.2.symm
  · intro h t ht
    refine ⟨fun π hπ hχ hn => (ha t ht).1 π hπ hχ ((h π hπ hχ) ▸ hn), ?_⟩
    have eq : (fun i : S => b i * i.val.character m (lift t)) =
        fun i : S => P.coefficient i * i.val.character m (lift t) :=
      funext fun i => congrArg (· * i.val.character m (lift t)) (h i i.property.1 i.property.2)
    change HasSum (fun i : S => b i * i.val.character m (lift t)) _
    rw [eq]
    exact (ha t ht).2

end Langlands.Stabilization.Ordinary.Spectral
