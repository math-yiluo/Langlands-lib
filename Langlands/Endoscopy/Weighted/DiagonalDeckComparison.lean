import Langlands.Endoscopy.Weighted.DiagonalOtherBase

/-! # Independence of the deck projection from the chart -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagonalPencil

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

universe u
variable {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K] [Finite K]
    {n : ℕ} [NeZero n] (P : DiagonalPencil k K n) {s r : Bool} (h : s ≠ r)
    (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Algebra (P.deckFixed r) F] [Algebra (P.rationalPatch r) E]
    [IsFractionRing (P.deckFixed r) F] [IsFractionRing (P.rationalPatch r) E]
    [IsScalarTower (P.deckFixed r) F E]

theorem deckEquiv_otherChart (ξ : rootsOfUnity n K) (x : P.rationalPatch s) :
    P.deckEquiv r F E ξ (P.otherChart h E x) =
      P.otherChart h E (P.rationalDeck s ξ x) := by
  obtain ⟨m, y, hg, _⟩ := (P.eventually_glues h x 0).exists
  have he := congrArg (P.deckEquiv r F E ξ) ((P.glues_iff_otherChart h E _ _ _).mp hg)
  rw [map_mul, map_pow, P.deckEquiv_apply, P.deckEquiv_apply, P.rationalDeck_parameter,
    (P.glues_iff_otherChart h E _ _ _).mp (hg.deck ξ)] at he
  exact mul_right_cancel₀ (pow_ne_zero m (P.parameter_image_ne_zero E)) he.symm

theorem deckEquiv_other :
    letI := (P.otherChart h E).toAlgebra
    letI := (P.otherBase h F E).toAlgebra
    letI := P.otherChart_fraction h E
    letI := P.otherBase_fraction h F E
    letI := P.otherBase_tower h F E
    P.deckEquiv s F E = P.deckEquiv r F E := by
  let := (P.otherChart h E).toAlgebra
  let := (P.otherBase h F E).toAlgebra
  have := P.otherChart_fraction h E
  have := P.otherBase_fraction h F E
  have := P.otherBase_tower h F E
  have he (ξ : rootsOfUnity n K) (x : P.rationalPatch s) :
      P.deckEquiv s F E ξ (algebraMap (P.rationalPatch s) E x) =
        P.deckEquiv r F E ξ (algebraMap (P.rationalPatch s) E x) := by
    rw [P.deckEquiv_apply]
    exact (P.deckEquiv_otherChart h F E ξ x).symm
  apply MulEquiv.ext
  intro ξ
  apply AlgEquiv.ext
  intro z
  obtain ⟨x, y, _, rfl⟩ := IsFractionRing.div_surjective (A := P.rationalPatch s) z
  rw [map_div₀, map_div₀, he, he]

variable (Ω : Type*) [Field Ω] [Algebra F Ω] [Algebra E Ω] [IsScalarTower F E Ω]

theorem deckProj_on_otherChart (σ : Gal(Ω/F)) (x : P.rationalPatch s) :
    σ (algebraMap E Ω (P.otherChart h E x)) =
      algebraMap E Ω (P.otherChart h E (P.rationalDeck s (P.deckProj r F E Ω σ) x)) := by
  rw [P.deckProj_apply r F E Ω, P.deckEquiv_otherChart]

/-- Compute the projection on the opposite chart, keeping the original
algebra structures on the two fields as input. -/
def otherDeckProj : Gal(Ω/F) →* rootsOfUnity n K :=
    letI := (P.otherChart h E).toAlgebra
    letI := (P.otherBase h F E).toAlgebra
    letI := P.otherChart_fraction h E
    letI := P.otherBase_fraction h F E
    letI := P.otherBase_tower h F E
  P.deckProj s F E Ω

theorem otherDeckProj_eq : P.otherDeckProj h F E Ω = P.deckProj r F E Ω := by
  let := (P.otherChart h E).toAlgebra
  let := (P.otherBase h F E).toAlgebra
  have := P.otherChart_fraction h E
  have := P.otherBase_fraction h F E
  have := P.otherBase_tower h F E
  apply MonoidHom.ext
  intro σ
  apply (P.deckEquiv r F E).injective
  apply AlgEquiv.ext
  intro z
  apply (algebraMap E Ω).injective
  have he := P.deckProj_apply s F E Ω σ z
  rw [P.deckEquiv_other h F E] at he
  exact he.symm.trans (P.deckProj_apply r F E Ω σ z)

theorem deckProj_other :
    letI := (P.otherChart h E).toAlgebra
    letI := (P.otherBase h F E).toAlgebra
    letI := P.otherChart_fraction h E
    letI := P.otherBase_fraction h F E
    letI := P.otherBase_tower h F E
    P.deckProj s F E Ω = P.deckProj r F E Ω :=
  P.otherDeckProj_eq h F E Ω

end Langlands.Endoscopy.Weighted.DiagonalPencil
