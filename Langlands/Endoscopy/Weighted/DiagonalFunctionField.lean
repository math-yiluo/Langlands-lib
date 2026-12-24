import Langlands.Endoscopy.Weighted.DiagonalQuotient

/-! # The Galois extension of function fields of the diagonal cover -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagonalPencil

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

universe u
variable {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K] [Finite K]
    {n : ℕ} [NeZero n] (P : DiagonalPencil k K n) (s : Bool)
    (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Algebra (P.deckFixed s) F] [Algebra (P.rationalPatch s) E]
    [IsFractionRing (P.deckFixed s) F] [IsFractionRing (P.rationalPatch s) E]
    [IsScalarTower (P.deckFixed s) F E]

local notation "G" => (rootsOfUnity n K)
local notation "A" => (P.deckFixed s)
local notation "B" => (P.rationalPatch s)

theorem deck_isGaloisGroup :
    letI := IsFractionRing.mulSemiringAction G B E
    IsGaloisGroup G F E :=
  letI := IsFractionRing.mulSemiringAction G B E
  IsGaloisGroup.to_isFractionRing G A B F E

include P s in
theorem deck_isGalois : IsGalois F E := by
  let := IsFractionRing.mulSemiringAction G B E
  have := P.deck_isGaloisGroup s F E
  exact IsGaloisGroup.isGalois G F E

include P s in
theorem deck_finiteDimensional : FiniteDimensional F E := by
  let := IsFractionRing.mulSemiringAction G B E
  have := P.deck_isGaloisGroup s F E
  exact IsGaloisGroup.finiteDimensional G F E

include P s in
theorem deck_finrank : Module.finrank F E = n := by
  let := IsFractionRing.mulSemiringAction G B E
  have := P.deck_isGaloisGroup s F E
  rw [← IsGaloisGroup.card_eq_finrank G F E, P.primitive.card_rootsOfUnity]

/-- Identify the roots of unity with the automorphisms of the function field
over the function field of the quotient. -/
def deckEquiv : rootsOfUnity n K ≃* Gal(E/F) :=
  letI := IsFractionRing.mulSemiringAction G B E
  letI := P.deck_isGaloisGroup s F E
  IsGaloisGroup.mulEquivAlgEquiv G F E

@[simp] theorem deckEquiv_apply (ξ : rootsOfUnity n K) (x : P.rationalPatch s) :
    P.deckEquiv s F E ξ (algebraMap B E x) = algebraMap B E (P.rationalDeck s ξ x) := by
  let := IsFractionRing.mulSemiringAction G B E
  change ξ • (algebraMap B E x) = algebraMap B E (ξ • x)
  rw [algebraMap.smul']

variable (Ω : Type*) [Field Ω] [Algebra F Ω] [Algebra E Ω] [IsScalarTower F E Ω]

/-- Restrict to the function field of the cover and read off the deck element. -/
def deckProj : Gal(Ω/F) →* rootsOfUnity n K :=
  letI := P.deck_isGalois s F E
  (P.deckEquiv s F E).symm.toMonoidHom.comp (AlgEquiv.restrictNormalHom E)

theorem deckProj_surjective [Normal F Ω] : Function.Surjective (P.deckProj s F E Ω) := by
  have := P.deck_isGalois s F E
  exact (P.deckEquiv s F E).symm.surjective.comp (AlgEquiv.restrictNormalHom_surjective Ω)

theorem deckProj_apply (σ : Gal(Ω/F)) (y : E) :
    σ (algebraMap E Ω y) =
      algebraMap E Ω (P.deckEquiv s F E (P.deckProj s F E Ω σ) y) := by
  have := P.deck_isGalois s F E
  change _ = algebraMap E Ω (P.deckEquiv s F E
    ((P.deckEquiv s F E).symm (σ.restrictNormal E)) y)
  rw [MulEquiv.apply_symm_apply, AlgEquiv.restrictNormal_commutes]

theorem deckProj_on_chart [Algebra (P.rationalPatch s) Ω] [IsScalarTower (P.rationalPatch s) E Ω]
    (σ : Gal(Ω/F)) (x : P.rationalPatch s) :
    σ (algebraMap B Ω x) = algebraMap B Ω (P.rationalDeck s (P.deckProj s F E Ω σ) x) := by
  rw [IsScalarTower.algebraMap_apply B E Ω, deckProj_apply P s F E Ω, deckEquiv_apply,
    ← IsScalarTower.algebraMap_apply]

theorem mem_ker_deckProj (σ : Gal(Ω/F)) : σ ∈ (P.deckProj s F E Ω).ker ↔
    ∀ y : E, σ (algebraMap E Ω y) = algebraMap E Ω y := by
  rw [MonoidHom.mem_ker, ← (P.deckEquiv s F E).injective.eq_iff, map_one,
    AlgEquiv.ext_iff]
  simp only [P.deckProj_apply s F E Ω σ, AlgEquiv.one_apply, (algebraMap E Ω).injective.eq_iff]

end Langlands.Endoscopy.Weighted.DiagonalPencil
