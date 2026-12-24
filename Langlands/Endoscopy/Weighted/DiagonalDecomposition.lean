import Langlands.Endoscopy.Weighted.DiagonalLocalDeck
import Langlands.Galois.RestrictedRamification.PlaceEmbeddings

/-! # Decomposition homomorphisms for the marked expansions -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagonalTwist
open Langlands.Galois

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

universe u
variable {D : Type u} [Field D] [ValuativeRel D] [TopologicalSpace D]
    [IsNonarchimedeanLocalField D] {Γ : Type*} [Group Γ] [Finite Γ]
    {π : UnramifiedQuotient D Γ} {k K : Type u} [Field k] [Finite k] [Field K]
    [Algebra k K] [Finite K] [Algebra k (SeparableClosure D)]
    {n : ℕ} [NeZero n] (T : DiagonalTwist π k K n) (s : Bool)
    (F E : Type*) [Field F] [Field E]
    [Algebra (T.P.deckFixed s) F] [IsFractionRing (T.P.deckFixed s) F]
    [Algebra (T.P.rationalPatch s) E] [IsFractionRing (T.P.rationalPatch s) E]

local notation "Ω" => SeparableClosure D

/-- The marked embedding of the quotient field into the given local field. -/
def localBase : F →+* D := T.E.baseEmbed.comp (T.P.markedLaurent s F)

/-- The corresponding embedding of the cover field into the local separable closure. -/
def localCover : E →+* Ω := T.E.laurentEmbed.comp ((T.P.markedPoint s).laurent E)

theorem localCover_apply (x : T.P.rationalPatch s) :
    T.localCover s E (algebraMap (T.P.rationalPatch s) E x) = T.localChart s x := by
  rw [localCover, RingHom.comp_apply, DiagonalPencil.FibrePoint.laurent_apply,
    T.E.laurentEmbed_apply]
  rfl

variable [Algebra F E] [IsScalarTower (T.P.deckFixed s) F E]

theorem localCover_commutes (x : F) :
    T.localCover s E (algebraMap F E x) = algebraMap D Ω (T.localBase s F x) := by
  rw [localBase, localCover, RingHom.comp_apply, RingHom.comp_apply, T.E.map_baseEmbed,
    T.P.map_markedLaurent s F E]

theorem localCover_action (τ : Gal(Ω/D)) (x : E) :
    τ (T.localCover s E x) =
      T.localCover s E (T.P.deckEquiv s F E (T.localDeck s τ) x) := by
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := T.P.rationalPatch s) x
  simp only [map_div₀, T.P.deckEquiv_apply, T.localCover_apply, T.localDeck_spec]

variable (L : Type*) [Field L] [Algebra F L] [Algebra E L] [IsScalarTower F E L]
    [IsGalois F L]

/-- Extend the specified embedding of the cover field along a Galois extension
of the quotient field containing the cover. -/
def localExtension : L →+* Ω :=
  letI := (T.localCover s E).toAlgebra
  haveI : Algebra.IsSeparable E L := Algebra.isSeparable_tower_top_of_isSeparable F E L
  (IsSepClosed.lift : L →ₐ[E] Ω).toRingHom

omit [IsScalarTower (T.P.deckFixed s) F E] [IsFractionRing (T.P.deckFixed s) F]
    [Algebra (T.P.deckFixed s) F] in
theorem localExtension_apply (x : E) :
    T.localExtension s F E L (algebraMap E L x) = T.localCover s E x := by
  let := (T.localCover s E).toAlgebra
  have : Algebra.IsSeparable E L := Algebra.isSeparable_tower_top_of_isSeparable F E L
  exact (IsSepClosed.lift : L →ₐ[E] Ω).commutes x

theorem localExtension_commutes (x : F) :
    T.localExtension s F E L (algebraMap F L x) = algebraMap D Ω (T.localBase s F x) := by
  rw [IsScalarTower.algebraMap_apply F E L, T.localExtension_apply, T.localCover_commutes]

/-- Restrict local automorphisms along the chosen extension of the marked branch. -/
def localRestriction : Gal(Ω/D) →ₜ* Gal(L/F) :=
  letI := (T.localBase s F).toAlgebra
  letI := ((algebraMap D Ω).comp (T.localBase s F)).toAlgebra
  haveI : IsScalarTower F D Ω := IsScalarTower.of_algebraMap_eq' rfl
  decompositionHom D (show L →ₐ[F] Ω from
    { T.localExtension s F E L with commutes' := T.localExtension_commutes s F E L })

theorem localRestriction_apply (τ : Gal(Ω/D)) (x : L) :
    T.localExtension s F E L (T.localRestriction s F E L τ x) =
      τ (T.localExtension s F E L x) := by
  let := (T.localBase s F).toAlgebra
  let := ((algebraMap D Ω).comp (T.localBase s F)).toAlgebra
  have : IsScalarTower F D Ω := IsScalarTower.of_algebraMap_eq' rfl
  exact decompositionHom_apply (show L →ₐ[F] Ω from
    { T.localExtension s F E L with commutes' := T.localExtension_commutes s F E L }) τ x

theorem deckProj_localRestriction (τ : Gal(Ω/D)) :
    T.P.deckProj s F E L (T.localRestriction s F E L τ) = T.localDeck s τ := by
  apply (T.P.deckEquiv s F E).injective
  apply AlgEquiv.ext
  intro x
  apply (T.localCover s E).injective
  have he := T.localRestriction_apply s F E L τ (algebraMap E L x)
  rw [T.P.deckProj_apply s F E L, T.localExtension_apply, T.localExtension_apply,
    T.localCover_action s F E] at he
  exact he

theorem comp_deckProj_localRestriction :
    (T.d.comp (T.P.deckProj s F E L)).comp (T.localRestriction s F E L).toMonoidHom =
      if s then π.proj else 1 := by
  rw [← T.comp_localDeck s]
  apply MonoidHom.ext
  intro τ
  exact congrArg T.d (T.deckProj_localRestriction s F E L τ)

theorem comp_deckProj_localRestriction_other {t : Bool} (h : t ≠ s) :
    letI := (T.P.otherChart h E).toAlgebra
    letI := (T.P.otherBase h F E).toAlgebra
    letI := T.P.otherChart_fraction h E
    letI := T.P.otherBase_fraction h F E
    letI := T.P.otherBase_tower h F E
    (T.d.comp (T.P.deckProj s F E L)).comp (T.localRestriction t F E L).toMonoidHom =
      if t then π.proj else 1 := by
  let := (T.P.otherChart h E).toAlgebra
  let := (T.P.otherBase h F E).toAlgebra
  have := T.P.otherChart_fraction h E
  have := T.P.otherBase_fraction h F E
  have := T.P.otherBase_tower h F E
  rw [← T.P.deckProj_other h F E L]
  exact T.comp_deckProj_localRestriction t F E L

end Langlands.Endoscopy.Weighted.DiagonalTwist
