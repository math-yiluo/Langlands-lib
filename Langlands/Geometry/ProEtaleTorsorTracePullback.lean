import Langlands.Geometry.LambdaAdicComparison

/-!
# Pro-étale trace followed by pullback along a finite geometric torsor

For a finite geometric étale torsor `π : Y ⟶ X` under a finite group `Γ`, this module states
that on compactly supported pro-étale cohomology the trace `proEtaleTrace` followed by the
proper pullback `proEtalePullback` along `π` is the sum over `γ ∈ Γ` of the proper pullbacks
along the deck transformations, composed with the identification `γ^* π^* ≅ π^*` coming from
`γ ≫ π = π`.
-/

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Geometry.LambdaAdicRealization

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open _root_.AlgebraicGeometry.ProEtale.CondensedRing
open EtaleTorsorTrace Langlands.Shimura.Coefficients

section Deck

variable {Ω : Type u} [Field Ω]

/-- The deck transformation `γ` of a torsor, as an endomorphism of its total scheme over the
field. -/
noncomputable def torsorDeck (X : SeparatedFiniteType Ω) {Γ : Type u} [Group Γ]
    (Q : Action X.base.left.Etale Γ) [IsFinite Q.V.hom] (γ : Γ) :
    (torsorTotal X Q).base ⟶ (torsorTotal X Q).base :=
  Over.homMk (deck Q γ) (by
    change deck Q γ ≫ Q.V.hom ≫ X.base.hom = Q.V.hom ≫ X.base.hom
    rw [← Category.assoc, deck_comp])

theorem torsorDeck_left (X : SeparatedFiniteType Ω) {Γ : Type u} [Group Γ]
    (Q : Action X.base.left.Etale Γ) [IsFinite Q.V.hom] (γ : Γ) :
    (torsorDeck X Q γ).left = deck Q γ :=
  rfl

/-- A deck transformation followed by the torsor projection is the torsor projection. -/
theorem torsorDeck_comp_torsorProjection (X : SeparatedFiniteType Ω) {Γ : Type u} [Group Γ]
    (Q : Action X.base.left.Etale Γ) [IsFinite Q.V.hom] (γ : Γ) :
    torsorDeck X Q γ ≫ torsorProjection X Q = torsorProjection X Q := by
  ext1
  exact deck_comp Q γ

instance isIso_deck {X : Scheme.{u}} {Γ : Type u} [Group Γ] (Q : Action X.Etale Γ) (γ : Γ) :
    IsIso (deck Q γ) := by
  have : IsIso (Q.ρ γ).asHom :=
    ⟨(Q.ρ γ⁻¹).asHom, by simp [← End.mul_asHom, ← map_mul],
      by simp [← End.mul_asHom, ← map_mul]⟩
  exact inferInstanceAs (IsIso ((MorphismProperty.Over.forget _ _ _ ⋙ Over.forget _).map
    (Q.ρ γ).asHom))

instance (X : SeparatedFiniteType Ω) {Γ : Type u} [Group Γ]
    (Q : Action X.base.left.Etale Γ) [IsFinite Q.V.hom] (γ : Γ) :
    IsProper (torsorDeck X Q γ).left :=
  inferInstanceAs (IsProper (deck Q γ))

instance (X : SeparatedFiniteType Ω) {Γ : Type u} [Group Γ]
    (Q : Action X.base.left.Etale Γ) [IsFinite Q.V.hom] :
    LocallyOfFiniteType (torsorTotal X Q).base.hom :=
  (torsorTotal X Q).locallyOfFiniteType

instance (X : SeparatedFiniteType Ω) {Γ : Type u} [Group Γ]
    (Q : Action X.base.left.Etale Γ) [IsFinite Q.V.hom] :
    QuasiCompact (torsorTotal X Q).base.hom :=
  (torsorTotal X Q).quasiCompact

instance (X : SeparatedFiniteType Ω) {Γ : Type u} [Group Γ]
    (Q : Action X.base.left.Etale Γ) [IsFinite Q.V.hom] :
    IsSeparated (torsorTotal X Q).base.hom :=
  (torsorTotal X Q).isSeparated

end Deck

variable (ℓ : ℕ) [Fact ℓ.Prime]
variable (Ω : Type u) [Field Ω] [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)]

/-- On compactly supported pro-étale cohomology, the trace along a finite geometric torsor
followed by the proper pullback along its projection is the sum of the proper pullbacks along
the deck transformations, each followed by the identification `γ^* π^* M ≅ π^* M`. -/
def ProEtaleTorsorTracePullback : Prop :=
  ∀ (X : SeparatedFiniteType Ω) {Γ : Type u} [Group Γ] [Fintype Γ]
    (Q : Action X.base.left.Etale Γ) (hQ : IsFiniteGeometricTorsor X.base.left Q)
    (M : Realized ℓ X.base.left),
    letI : IsFinite Q.V.hom := hQ.2.1
    letI : Etale (torsorProjection X Q).left := Q.V.prop
    letI : IsProper (torsorProjection X Q).left := inferInstanceAs (IsProper Q.V.hom)
    proEtaleTrace ℓ (torsorProjection X Q) M ≫ proEtalePullback ℓ (torsorProjection X Q) M =
      ∑ γ : Γ, proEtalePullback ℓ (torsorDeck X Q γ)
          ((ordinaryPullback ℓ (torsorProjection X Q)).obj M) ≫
        (boundedConstructibleLowerShriek ℓ (toPoint (torsorTotal X Q).base)).map
          ((boundedConstructibleUpperStarComp (Profinite.padicAlgClRingObj ℓ) ℓ
              (torsorDeck X Q γ) (torsorProjection X Q)).inv.app M ≫
            eqToHom (by rw [torsorDeck_comp_torsorProjection]))

/-- `ProEtaleTorsorTracePullback` for every prime `ℓ` and every field whose characteristic is
a prime different from `ℓ`. -/
def ProEtaleTorsorTracePullbackStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (Ω : Type u) [Field Ω] [Fact (ringChar Ω).Prime]
    [Fact (ringChar Ω ≠ ℓ)], ProEtaleTorsorTracePullback ℓ Ω

end Langlands.Geometry.LambdaAdicRealization
