import Langlands.Endoscopy.Nonstandard.CorootOrbitProof
import Langlands.Endoscopy.Nonstandard.CoefficientPositive

/-! # Integral coroot images in rational coinvariants relative to a Levi -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard

/-- Integral relations for the Galois-fixed center of a dual Levi. -/
def centerRelations (D : BasedDatum) {Γ : Type*} [Group Γ]
    (τ : Γ →* D.datum.Aut) (S : Set D.I) : AddSubgroup D.Y :=
  (Submodule.span ℤ {z | ∃ (g : Γ) (y : D.Y), z = y - (τ g).coweightEquiv.symm y} ⊔
    Submodule.span ℤ (D.datum.coroot '' S)).toAddSubgroup

theorem centerRelations_mono (D : BasedDatum) {Γ : Type*} [Group Γ] (τ : Γ →* D.datum.Aut) :
    Monotone (centerRelations D τ) := by
    intro S T h x hx
    let R := Submodule.span ℤ {z | ∃ (g : Γ) (y : D.Y), z = y - (τ g).coweightEquiv.symm y}
    have hST : R ⊔ Submodule.span ℤ (D.datum.coroot '' S) ≤
        R ⊔ Submodule.span ℤ (D.datum.coroot '' T) :=
      sup_le_sup le_rfl (Submodule.span_mono (Set.image_mono h))
    exact hST hx

/-- A permutation basis of one Levi coroot lattice with a subfamily for a smaller Levi.
The finite indexing set may be chosen separately for each inclusion. -/
structure AdaptedCoroots (D : BasedDatum) {Γ : Type*} [Group Γ] (τ : Γ →* D.datum.Aut)
    (M H : Set D.I) {J : Type} (σ : Γ →* Equiv.Perm J) (U : Set J) where
  vec : J → D.Y
  independent : LinearIndependent ℤ vec
  full : Submodule.span ℤ (Set.range vec) = Submodule.span ℤ (D.datum.coroot '' H)
  base : Submodule.span ℤ (vec '' U) = Submodule.span ℤ (D.datum.coroot '' M)
  equivariant : ∀ g j, (τ g).coweightEquiv.symm (vec j) = vec (σ g j)

variable {A B : BasedDatum} {ψ : Isogeny A B} {Γ : Type*} [Group Γ] [Finite Γ]
  {ρ : CommonAction ψ Γ}

/-- Matched bases for one paired inclusion. The scale is constant along orbits. -/
structure PairedCoroots (M H : LeviPair ρ) where
  J : Type
  [finite : Fintype J]
  σ : Γ →* Equiv.Perm J
  U : Set J
  stable : ∀ g, σ g '' U = U
  first : AdaptedCoroots A ρ.first M.first H.first σ U
  second : AdaptedCoroots B ρ.second M.second H.second σ U
  scale : J → ℚ
  positive : ∀ j, 0 < scale j
  invariant : ∀ g j, scale (σ g j) = scale j
  push : ∀ j, ψ.push (ratMap A.Y (first.vec j)) = scale j • ratMap B.Y (second.vec j)

attribute [instance] PairedCoroots.finite

/-- Project via the given rational isogeny to the common relative coinvariants. -/
def firstProjection (M : LeviPair ρ) : A.Y →+ (B.YQ ⧸ M.relations) :=
  M.relations.mkQ.toAddMonoidHom.comp
    (ψ.push.toLinearMap.toAddMonoidHom.comp (ratMap A.Y).toAddMonoidHom)

/-- Projection on the second side uses the same rational quotient. -/
def secondProjection (M : LeviPair ρ) : B.Y →+ (B.YQ ⧸ M.relations) :=
  M.relations.mkQ.toAddMonoidHom.comp (ratMap B.Y).toAddMonoidHom

/-- The scalar from the initial Levi to an intermediate Levi. -/
def pairedScalar (M H : LeviPair ρ) : ℚ :=
  ρ.index H.first H.second / ρ.index M.first M.second

theorem pairedScalar_full (M H : LeviPair ρ) (ha : H.first = Set.univ) (hb : H.second = Set.univ) :
    pairedScalar M H = ρ.coefficient M := by
  rw [pairedScalar, ha, hb, CommonAction.coefficient]

/-- The kernel on the integral relations is exactly the initial relation lattice,
and the relative index of their images computes the fixed-lattice scalar. -/
def CorootImagesStatement {A B : BasedDatum} {ψ : Isogeny A B} {Γ : Type*} [Group Γ] [Finite Γ]
    {ρ : CommonAction ψ Γ} (M H : LeviPair ρ) : Prop :=
  Nonempty (PairedCoroots M H) →
  let S₁ := centerRelations A ρ.first H.first
  let S₂ := centerRelations B ρ.second H.second
  let R₁ := S₁.map (firstProjection M)
  let R₂ := S₂.map (secondProjection M)
  (firstProjection M).ker ⊓ S₁ = centerRelations A ρ.first M.first ∧
  (secondProjection M).ker ⊓ S₂ = centerRelations B ρ.second M.second ∧
  R₂.Commensurable R₁ ∧ relativeIndex R₂ R₁ = pairedScalar M H

end Langlands.Endoscopy.Weighted
