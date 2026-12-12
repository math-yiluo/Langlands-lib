import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleLowerStarDeligne
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.GaloisCoverTrace

/-!
# The derived Galois action as a unit transport

For a finite étale surjective `g : Y ⟶ X` of separated `k`-schemes of finite type with a Galois
action `ρ` of a finite group `Γ` over `X`, the package's derived Galois action
`AlgebraicGeometry.ProEtale.CondensedRing.derivedGaloisAction` restricts to bounded constructible
`ℚ̄_ℓ`-complexes (`boundedConstructibleGaloisAction`). This module states that the action of
`a : Γ` is the pullback along `ρ a`: the unit transport
`g_* g^* ⟶ g_* s_* s^* g^* ≅ (s ≫ g)_* (s ≫ g)^* = g_* g^*` along `s = ρ a`
(`boundedConstructibleUnitTransport`).
-/

universe u

set_option autoImplicit false

namespace Langlands.Geometry.LambdaAdicRealization

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open _root_.AlgebraicGeometry.ProEtale.CondensedRing

section OverEnd

variable {k : Type u} [Field k] {X Y : Over (Spec (.of k))}

/-- An endomorphism `s` of the scheme `Y.left` over `X.left`, for `g : Y ⟶ X`, as an endomorphism
of `Y` over `k`. -/
noncomputable def overEndOfComp (g : Y ⟶ X) (s : Y.left ⟶ Y.left) (hs : s ≫ g.left = g.left) : Y ⟶ Y :=
  Over.homMk s (by rw [← Over.w g, reassoc_of% hs])

@[simp]
theorem overEndOfComp_left (g : Y ⟶ X) (s : Y.left ⟶ Y.left) (hs : s ≫ g.left = g.left) :
    (overEndOfComp g s hs).left = s :=
  rfl

theorem overEndOfComp_comp (g : Y ⟶ X) (s : Y.left ⟶ Y.left) (hs : s ≫ g.left = g.left) :
    overEndOfComp g s hs ≫ g = g := by
  ext1
  exact hs

end OverEnd

section Definitions

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)]

variable {X Y : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  [IsSeparated X.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

/-- **The derived Galois action on bounded constructible complexes**: the restriction of the
package's `derivedGaloisAction` of `a : Γ` on `Lg^* ⋙ Rg_*` to bounded constructible
`ℚ̄_ℓ`-complexes. -/
noncomputable def boundedConstructibleGaloisAction (g : Y ⟶ X) [IsFinite g.left] [Etale g.left]
    [Surjective g.left] {Γ : Type u} [Group Γ] [Fintype Γ] {ρ : Γ → (Y.left ⟶ Y.left)}
    (hρ : ∀ i, ρ i ≫ g.left = g.left) (a : Γ) :
    boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ g ⋙
        boundedConstructibleLowerStar ℓ g ⟶
      boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ g ⋙
        boundedConstructibleLowerStar ℓ g where
  app M := ObjectProperty.homMk
    ((derivedGaloisAction (Profinite.padicAlgClRingObj ℓ) g.left hρ a).app M.obj)
  naturality M N f := by
    ext1
    exact (derivedGaloisAction (Profinite.padicAlgClRingObj ℓ) g.left hρ a).naturality f.hom

/-- The restricted Galois action is the derived Galois action on the underlying complexes. -/
theorem boundedConstructibleGaloisAction_app_hom (g : Y ⟶ X) [IsFinite g.left] [Etale g.left]
    [Surjective g.left] {Γ : Type u} [Group Γ] [Fintype Γ] {ρ : Γ → (Y.left ⟶ Y.left)}
    (hρ : ∀ i, ρ i ≫ g.left = g.left) (a : Γ)
    (M : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) :
    ((boundedConstructibleGaloisAction ℓ g hρ a).app M).hom =
      (derivedGaloisAction (Profinite.padicAlgClRingObj ℓ) g.left hρ a).app M.obj :=
  rfl

/-- **The unit transport along `s`** on bounded constructible complexes, for `s ≫ g = h`: the unit
of `Ls^* ⊣ Rs_*` followed by the composition isomorphisms,
`Rg_* Lg^* ⟶ Rg_* Rs_* Ls^* Lg^* ≅ R(s ≫ g)_* L(s ≫ g)^* = Rh_* Lh^*`. -/
noncomputable def boundedConstructibleUnitTransport {Z : Over (Spec (.of k))}
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom] (g : Y ⟶ X) (s : Z ⟶ Y)
    {h : Z ⟶ X} (hs : s ≫ g = h) :
    boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ g ⋙
        boundedConstructibleLowerStar ℓ g ⟶
      boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ h ⋙
        boundedConstructibleLowerStar ℓ h :=
  Functor.whiskerLeft (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ g)
      (Functor.whiskerRight (boundedConstructibleUpperStarLowerStarAdjunction ℓ s).unit
        (boundedConstructibleLowerStar ℓ g)) ≫
    Functor.whiskerLeft (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ g ⋙
        boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ s)
      (boundedConstructibleLowerStarComp ℓ s g).hom ≫
    Functor.whiskerRight (boundedConstructibleUpperStarComp (Profinite.padicAlgClRingObj ℓ) ℓ s g).inv
      (boundedConstructibleLowerStar ℓ (s ≫ g)) ≫
    eqToHom (by rw [hs])

end Definitions

/-- **The derived Galois action of `a` is the unit transport along `ρ a`**, on bounded
constructible `ℚ̄_ℓ`-complexes, for a finite étale Galois covering `g` over a field whose
characteristic is a prime different from `ℓ`. -/
def GaloisActionUnitTransport (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ {k : Type u} [Field k] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
    {X Y : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    (g : Y ⟶ X) [IsFinite g.left] [Etale g.left] [Surjective g.left]
    {Γ : Type u} [Group Γ] [Fintype Γ] (ρ : Γ → (Y.left ⟶ Y.left))
    (hρ : ∀ i, ρ i ≫ g.left = g.left) (_hmul : ∀ a b, ρ a ≫ ρ b = ρ (a * b))
    (_hgal : ProEtale.IsGaloisAction g.left ρ) (a : Γ),
    boundedConstructibleGaloisAction ℓ g hρ a =
      boundedConstructibleUnitTransport ℓ g (overEndOfComp g (ρ a) (hρ a))
        (overEndOfComp_comp g (ρ a) (hρ a))

/-- `GaloisActionUnitTransport` for every prime `ℓ`. -/
def GaloisActionUnitTransportStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], GaloisActionUnitTransport.{u} ℓ

end Langlands.Geometry.LambdaAdicRealization
