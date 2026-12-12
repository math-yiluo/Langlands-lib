import WeilConjectures.TraceFormula.CompactPullback
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.ProperLowerShriek
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.GaloisCoverTrace
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.UpperShriek
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleLowerStarDeligne

/-!
# The trace of a finite étale Galois covering on compactly supported cohomology

Let `g : Y ⟶ X` be a finite étale surjective morphism of separated `k`-schemes of finite type,
with a Galois action `ρ` of a finite group `Γ` on `Y` over `X`
(`AlgebraicGeometry.ProEtale.IsGaloisAction`). The package's derived Galois trace
`AlgebraicGeometry.ProEtale.CondensedRing.derivedGaloisTrace : Lg^* ⋙ Rg_* ⟶ 𝟭` on
`ℚ̄_ℓ`-module objects restricts to bounded constructible complexes
(`boundedConstructibleGaloisTrace`). This module defines

* the trace on compactly supported cohomology `RΓ_c(Y, g^* M) ⟶ RΓ_c(X, M)`
  (`proEtaleGaloisTrace`): the inverse of the composition isomorphism
  `RΓ_c(X, g_! -) ≅ RΓ_c(Y, -)`, then `Rg_! ≅ Rg_*` for the proper map `g`, then the image of the
  restricted Galois trace;
* its mate `g^* ⟶ Rg^!` under the adjunction `Rg_! ⊣ Rg^!` (`torsorUpperStarToUpperShriek`).

No purity isomorphism is used: the trace is the Galois covering trace
`x ↦ ∑_{γ ∈ Γ} γ^* x` of SGA 4, XVII, 6.2.3 and Bhatt–Scholze, §6.8, built by the package
from the sum over `Γ`.
-/

universe u

set_option autoImplicit false

namespace Langlands.Geometry.LambdaAdicRealization

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open _root_.AlgebraicGeometry.ProEtale.CondensedRing

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)]

variable {X Y : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  [IsSeparated X.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

/-- **The Galois trace on bounded constructible complexes**: the restriction of the package's
derived Galois trace `Lg^* ⋙ Rg_* ⟶ 𝟭` to bounded constructible `ℚ̄_ℓ`-complexes. -/
noncomputable def boundedConstructibleGaloisTrace (g : Y ⟶ X) [IsFinite g.left] [Etale g.left]
    [Surjective g.left] {Γ : Type u} [Group Γ] [Fintype Γ] {ρ : Γ → (Y.left ⟶ Y.left)}
    (hρ : ∀ i, ρ i ≫ g.left = g.left) (hmul : ∀ a b, ρ a ≫ ρ b = ρ (a * b))
    (hgal : ProEtale.IsGaloisAction g.left ρ) :
    boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ g ⋙
        boundedConstructibleLowerStar ℓ g ⟶ 𝟭 _ where
  app M := ObjectProperty.homMk
    ((derivedGaloisTrace (Profinite.padicAlgClRingObj ℓ) g.left hρ hmul hgal).app M.obj)
  naturality M N f := by
    ext1
    exact (derivedGaloisTrace (Profinite.padicAlgClRingObj ℓ) g.left hρ hmul hgal).naturality f.hom

/-- The restricted Galois trace is the derived Galois trace on the underlying complexes. -/
theorem boundedConstructibleGaloisTrace_app_hom (g : Y ⟶ X) [IsFinite g.left] [Etale g.left]
    [Surjective g.left] {Γ : Type u} [Group Γ] [Fintype Γ] {ρ : Γ → (Y.left ⟶ Y.left)}
    (hρ : ∀ i, ρ i ≫ g.left = g.left) (hmul : ∀ a b, ρ a ≫ ρ b = ρ (a * b))
    (hgal : ProEtale.IsGaloisAction g.left ρ)
    (M : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) :
    ((boundedConstructibleGaloisTrace ℓ g hρ hmul hgal).app M).hom =
      (derivedGaloisTrace (Profinite.padicAlgClRingObj ℓ) g.left hρ hmul hgal).app M.obj :=
  rfl

/-- **The Galois trace of the lower shriek** `g^* ⋙ Rg_! ⟶ 𝟭`: the isomorphism `Rg_! ≅ Rg_*`
of the proper map `g`, followed by the restricted Galois trace. -/
noncomputable def boundedConstructibleGaloisLowerShriekTrace (g : Y ⟶ X) [IsFinite g.left]
    [Etale g.left] [Surjective g.left] {Γ : Type u} [Group Γ] [Fintype Γ]
    {ρ : Γ → (Y.left ⟶ Y.left)} (hρ : ∀ i, ρ i ≫ g.left = g.left)
    (hmul : ∀ a b, ρ a ≫ ρ b = ρ (a * b)) (hgal : ProEtale.IsGaloisAction g.left ρ) :
    boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ g ⋙
        boundedConstructibleLowerShriek ℓ g ⟶ 𝟭 _ :=
  Functor.whiskerLeft _ (boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ g).hom ≫
    boundedConstructibleGaloisTrace ℓ g hρ hmul hgal

/-- **The Galois trace on compactly supported cohomology** `RΓ_c(Y, g^* M) ⟶ RΓ_c(X, M)`: the
inverse of the composition isomorphism `RΓ_c(X, Rg_! -) ≅ RΓ_c(Y, -)`, followed by the image
under `RΓ_c(X, -)` of the Galois trace `Rg_! g^* M ⟶ M` of the lower shriek. -/
noncomputable def proEtaleGaloisTrace (g : Y ⟶ X) [IsFinite g.left] [Etale g.left]
    [Surjective g.left] {Γ : Type u} [Group Γ] [Fintype Γ] {ρ : Γ → (Y.left ⟶ Y.left)}
    (hρ : ∀ i, ρ i ≫ g.left = g.left) (hmul : ∀ a b, ρ a ≫ ρ b = ρ (a * b))
    (hgal : ProEtale.IsGaloisAction g.left ρ)
    (M : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) :
    (boundedConstructibleLowerShriek ℓ (toPoint Y)).obj
        ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ g).obj M) ⟶
      (boundedConstructibleLowerShriek ℓ (toPoint X)).obj M :=
  (boundedConstructibleLowerShriekCompToPoint ℓ g).inv.app _ ≫
    (boundedConstructibleLowerShriek ℓ (toPoint X)).map
      ((boundedConstructibleGaloisLowerShriekTrace ℓ g hρ hmul hgal).app M)

/-- Unfolding `proEtaleGaloisTrace` through `Rg_! ≅ Rg_*`. -/
theorem proEtaleGaloisTrace_eq (g : Y ⟶ X) [IsFinite g.left] [Etale g.left]
    [Surjective g.left] {Γ : Type u} [Group Γ] [Fintype Γ] {ρ : Γ → (Y.left ⟶ Y.left)}
    (hρ : ∀ i, ρ i ≫ g.left = g.left) (hmul : ∀ a b, ρ a ≫ ρ b = ρ (a * b))
    (hgal : ProEtale.IsGaloisAction g.left ρ)
    (M : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) :
    proEtaleGaloisTrace ℓ g hρ hmul hgal M =
      (boundedConstructibleLowerShriekCompToPoint ℓ g).inv.app _ ≫
        (boundedConstructibleLowerShriek ℓ (toPoint X)).map
          ((boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ g).hom.app _) ≫
        (boundedConstructibleLowerShriek ℓ (toPoint X)).map
          ((boundedConstructibleGaloisTrace ℓ g hρ hmul hgal).app M) := by
  simp [proEtaleGaloisTrace, boundedConstructibleGaloisLowerShriekTrace]

/-- **The mate of the Galois trace** `g^* ⟶ Rg^!`: the morphism corresponding to the Galois
trace `Rg_! g^* ⟶ 𝟭` of the lower shriek under the adjunction `Rg_! ⊣ Rg^!`. -/
noncomputable def torsorUpperStarToUpperShriek (g : Y ⟶ X) [IsFinite g.left] [Etale g.left]
    [Surjective g.left] {Γ : Type u} [Group Γ] [Fintype Γ] {ρ : Γ → (Y.left ⟶ Y.left)}
    (hρ : ∀ i, ρ i ≫ g.left = g.left) (hmul : ∀ a b, ρ a ≫ ρ b = ρ (a * b))
    (hgal : ProEtale.IsGaloisAction g.left ρ) :
    boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ g ⟶
      boundedConstructibleUpperShriek ℓ g where
  app M := (boundedConstructibleUpperShriekAdjunction ℓ g).homEquiv _ _
    ((boundedConstructibleGaloisLowerShriekTrace ℓ g hρ hmul hgal).app M)
  naturality M N f := by
    rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_right]
    congr 1
    exact (boundedConstructibleGaloisLowerShriekTrace ℓ g hρ hmul hgal).naturality f

/-- The counit form of the mate: `Rg_!` of `torsorUpperStarToUpperShriek` followed by the counit
of `Rg_! ⊣ Rg^!` is the Galois trace of the lower shriek. -/
theorem lowerShriek_map_torsorUpperStarToUpperShriek_comp_counit (g : Y ⟶ X) [IsFinite g.left]
    [Etale g.left] [Surjective g.left] {Γ : Type u} [Group Γ] [Fintype Γ]
    {ρ : Γ → (Y.left ⟶ Y.left)} (hρ : ∀ i, ρ i ≫ g.left = g.left)
    (hmul : ∀ a b, ρ a ≫ ρ b = ρ (a * b)) (hgal : ProEtale.IsGaloisAction g.left ρ)
    (M : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) :
    (boundedConstructibleLowerShriek ℓ g).map
        ((torsorUpperStarToUpperShriek ℓ g hρ hmul hgal).app M) ≫
      (boundedConstructibleUpperShriekAdjunction ℓ g).counit.app M =
    (boundedConstructibleGaloisLowerShriekTrace ℓ g hρ hmul hgal).app M := by
  exact ((boundedConstructibleUpperShriekAdjunction ℓ g).homEquiv_counit _ _ _).symm.trans
    (Equiv.symm_apply_apply _ _)

end Langlands.Geometry.LambdaAdicRealization
