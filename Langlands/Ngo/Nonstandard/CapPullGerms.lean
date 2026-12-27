import Langlands.Ngo.Nonstandard.CapPullSections

/-! # Transport of cap operators by pullback of germs -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open scoped CategoryTheory.Obj TensorProduct

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support Langlands.AlgebraicGeometry

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory localCapMonoidal

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{u}} {x : X} {y : Y} {g : Y ⟶ X}

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
open AlgebraicGeometry.ProEtale.CondensedRing

namespace capSections

/-- For each pointed neighbourhood, the comparison takes germs to the germs
of the pulled sections at a single lift, uniformly in the module and section. -/
def PullsGerms {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{u}} {x : X} {y : Y} (g : Y ⟶ X)
    (θ : fiber ℓ X x ≅ upperStar (Profinite.padicAlgClRingObj ℓ) g ⋙ fiber ℓ Y y) : Prop :=
  ∀ (U : X.ProEt) (a : (residueProEtalePoint X x).fiber.obj U),
    ∃ b : (residueProEtalePoint Y y).fiber.obj ((proEtaleBaseChange g).obj U),
      ∀ (M : Modules ℓ X) (s : M.X.obj.obj (op U)),
        θ.hom.app M (condensedQbarGerm ℓ X x M U a s) =
          condensedQbarGerm ℓ Y y ((upperStar (Profinite.padicAlgClRingObj ℓ) g).obj M)
            ((proEtaleBaseChange g).obj U) b (pullSection g M U s)

private theorem tensor_apply {A B C A' B' C' : Ab.{u+1}}
    (l : A ⟶ A') (r : B ⟶ B') (s : C ⟶ C') (t : A ⊗ B ⟶ C) (t' : A' ⊗ B' ⟶ C')
    (h : t ≫ s = (l ⊗ₘ r) ≫ t') (p : A) (q : B) :
    s (t (p ⊗ₜ[ℤ] q)) = t' (l p ⊗ₜ[ℤ] r q) :=
  ConcreteCategory.congr_hom h (p ⊗ₜ[ℤ] q)

theorem pullSection_tensor_apply (g : Y ⟶ X) (T M : Modules ℓ X) (U : X.ProEt)
    (p : T.X.obj.obj (op U)) (q : M.X.obj.obj (op U)) :
    pullSection g (T ⊗ M) U ((capSections (𝟙 (T ⊗ M))).app (op U) (p ⊗ₜ[ℤ] q)) =
      (capSections (Functor.LaxMonoidal.μ (upperStar Λ g) T M)).app
        (op ((proEtaleBaseChange g).obj U)) (pullSection g T U p ⊗ₜ[ℤ] pullSection g M U q) :=
  tensor_apply _ _ _ _ _ (pullSection_tensor g T M U) p q

variable [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace Y]

/-- Germ transport implies the tensor comparison needed for the cap action. -/
theorem PullsGerms.tensors
    {θ : fiber ℓ X x ≅ upperStar (Profinite.padicAlgClRingObj ℓ) g ⋙ fiber ℓ Y y}
    (h : PullsGerms g θ) : PreservesTensors θ := by
  intro T M v w
  obtain ⟨U, a, p, q, rfl, rfl⟩ := exists_common_germs x T M v w
  obtain ⟨b, e⟩ := h U a
  have h₁ := value_germ x (𝟙 (T ⊗ M)) U a p q
  have h₂ := value_germ y (Functor.LaxMonoidal.μ (upperStar Λ g) T M)
    ((proEtaleBaseChange g).obj U) b (pullSection g T U p) (pullSection g M U q)
  rw [h₁, e T p, e M q, e (T ⊗ M), pullSection_tensor_apply]
  exact h₂.symm

end capSections

namespace derivedCap

variable [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace Y]
    {H A : Db ℓ X}

/-- Germ transport, local lifting and a derived action realizing the generators
supply local representatives commuting with the given family of symmetries. -/
theorem HasCapLiftsAt.equivariant_of_germs (lift : HasCapLiftsAt ℓ Y y) (g : Y ⟶ X)
    (hx : g y = x) (θ : fiber ℓ X x ≅ upperStar Λ g ⋙ fiber ℓ Y y)
    (hs : capSections.PullsGerms g θ)
    (hg : IsOpenImmersion g ∨ ∃ h : PreservesHeart ℓ g, PreservesSimpleBoundary ℓ g h)
    (c : H ⊗ A ⟶ A)
    {Γ : Type v} (φ : Γ → End A) (symm : ∀ t, c ≫ (φ t).asHom = H ◁ (φ t).asHom ≫ c)
    {V : Type (u+1)} [AddCommGroup V] [Module (PadicAlgCl ℓ) V]
    [Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (stalkTotal ℓ A x)]
    (gen : ∀ v : V, ∃ u, ∀ w, derivedCap c x u w = ExteriorAlgebra.ι (PadicAlgCl ℓ) v • w) :
    HasEquivariantCaps ℓ φ x V :=
  lift.equivariant g hx θ hg c (capSections.PullsGerms.tensors hs) (preservesPairing g c) φ symm gen

end derivedCap
end Langlands.Ngo.Nonstandard
