import Langlands.Ngo.Nonstandard.CapPullResidue
import Langlands.Ngo.Nonstandard.CapProduct

/-! # Constructing exterior actions from a comparison on the covering product -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v
open CategoryTheory MonoidalCategory AlgebraicGeometry IsLocalRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open scoped CategoryTheory.Obj TensorProduct

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support

/-- Transport the exterior action to a summand when the projector commutes
with degree-one generators. Both maps then respect all exterior powers. -/
theorem exteriorAction_of_projector {F V P T : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup P] [Module F P] [Module (ExteriorAlgebra F V) P]
    [IsScalarTower F (ExteriorAlgebra F V) P] [AddCommGroup T] [Module F T]
    (s : T →ₗ[F] P) (p : P →ₗ[F] T) (left : Function.LeftInverse p s)
    (comm : CommutesWithGenerators V (s.comp p)) :
    ∃ _ : Module (ExteriorAlgebra F V) T, IsScalarTower F (ExteriorAlgebra F V) T ∧
      (∀ (a : ExteriorAlgebra F V) z, s (a • z) = a • s z) ∧
      (∀ (a : ExteriorAlgebra F V) z, p (a • z) = a • p z) := by
  let smul : SMul (ExteriorAlgebra F V) T := ⟨fun a z => p (a • s z)⟩
  have com (a : ExteriorAlgebra F V) (z : P) : s (p (a • z)) = a • s (p z) :=
    smul_of_generator_comparison (s.comp p) comm a z
  have hs (a : ExteriorAlgebra F V) (z : T) : s (a • z) = a • s z := by
    change s (p (a • s z)) = _
    rw [com, left z]
  let action := Function.Injective.module (ExteriorAlgebra F V) s.toAddMonoidHom left.injective hs
  refine ⟨action, ⟨fun r a z => left.injective ?_⟩, hs, fun a z => left.injective ?_⟩
  · rw [hs, map_smul, hs, smul_assoc]
  · rw [com, hs]

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory localCapMonoidal

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}} [TopologicalSpace.NoetherianSpace X]
    {H A : Db ℓ X} {x : X} {V : Type (u+1)} [AddCommGroup V] [Module (PadicAlgCl ℓ) V]

/-- A comparison with the product acts on the first factor. For each
generator a lift to the full degree minus one fibre computes its action
after inclusion. No exterior action on the total stalk is part of the data. -/
def HasCapProductModel (c : H ⊗ A ⟶ A) (x : X)
    (q : (fiber ℓ X x).obj ((ordinary ℓ X (-1)).obj H) →ₗ[PadicAlgCl ℓ] V) : Prop :=
  let F := PadicAlgCl ℓ
  let R := ExteriorAlgebra F V
  let T := stalkTotal ℓ A x
  ∃ (P E : Type (u+1)) (_ : AddCommGroup P) (_ : Module F P) (_ : Module R P)
    (_ : IsScalarTower F R P) (_ : Module.Finite F P) (_ : Module.Free R P)
    (_ : AddCommGroup E) (_ : Module F E) (_ : Module.Finite F E)
    (s : T →ₗ[F] P ⊗[F] E) (p : P ⊗[F] E →ₗ[F] T),
    Function.LeftInverse p s ∧ CommutesWithGenerators V (s.comp p) ∧
      ∀ v : V, ∃ u, q u = v ∧ ∀ w, s (derivedCap c x u w) = ExteriorAlgebra.ι F v • s w

/-- A pointed scheme where cap classes lift and where the inverse image
retains the perverse boundary condition used for support orthogonality. -/
def HasCapNeighbourhood (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{u}} (x : X) : Prop :=
  ∃ (Y : Scheme.{u}) (_ : TopologicalSpace.NoetherianSpace Y) (g : Y ⟶ X) (y : Y),
    g y = x ∧ (g.residueFieldMap y).hom.IsIntegral ∧ derivedCap.HasCapLiftsAt ℓ Y y ∧
    (IsOpenImmersion g ∨ ∃ h : PreservesHeart ℓ g, PreservesSimpleBoundary ℓ g h)

omit [TopologicalSpace.NoetherianSpace X] in
theorem HasCapNeighbourhood.of_strict (strict : StrictLocalCapStatement.{u})
    {R : Type u} [CommRing R] [IsStrictlyHenselianLocalRing R]
    [TopologicalSpace.NoetherianSpace (Spec (.of R))] (g : Spec (.of R) ⟶ X)
    (hx : g (closedPoint R) = x) (hy : (g.residueFieldMap (closedPoint R)).hom.IsIntegral)
    (hg : IsOpenImmersion g ∨ ∃ h : PreservesHeart ℓ g, PreservesSimpleBoundary ℓ g h) :
    HasCapNeighbourhood ℓ x :=
  ⟨_, inferInstance, g, closedPoint R, hx, hy, derivedCap.HasCapLiftsAt.strict strict ℓ R, hg⟩

/-- The same recovered generators give equivariant local representatives
and lifts along the quotient map, with their action specified on the stalk. -/
theorem HasCapProductModel.equivariant {c : H ⊗ A ⟶ A}
    {q : (fiber ℓ X x).obj ((ordinary ℓ X (-1)).obj H) →ₗ[PadicAlgCl ℓ] V}
    (prod : HasCapProductModel c x q) (nb : HasCapNeighbourhood ℓ x)
    {Γ : Type v} (φ : Γ → End A) (symm : ∀ t, c ≫ (φ t).asHom = H ◁ (φ t).asHom ≫ c) :
    let F := PadicAlgCl ℓ
    let R := ExteriorAlgebra F V
    let T := stalkTotal ℓ A x
    ∃ _ : Module R T, IsScalarTower F R T ∧ IsCapProduct ℓ A x V ∧ HasEquivariantCaps ℓ φ x V ∧
      ∀ v : V, ∃ u, q u = v ∧ ∀ w, derivedCap c x u w = ExteriorAlgebra.ι F v • w := by
  obtain ⟨P, E, addP, modP, actP, towerP, finP, freeP, addE, modE, finE, s, p, left, comm, lifts⟩ := prod
  obtain ⟨act, tower, hs, _⟩ := exteriorAction_of_projector s p left comm
  have gen (v : V) : ∃ u, q u = v ∧ ∀ w, derivedCap c x u w = ExteriorAlgebra.ι (PadicAlgCl ℓ) v • w := by
    obtain ⟨u, hu, e⟩ := lifts v
    exact ⟨u, hu, fun w => left.injective ((e w).trans (hs _ w).symm)⟩
  refine ⟨act, tower, ⟨P, E, addP, modP, actP, towerP, finP, freeP, addE, modE, finE,
    s, p, left, comm, fun v => hs (ExteriorAlgebra.ι _ v)⟩, ?_, gen⟩
  obtain ⟨Y, _, g, y, hx, hy, lift, hg⟩ := nb
  apply lift.equivariant_of_residue g hx hy hg c φ symm
  intro v
  obtain ⟨u, _, hu⟩ := gen v
  exact ⟨u, hu⟩

end Langlands.Ngo.Nonstandard
