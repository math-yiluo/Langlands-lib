import Langlands.Ngo.Nonstandard.EquivariantCaps

/-! # Recovering a prescribed cap action from a product comparison -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

universe u v
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Obj TensorProduct

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures

section Product

variable {F V P E H : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup P] [Module F P] [Module (ExteriorAlgebra F V) P]
    [IsScalarTower F (ExteriorAlgebra F V) P] [AddCommGroup E] [Module F E]
    [AddCommGroup H] [Module F H]

/-- For a sum of product operators it suffices to check the first factors.
Scalar weights may be incorporated into the second factors. -/
theorem commutesWithGenerators_sum_tensor {I : Type*} [Fintype I]
    (σ : I → Module.End F P) (τ : I → Module.End F E)
    (hs : ∀ i, CommutesWithGenerators V (σ i)) :
    CommutesWithGenerators V (∑ i, TensorProduct.map (σ i) (τ i)) := by
  intro v z
  rw [LinearMap.sum_apply, LinearMap.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [smul_add, map_add, ha, hb, map_add, smul_add]
  | tmul a b => rw [TensorProduct.smul_tmul', TensorProduct.map_tmul,
      hs i v a, TensorProduct.map_tmul, TensorProduct.smul_tmul']

/-- The inclusion of the summand determines its entire exterior action. -/
theorem smul_of_generator_comparison [Module (ExteriorAlgebra F V) H]
    [IsScalarTower F (ExteriorAlgebra F V) H] (s : H →ₗ[F] P)
    (gen : ∀ (v : V) z, s (ExteriorAlgebra.ι F v • z) = ExteriorAlgebra.ι F v • s z)
    (a : ExteriorAlgebra F V) (z : H) : s (a • z) = a • s z := by
  induction a using ExteriorAlgebra.induction generalizing z with
  | algebraMap c => simp only [algebraMap_smul, map_smul]
  | ι v => exact gen v z
  | add a b ha hb => rw [add_smul, map_add, ha, hb, add_smul]
  | mul a b ha hb => rw [mul_smul, ha, hb, mul_smul]

end Product

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}} {A : Db ℓ X} {x : X}
    {V : Type (u+1)} [AddCommGroup V] [Module (PadicAlgCl ℓ) V]

/-- The total stalk embeds as a summand in a product, with the prescribed
cap generators acting on the first factor. -/
def IsCapProduct (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{u}} (A : Db ℓ X) (x : X)
    (V : Type (u+1)) [AddCommGroup V] [Module (PadicAlgCl ℓ) V]
    [Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (stalkTotal ℓ A x)] : Prop :=
  let F := PadicAlgCl ℓ
  let R := ExteriorAlgebra F V
  let H := stalkTotal ℓ A x
  ∃ (P E : Type (u+1)) (_ : AddCommGroup P) (_ : Module F P) (_ : Module R P)
    (_ : IsScalarTower F R P) (_ : Module.Finite F P) (_ : Module.Free R P)
    (_ : AddCommGroup E) (_ : Module F E) (_ : Module.Finite F E)
    (s : H →ₗ[F] P ⊗[F] E) (p : P ⊗[F] E →ₗ[F] H),
    Function.LeftInverse p s ∧ CommutesWithGenerators V (s.comp p) ∧
      ∀ (v : V) z, s (ExteriorAlgebra.ι F v • z) = ExteriorAlgebra.ι F v • s z

variable [Module.Finite (PadicAlgCl ℓ) V]

/-- Identify the free action supplied by product descent with the given
one by injectivity on all exterior monomials. -/
theorem IsCapProduct.free [act : Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (stalkTotal ℓ A x)]
    [IsScalarTower (PadicAlgCl ℓ) (ExteriorAlgebra (PadicAlgCl ℓ) V) (stalkTotal ℓ A x)]
    (data : IsCapProduct ℓ A x V) (prod : StalkProductActionStatement.{u}) :
    Module.Finite (PadicAlgCl ℓ) (stalkTotal ℓ A x) ∧
      Module.Free (ExteriorAlgebra (PadicAlgCl ℓ) V) (stalkTotal ℓ A x) := by
  obtain ⟨P, E, _, _, _, _, _, _, _, _, _, s, p, left, symm, gen⟩ := data
  have prescribed := smul_of_generator_comparison s gen
  obtain ⟨fin, act', _, free, hs, _⟩ := prod ℓ X x A V P E s p left symm
  have e : act' = act := Module.ext' _ _ fun a z =>
    left.injective ((hs a z).trans (prescribed a z).symm)
  subst act'
  exact ⟨fin, free⟩

/-- The product description and equivariant local maps suffice on the
ambient object, even when the cap action was specified before descent. -/
theorem IsCapProduct.stable {K : Type u} [Field K] [Fact (ringChar K).Prime]
    [Fact (ringChar K ≠ ℓ)] {S : Over (Spec (.of K))} [LocallyOfFiniteType S.hom]
    [QuasiCompact S.hom] [IsSeparated S.hom] {Γ : Type v} [CommGroup Γ]
    {D C : Db ℓ S.left} {φ : Γ → End D} {c : Retract C D} {b : S.left}
    [Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (stalkTotal ℓ D b)]
    [IsScalarTower (PadicAlgCl ℓ) (ExteriorAlgebra (PadicAlgCl ℓ) V) (stalkTotal ℓ D b)]
    (data : IsCapProduct ℓ D b V) (prod : StalkProductActionStatement.{u})
    (caps : HasEquivariantCaps ℓ φ b V) (free : FreeCharacterStalks ℓ S 1 φ c) :
    FreeInducedAction V (stalkTotalMap ℓ b c.i) (stalkTotalMap ℓ b c.r) := by
  obtain ⟨_, _⟩ := data.free prod
  exact caps.stable free

end Langlands.Ngo.Nonstandard
