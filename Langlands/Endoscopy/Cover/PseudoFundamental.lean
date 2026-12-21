import Langlands.GroupScheme.AlgebraicFundamentalGroupMapProof
import Mathlib.FieldTheory.KrullTopology
import Mathlib.Topology.Algebra.PontryaginDual
import Mathlib.Topology.LocallyConstant.Basic

/-! # The pseudo-fundamental group of a connected reductive group -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.AlgebraicFundamentalGroup
open scoped _root_.CategoryTheory.MonObj

universe u v w

/-- Complex points of the diagonalizable group with character group `M`. -/
abbrev DualPoints (M : Type v) [AddCommGroup M] := Multiplicative M →* ℂˣ

section Cocycles

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
  {M : Type v} [AddCommGroup M] {N : Type w} [AddCommGroup N]
  (ρ : Representation ℤ Γ M) (τ : Representation ℤ Γ N)

/-- The contragredient action on complex characters. -/
def dualAct (s : Γ) (a : DualPoints M) : DualPoints M :=
  a.comp (ρ s⁻¹).toAddMonoidHom.toMultiplicative

/-- Normalized continuous inhomogeneous two-cocycles with discrete coefficients.
The equation is evaluated on each element of the integral module. -/
def cocycleSubgroup : Subgroup (Γ × Γ → DualPoints M) where
  carrier := {t | IsLocallyConstant t ∧ (∀ s, t (1, s) = 1) ∧ (∀ s, t (s, 1) = 1) ∧
    ∀ s r q (m : M),
      t (s, r) (.ofAdd m) * t (s * r, q) (.ofAdd m) =
      t (r, q) (.ofAdd (ρ s⁻¹ m)) * t (s, r * q) (.ofAdd m)}
  one_mem' := ⟨IsLocallyConstant.one, fun _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl⟩
  mul_mem' := by
    rintro a b ⟨ha, la, ra, ea⟩ ⟨hb, lb, rb, eb⟩
    refine ⟨ha.mul hb, fun s => by simp [la, lb], fun s => by simp [ra, rb], ?_⟩
    intro s r q m
    simp only [Pi.mul_apply, MonoidHom.mul_apply]
    rw [mul_mul_mul_comm, ea, eb, mul_mul_mul_comm]
  inv_mem' := by
    rintro a ⟨ha, la, ra, ea⟩
    refine ⟨ha.inv, fun s => by ext x; simp [la], fun s => by ext x; simp [ra], ?_⟩
    intro s r q m
    simp only [Pi.inv_apply, MonoidHom.inv_apply, ← mul_inv, ea]

/-- The *discrete* group of cocycles before taking any quotient. -/
def TwoCocycle := ↥(cocycleSubgroup ρ)

instance : CommGroup (TwoCocycle ρ) := inferInstanceAs (CommGroup (cocycleSubgroup ρ))
instance : TopologicalSpace (TwoCocycle ρ) := ⊥
instance : DiscreteTopology (TwoCocycle ρ) := ⟨rfl⟩

/-- Forget the discrete topology and expose the defining cocycle conditions. -/
def TwoCocycle.rep : TwoCocycle ρ ≃* cocycleSubgroup ρ := MulEquiv.refl _

/-- Evaluation of a cocycle as a character-valued function. -/
def TwoCocycle.eval : TwoCocycle ρ →* (Γ × Γ → DualPoints M) :=
  (cocycleSubgroup ρ).subtype.comp (TwoCocycle.rep ρ).toMonoidHom

/-- Pullback in the coefficients along an equivariant homomorphism. -/
def cocyclePull (f : M →ₗ[ℤ] N) (hf : ∀ s m, f (ρ s m) = τ s (f m)) :
    TwoCocycle τ →ₜ* TwoCocycle ρ where
  toFun t := (TwoCocycle.rep ρ).symm ⟨fun p =>
    (TwoCocycle.eval τ t p).comp f.toAddMonoidHom.toMultiplicative, by
      obtain ⟨hc, hl, hr, he⟩ := ((TwoCocycle.rep τ) t).property
      refine ⟨hc.comp (fun a => a.comp f.toAddMonoidHom.toMultiplicative), ?_, ?_, ?_⟩
      · intro s
        change (((TwoCocycle.rep τ) t).val (1, s)).comp _ = 1
        rw [hl]; rfl
      · intro s
        change (((TwoCocycle.rep τ) t).val (s, 1)).comp _ = 1
        rw [hr]; rfl
      · intro s r q m
        have h := he s r q (f m)
        rw [← hf] at h
        exact h⟩
  map_one' := by apply (TwoCocycle.rep ρ).injective; apply Subtype.ext; rfl
  map_mul' := by intro a b; apply (TwoCocycle.rep ρ).injective; apply Subtype.ext; rfl
  continuous_toFun := continuous_of_discreteTopology

end Cocycles

variable (F K : Type u) [Field F] [Field K] [Algebra F K]
  (G H : GroupScheme (Spec (CommRingCat.of F)))
  (hG : IsConnectedReductive G) (hH : IsConnectedReductive H)

/-- Kaletha, Definition 2.1.1, for a separable closure `K` of `F`. -/
abbrev PseudoFundamental [IsSepClosure F K] :=
  PontryaginDual (TwoCocycle (fundamentalGroupGalois F G K hG))

/-- Covariant map induced by a morphism of connected reductive groups. -/
def pseudoFundamentalMap [IsSepClosure F K] (f : G ⟶ H) :
    PseudoFundamental F K G hG →ₜ* PseudoFundamental F K H hH :=
  PontryaginDual.map (cocyclePull (fundamentalGroupGalois F G K hG)
    (fundamentalGroupGalois F H K hH) (fundamentalGroupMap F K G H hG hH f)
    (algebraicFundamentalGroupMap F K G H hG hH
      (chosenChoice F G hG) (chosenChoice F H hH) f).2.2.1)

/-- Kaletha, Definition 2.1.1 and Fact 2.1.2, including preservation of
surjections on the algebraic fundamental groups. -/
def PseudoFundamentalStatement : Prop :=
  ∀ (k E : Type u) [Field k] [Field E] [Algebra k E] [IsSepClosure k E]
    (A : GroupScheme (Spec (CommRingCat.of k))) (hA : IsConnectedReductive A),
    CompactSpace (PseudoFundamental k E A hA) ∧ T2Space (PseudoFundamental k E A hA) ∧
    IsTopologicalGroup (PseudoFundamental k E A hA) ∧
    pseudoFundamentalMap k E A A hA hA (𝟙 A) = ContinuousMonoidHom.id _ ∧
    ∀ (B : GroupScheme (Spec (CommRingCat.of k))) (hB : IsConnectedReductive B) (f : A ⟶ B),
      (Function.Surjective (fundamentalGroupMap k E A B hA hB f) →
        Function.Surjective (pseudoFundamentalMap k E A B hA hB f)) ∧
      ∀ (C : GroupScheme (Spec (CommRingCat.of k))) (hC : IsConnectedReductive C) (g : B ⟶ C),
        pseudoFundamentalMap k E A C hA hC (f ≫ g) =
          (pseudoFundamentalMap k E B C hB hC g).comp (pseudoFundamentalMap k E A B hA hB f)

end Langlands.Endoscopy.Cover
