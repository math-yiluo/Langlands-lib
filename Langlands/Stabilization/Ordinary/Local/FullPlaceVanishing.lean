import Langlands.Stabilization.Ordinary.Local.FullPlaceConjugacy
import Langlands.Stabilization.Ordinary.Local.TorusNormVanishing

/-! # Three distinguished finite places in the norm argument -/

open CategoryTheory Langlands.Tate Langlands.Global
open Langlands.ClassFieldTheory.Global Langlands.ClassFieldTheory.Local
open scoped MonoidalCategory NumberField

noncomputable section

namespace Langlands.Stabilization.Ordinary.Local

open TorusNorm FundamentalClass

universe u v w

namespace FullPlace

variable {F E : Type u} [Field F] [Field E] [NumberField F] [NumberField E]
  [Algebra F E] [IsGalois F E] {M D : Rep.{u} IntegralScalar.{u} (E ≃ₐ[F] E)}
  {T : Type v} {R : Type w} [AddCommGroup T] [AddCommGroup R]

/-- Project an invariant idèle tensor to the given place and use the fixed
identification of the local invariant tensors with the group of points. -/
def readAt (P : FullPlace M) (t : (M ⊗ D).ρ.invariants ≃+ T) : (adelic D).ρ.invariants →+ T :=
  t.toAddMonoidHom.comp
    ((Rep.invariantsFunctor _ _).map (P.projection ⊗ₘ 𝟙 D)).hom.toAddMonoidHom

/-- Read three identified coordinates and retain the remaining coordinates in `R`. -/
def readThree (P Q U : FullPlace M) (t : (M ⊗ D).ρ.invariants ≃+ T)
    (b : (adelic D).ρ.invariants →+ R) : (adelic D).ρ.invariants →+ T × T × T × R :=
  (P.readAt t).prod ((Q.readAt t).prod ((U.readAt t).prod b))

/-- The norm of a local pure tensor in the chosen coordinates. -/
def localNorm [Fintype (E ≃ₐ[F] E)] (P : FullPlace M)
    (t : (M ⊗ D).ρ.invariants ≃+ T) (d : D) (x : (FiniteCompletion E P.w.1)ˣ) : T :=
  t (normToInvariants (M ⊗ D) (TensorProduct.tmul IntegralScalar.{u} (M := M.V) (N := D.V)
    (P.q.inv.hom (Additive.ofMul x)) d))

/-- The place is among the retained places, its local norms are continuous,
and insertion there has no effect on the remaining coordinates. -/
def Retained [Fintype (E ≃ₐ[F] E)] [TopologicalSpace T] (P : FullPlace M)
    (S : Finset (FinitePlace E)) (t : (M ⊗ D).ρ.invariants ≃+ T)
    (b : (adelic D).ρ.invariants →+ R) : Prop :=
  P.w.1 ∈ S ∧ (∀ d : D, Continuous (P.localNorm t d)) ∧
    ∀ x : (M ⊗ D).ρ.invariants, b (insertTensor D P.inclusion x) = 0

end FullPlace

/-- Vanishing at three compatible places, with the other coordinates recorded by `b`. -/
def FullPlaceVanishingStatement : Prop :=
  ∀ (F E : Type u) [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] [IsGalois F E] [Fintype (E ≃ₐ[F] E)]
    (I : ∀ (p : ℕ) [Fact p.Prime], InvariantFamily.{u,u} p)
    (c : ClassFamily.{u}), LocalCompatibility I c →
    (∀ (p : ℕ) [Fact p.Prime], (I p).RelativeClassFormation) →
    ∀ (V : Finset (FinitePlace F)) (S : Finset (FinitePlace E))
      (M D : Rep.{u} IntegralScalar.{u} (E ≃ₐ[F] E)) [Module.Free IntegralScalar.{u} D]
      (P Q U : FullPlace M), P.Matches Q → P.Matches U →
      P.w.1 ≠ Q.w.1 → P.w.1 ≠ U.w.1 → Q.w.1 ≠ U.w.1 →
      ∀ (T : Type v) (R : Type w) [AddCommGroup T] [AddCommGroup R]
        [TopologicalSpace T] [TopologicalSpace R] [IsTopologicalAddGroup T] [IsTopologicalAddGroup R]
        (t : (M ⊗ D).ρ.invariants ≃+ T) (b : (adelic D).ρ.invariants →+ R),
        P.Retained S t b → Q.Retained S t b → U.Retained S t b →
        (∀ d : D, Continuous (fun x : Ideles E =>
          b (normToInvariants (adelic D) (TorusNorm.pure D x d)))) →
        (∀ x : Ideles E, away V S x → ∀ d : D,
          b (normToInvariants (adelic D) (TorusNorm.pure D x d)) = 0) →
        ∀ (A : Set T) (B : Set R), IsOpen A → Dense A → (∀ x ∈ A, -x ∈ A) → IsOpen B →
          (∃ y : (adelic D).V, b (normToInvariants (adelic D) y) ∈ B) →
          ∀ (e : T → ℂ) (k : R → ℂ), ContinuousOn e A → ContinuousOn k B →
            (∀ x ∈ A, e x + e (-x) = 0) →
            (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ r ∈ B,
              (x, y, z, r) ∈ ((P.readThree Q U t b).comp (principal D)).range →
              e x + e y + e z + k r = 0) →
            ∀ x ∈ A, e x = 0

end Langlands.Stabilization.Ordinary.Local
