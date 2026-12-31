import Langlands.Stabilization.Local.Weighted.Expansions.TwistCycle
import Langlands.Stabilization.Local.Weighted.Expansions.InductionPeriod
import Langlands.Representation.Induction.Definitions

/-! # The normalizer on the smooth finite-index induction -/

namespace Langlands.Stabilization.Local.Weighted.Expansions

open Representation Induction CyclicOrbit

universe u v

/-- Smooth induction on the larger Levi, with a cyclic numbering and
an explicit normalizing operator for every compatible inducing action. -/
def LeviNormalizerStatement : Prop :=
  ∀ {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (N : OpenSubgroup H)
    [N.toSubgroup.Normal] [N.toSubgroup.FiniteIndex] (δ : H),
    (∀ x : H, ∃ n : ℕ, x * (δ ^ n)⁻¹ ∈ N.toSubgroup) →
    ∀ {V : Type v} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ N.toSubgroup V),
    IsAdmissible σ → σ.IsIrreducible →
    let K := N.toSubgroup
    let Q := smoothInduced K σ
    ∃ (κ : H →* ℂˣ) (C : Decomposition Q) (ℓ : ℕ) (s : Equiv.Perm (Fin C.m)),
      PrimitiveQuotientCharacter K κ ∧ 0 < C.m ∧ 0 < ℓ ∧ C.m * ℓ = K.index ∧
      (∀ n : ℕ, ℓ ∣ n ↔ Nonempty (σ.Equiv
        (σ.comp (MulAut.conjNormal (H := K) (δ ^ n)).toMonoidHom))) ∧
      (∀ j, IsAdmissible (C.rep j) ∧ repLength ((C.rep j).comp K.subtype) = ℓ ∧
        Function.Bijective (fun i : Fin C.m => (s ^ i.val) j)) ∧
      (∀ (j k : Fin C.m) (n : ℕ), (s ^ n) j = k ↔
        Nonempty ((C.rep k).Equiv (Langlands.twist (κ ^ n) (C.rep j)))) ∧
      ∀ (α : H ≃* H), (∀ x, α x * x⁻¹ ∈ K) →
      ∀ (A : V ≃ₗ[ℂ] V), (∀ x y : K, α x.val = y.val → ∀ v, A (σ x v) = σ y (A v)) →
      ∃ (B : SmoothFunctions K σ ≃ₗ[ℂ] SmoothFunctions K σ) (r : Fin C.m),
        (∀ f x, eval K σ (B f) x = A (eval K σ f (α.symm x))) ∧
        (∀ x f, B (Q x f) = Q (α x) (B f)) ∧
        (∀ j, (s ^ r.val) j = j ↔ r.val = 0) ∧
        ∀ j k, (s ^ r.val) j = k ↔
          ∃ D : (C.rep j).Equiv ((C.rep k).comp α.toMonoidHom),
            ∀ f, C.E (B f) k = D (C.E f j)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.LeviNormalizerStatement
