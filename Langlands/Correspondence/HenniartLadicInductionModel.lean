import Langlands.Correspondence.HenniartLadicClasses
import Langlands.WeilDeligne.InductionAlong

/-!
# Finite extensions of definition under restriction and induction

Restriction keeps the same basis. For induction from a subgroup of finite index,
use one copy of the basis for each right coset. The induced action permutes the
coset coordinates and acts by elements of the subgroup on those coordinates.
-/

noncomputable section

universe uG uH uV

namespace Langlands.Henniart.LocalNumerical

open FiniteRepresentation

variable (ℓ : ℕ) [Fact ℓ.Prime]

local notation "E" => PadicAlgCl ℓ

variable {G : Type uG} [Group G] {H : Type uH} [Group H]

/-- Restriction along a homomorphism keeps the basis and the extension of definition. -/
theorem isLadicDefinedOverFiniteExtension_restrict (φ : H →* G)
    {A : FiniteRepresentation.{0, uG, uV} E G} (hA : IsLadicDefinedOverFiniteExtension ℓ A) :
    IsLadicDefinedOverFiniteExtension ℓ (restrict φ A) := by
  obtain ⟨L, hL, b, hb⟩ := hA
  exact ⟨L, hL, b, fun h => hb (φ h)⟩

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

/-- Induction from a finite-index subgroup keeps the extension of definition.
In the coset basis each entry is either zero or an entry of a coefficient matrix
of the original representation. -/
theorem isLadicDefinedOverFiniteExtension_induce (S : Subgroup G) [S.FiniteIndex]
    {A : FiniteRepresentation.{0, uG, uV} E S} (hA : IsLadicDefinedOverFiniteExtension ℓ A) :
    IsLadicDefinedOverFiniteExtension ℓ (induce S A) := by
  classical
  obtain ⟨L, hL, b, hb⟩ := hA
  let Q := Induction.Cosets S
  let I := Fin (Module.finrank E A)
  let : Fintype Q := inferInstanceAs (Fintype (Induction.Cosets S))
  let c : induce S A ≃ₗ[E] (Q → A) := Induction.coordinates S A
  let e : induce S A ≃ₗ[E] (Q × I → E) :=
    (c.trans (LinearEquiv.piCongrRight fun _ : Q => b.equivFun)).trans
      (LinearEquiv.curry E E Q I).symm
  let b' := Module.Basis.ofEquivFun e
  have repr_apply (v : induce S A) (q : Q) (i : I) : b'.repr v (q, i) = b.repr (c v q) i := by
    rw [Module.Basis.ofEquivFun_repr_apply]
    change b.equivFun (c v q) i = _
    rw [Module.Basis.equivFun_apply]
  have basis_apply (j : Q × I) (q : Q) : c (b' j) q = if q = j.1 then b j.2 else 0 := by
    apply b.repr.injective
    apply Finsupp.ext
    intro i
    rw [← repr_apply, Module.Basis.repr_self_apply]
    obtain ⟨r, j⟩ := j
    by_cases h : q = r
    · subst q
      simp [Finsupp.single_apply]
    · simp [Prod.mk.injEq, h, Ne.symm h]
  have act_apply (g : G) (v : induce S A) (q : Q) :
      c ((induce S A).representation g v) q =
        A.representation (Induction.factor S (q.out * g))
          (c v (Induction.coset S (q.out * g))) := by
    change v.val (q.out * g) = A.representation (Induction.factor S (q.out * g))
      (v.val (Induction.coset S (q.out * g)).out)
    exact (congrArg v.val (Induction.factor_mul_out S (q.out * g)).symm).trans
      (v.property (Induction.factor S (q.out * g)) (Induction.coset S (q.out * g)).out)
  have entry_mem (g : G) (i j : Q × I) : b'.repr ((induce S A).representation g (b' j)) i ∈ L := by
    obtain ⟨q, i⟩ := i
    rw [repr_apply, act_apply, basis_apply]
    split_ifs
    · exact hb _ _ _
    · simp
  let reindex : Q × I ≃ Fin (Module.finrank E (induce S A)) :=
    (Fintype.equivFin _).trans (finCongr (Module.finrank_eq_card_basis b').symm)
  refine ⟨L, hL, b'.reindex reindex, fun g i j => ?_⟩
  rw [Module.Basis.repr_reindex_apply, Module.Basis.reindex_apply]
  exact entry_mem g _ _

/-- Induction along an injective homomorphism of finite index preserves the
property of being defined over a finite extension of `ℚ_ℓ`. -/
theorem isLadicDefinedOverFiniteExtension_induceAlong (ι : H →* G) (hι : Function.Injective ι)
    [ι.range.FiniteIndex] {A : FiniteRepresentation.{0, uH, uV} E H}
    (hA : IsLadicDefinedOverFiniteExtension ℓ A) :
    IsLadicDefinedOverFiniteExtension ℓ (induceAlong ι hι A) :=
  isLadicDefinedOverFiniteExtension_induce ℓ ι.range
    (isLadicDefinedOverFiniteExtension_restrict ℓ (InductionAlong.rangeInverse ι hι) hA)

end Langlands.Henniart.LocalNumerical
