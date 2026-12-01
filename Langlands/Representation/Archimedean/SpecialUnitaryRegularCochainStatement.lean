import Langlands.Representation.Archimedean.SpecialLinearCasimir
import Langlands.Representation.Archimedean.SpecialUnitaryRegularCohomologyStatement
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Reduction of the regular Vogan–Zuckerman vanishing for `SU(p, q)` to relative cochains

The statement `SpecialUnitaryRegularVanishingStatement` (module
`Langlands.Representation.Archimedean.SpecialUnitaryRegularCohomologyStatement`) asserts that
`H^i(𝔤, 𝔨; V ⊗ F) = 0` for `i ≠ p (n - p)`, for an irreducible admissible unitarizable
`(𝔰𝔩_n(ℂ), S(U(p) × U(n - p)))`-module `V` and an irreducible finite-dimensional
representation `F` of `𝔰𝔩_n(ℂ)` of regular highest weight. This file states the vanishing of
the relative cochains `C^i(𝔤, 𝔨; V ⊗ F) = Hom_𝔨(Λ^i(𝔤/𝔨), V ⊗ F)` for `i ≠ p (n - p)` when the
Casimir operator `slCasimir` acts by the same scalar on `V` and on `F`
(`SpecialUnitaryRegularCochainVanishingStatement`, after Vogan and Zuckerman, *Unitary
representations with non-zero cohomology*, Compositio Math. 53 (1984), Proposition 5.4(c)
and Theorems 5.5 and 5.6), and proves that it implies `SpecialUnitaryRegularVanishingStatement`
(`specialUnitaryRegularVanishing_of_cochainVanishing`): the Casimir operator is a scalar `c`
on `F` (Schur's lemma), `slCasimir π - c` is `0` or bijective on the irreducible `V`, and in
the bijective case Wigner's lemma (module `Langlands.Representation.Archimedean.WignerLemma`)
kills all of `H^*(𝔤, 𝔨; V ⊗ F)`. See `SpecialUnitaryRegularCochainStatement.md`.
-/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

open LieAlgebra.SpecialLinear (sl)

universe uK uL uR uV uW

section General

/-- If the relative cochains of degree `q` are `0`, then so is `H^q(𝔤, 𝔨; V)`. -/
theorem subsingleton_relativeLieAlgebraCohomology_of_relativeCochains_eq_bot {R : Type uR}
    [CommRing R] {L : Type uL} [LieRing L] [LieAlgebra R L] {V : Type uV} [AddCommGroup V]
    [Module R V] (π : L →ₗ⁅R⁆ Module.End R V) (k : LieSubalgebra R L) (q : ℕ)
    (h : relativeCochains π k q = ⊥) :
    Subsingleton (relativeLieAlgebraCohomology π k q) := by
  have : Subsingleton (relativeCocycles π k q) := by
    refine ⟨fun z w => Subtype.ext ?_⟩
    have hz : (z : L [⋀^Fin q]→ₗ[R] V) ∈ relativeCochains π k q := (Submodule.mem_inf.mp z.2).1
    have hw : (w : L [⋀^Fin q]→ₗ[R] V) ∈ relativeCochains π k q := (Submodule.mem_inf.mp w.2).1
    rw [h, Submodule.mem_bot] at hz hw
    rw [hz, hw]
  exact (Submodule.mkQ_surjective _).subsingleton

variable {K : Type uK} [Group K] {L : Type uL} [LieRing L] [LieAlgebra ℂ L]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- On an irreducible `(𝔤, K)`-module, an endomorphism commuting with `ρ` and `π` is `0` or
bijective: its kernel and its image are `(𝔤, K)`-submodules. -/
theorem eq_zero_or_bijective_of_commute {ρ : Representation ℂ K V}
    {π : L →ₗ⁅ℂ⁆ Module.End ℂ V} (hirr : IsIrreducibleGKModule ρ π) (T : Module.End ℂ V)
    (hρ : ∀ (k : K) (v : V), ρ k (T v) = T (ρ k v))
    (hπ : ∀ (X : L) (v : V), π X (T v) = T (π X v)) :
    T = 0 ∨ Function.Bijective T := by
  rcases hirr.2 (LinearMap.ker T)
      (fun k w hw => by rw [LinearMap.mem_ker] at hw ⊢; rw [← hρ, hw, map_zero])
      (fun X w hw => by rw [LinearMap.mem_ker] at hw ⊢; rw [← hπ, hw, map_zero]) with h | h
  · rcases hirr.2 (LinearMap.range T)
        (fun k w hw => by
          obtain ⟨v, rfl⟩ := hw
          exact ⟨ρ k v, (hρ k v).symm⟩)
        (fun X w hw => by
          obtain ⟨v, rfl⟩ := hw
          exact ⟨π X v, (hπ X v).symm⟩) with h' | h'
    · exact Or.inl (LinearMap.range_eq_bot.mp h')
    · exact Or.inr ⟨LinearMap.ker_eq_bot.mp h, LinearMap.range_eq_top.mp h'⟩
  · exact Or.inl (LinearMap.ker_eq_top.mp h)

end General

section SpecialUnitary

variable {F : Type uW} [AddCommGroup F] [Module ℂ F]

/-- **Schur's lemma for the Casimir operator.** On an irreducible finite-dimensional
representation of `𝔰𝔩_n(ℂ)` the Casimir operator is a scalar. -/
theorem exists_slCasimir_eq_smul_one {n : ℕ} [FiniteDimensional ℂ F]
    {σ : sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ F} (hσ : IsIrreducibleLieRepresentation σ) :
    ∃ c : ℂ, slCasimir σ = c • (1 : Module.End ℂ F) := by
  have := hσ.1
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (slCasimir σ)
  refine ⟨c, ?_⟩
  rcases hσ.2 ((slCasimir σ).eigenspace c) (fun X w hw => by
      rw [Module.End.mem_eigenspace_iff] at hw ⊢
      have := LinearMap.congr_fun (slCasimir_commute σ X) w
      simp only [Module.End.mul_apply] at this
      rw [← this, hw, map_smul]) with h | h
  · exact absurd h (Module.End.hasEigenvalue_iff.mp hc)
  · ext w
    have hw : w ∈ (slCasimir σ).eigenspace c := h ▸ Submodule.mem_top
    rw [Module.End.mem_eigenspace_iff] at hw
    simp [hw]

variable (n p : ℕ) {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- On a `(𝔰𝔩_n(ℂ), S(U(p) × U(n - p)))`-module, the Casimir operator commutes with `K`. -/
theorem slCasimir_commute_specialUnitaryCompact
    {ρ : Representation ℂ (specialUnitaryCompact n p) V} {π : sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V}
    (hGK : IsSpecialUnitaryGKModule n p ρ π) (k : specialUnitaryCompact n p) (v : V) :
    ρ k (slCasimir π v) = slCasimir π (ρ k v) := by
  have hk : star ((k : Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
      ((k : Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = 1 :=
    Unitary.star_mul_self_of_mem (k : Matrix.specialUnitaryGroup (Fin n) ℂ).2.1
  have hc : ∀ (X : sl (Fin n) ℂ) (w : V), ρ k (π X w) = π (slConj _ _ hk X) (ρ k w) :=
    fun X w => hGK.2.2.2 k X _ rfl w
  rw [← LinearMap.congr_fun (slCasimir_conj π _ _ hk) (ρ k v)]
  simp only [slCasimir, casimirOperator, LinearMap.sum_apply, Module.End.mul_apply, map_sum, hc]

end SpecialUnitary

/-! ## The cochain statement and the reduction -/

/-- **Vanishing of relative cochains outside degree `p (n - p)` when the Casimir scalars
agree.** Let `(ρ, π)` be an irreducible admissible unitarizable
`(𝔰𝔩_n(ℂ), S(U(p) × U(n - p)))`-module and `σ` an irreducible finite-dimensional
representation of `𝔰𝔩_n(ℂ)` of regular highest weight, on which the Casimir operator
`slCasimir` of `𝔰𝔩_n(ℂ)` (for the trace form) acts by the same scalar `c`. Then the relative
cochains `C^i(𝔤, 𝔨; V ⊗ F) = Hom_𝔨(Λ^i(𝔤/𝔨), V ⊗ F)` are `0` in every degree `i ≠ p (n - p)`.

When the Casimir scalars agree, Vogan–Zuckerman 1984, Proposition 5.4(c), gives
`H^*(𝔤, 𝔨; V ⊗ F) ≅ Hom_𝔨(Λ^* 𝔭, V ⊗ F)`, `𝔭 = 𝔤/𝔨`, degree by degree (the differentials
of the relative complex vanish), so `C^i ≅ H^i(𝔤, 𝔨; V ⊗ F)`; by Theorems 5.5 and 5.6 of
the same paper, a nonzero `H^*` forces `V ≅ A_𝔮(λ)` with `𝔩` a compact Cartan subalgebra
for regular coefficients, and `H^*` is then concentrated in degree
`dim(𝔲 ∩ 𝔭) = p (n - p)`. -/
def SpecialUnitaryRegularCochainVanishingStatement : Prop :=
  ∀ (n p : ℕ), p ≤ n →
  ∀ {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (specialUnitaryCompact n p) V)
    (π : sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V),
    IsSpecialUnitaryGKModule n p ρ π → IsIrreducibleGKModule ρ π →
    IsAdmissibleGKModule ρ → IsSpecialUnitaryUnitarizable n p ρ π →
  ∀ {F : Type} [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    (σ : sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ F),
    IsIrreducibleLieRepresentation σ → HasRegularHighestWeight n σ →
  ∀ c : ℂ, slCasimir π = c • (1 : Module.End ℂ V) → slCasimir σ = c • (1 : Module.End ℂ F) →
  ∀ i : ℕ, i ≠ p * (n - p) →
    relativeCochains (lieTensorRepresentation π σ) (specialUnitaryCompactLie n p) i = ⊥

/-- **Reduction of `SpecialUnitaryRegularVanishingStatement` to the cochain statement.**
The Casimir operator acts on `F` by a scalar `c` (Schur), and `Ω_π - c` is `0` or bijective
on the irreducible `(𝔤, K)`-module `V`. If it is `0`, the relative cochains vanish outside
degree `p (n - p)` by `SpecialUnitaryRegularCochainVanishingStatement`; if it is bijective,
all of `H^*(𝔤, 𝔨; V ⊗ F)` vanishes by Wigner's lemma. -/
theorem specialUnitaryRegularVanishing_of_cochainVanishing
    (hD : SpecialUnitaryRegularCochainVanishingStatement) :
    SpecialUnitaryRegularVanishingStatement := by
  intro n p hp V _ _ ρ π hGK hirr hadm hunit F _ _ _ σ hσ hreg i hi
  obtain ⟨c, hc⟩ := exists_slCasimir_eq_smul_one hσ
  have hρ : ∀ (k : specialUnitaryCompact n p) (v : V),
      ρ k ((slCasimir π - c • (1 : Module.End ℂ V)) v) =
        (slCasimir π - c • (1 : Module.End ℂ V)) (ρ k v) := by
    intro k v
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub,
      map_smul, slCasimir_commute_specialUnitaryCompact n p hGK k v]
  have hπ : ∀ (X : sl (Fin n) ℂ) (v : V),
      π X ((slCasimir π - c • (1 : Module.End ℂ V)) v) =
        (slCasimir π - c • (1 : Module.End ℂ V)) (π X v) := by
    intro X v
    have := LinearMap.congr_fun (slCasimir_commute π X) v
    simp only [Module.End.mul_apply] at this
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub,
      map_smul, this]
  rcases eq_zero_or_bijective_of_commute hirr _ hρ hπ with h0 | hbij
  · exact subsingleton_relativeLieAlgebraCohomology_of_relativeCochains_eq_bot _ _ _
      (hD n p hp ρ π hGK hirr hadm hunit σ hσ hreg c (sub_eq_zero.mp h0) hc i hi)
  · have hsym := sum_slCasimir_tmul_symm (𝕜 := ℂ) (m := Fin n)
    have hinv := sum_slCasimir_lie_tmul (𝕜 := ℂ) (m := Fin n)
    have hD' := bijective_casimirDifference (slCasimirLeft ℂ (Fin n)) (slCasimirRight ℂ (Fin n))
      π σ hc hbij
    exact subsingleton_relativeLieAlgebraCohomology_of_bijective hsym hinv π σ
      (specialUnitaryCompactLie n p) hD' i

end Langlands.Archimedean
