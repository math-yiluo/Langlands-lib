import Langlands.Representation.RealReductive.CompactCartan
import Langlands.Representation.RealReductive.Parabolic

/-!
# Roots, positive systems, Harish-Chandra parameters and Weyl quotients for a compact Cartan

For a linear real reductive group `R : RealReductiveGroup 𝔸 G` with Lie algebra
`𝔤 = R.lieAlgebra` and complexification `𝔤_ℂ = R.complexLieAlgebra = ℂ ⊗_ℝ 𝔤`, and a Lie
subalgebra `𝔟` of `𝔤` (in the applications `𝔟 = 𝔥 ∩ 𝔨` for an elliptic Cartan subalgebra `𝔥`,
and `𝔟 = 𝔥` for a compact one), this module defines, with forms `𝔟 →ₗ[ℝ] ℂ`:

* `R.rootSpace 𝔟 α`, `R.IsRoot 𝔟 α`, `R.IsCompactRoot 𝔟 α`: the root space
  `{Y ∈ 𝔤_ℂ | [1 ⊗ X, Y] = α(X) Y for X ∈ 𝔟}`, the nonzero forms with nonzero root space, and
  those whose root space lies in `𝔨_ℂ`;
* `R.IsRegularElement 𝔟 X₀`, `R.positiveRootsOf 𝔟 X₀`, `R.IsPositiveSystem 𝔟 Δ`,
  `IsSimpleRoot Δ α`, `rho Δ`: positive systems `{α root | Im α(X₀) > 0}` for regular `X₀`,
  simple roots and the half sum `ρ`;
* `R.IsCorootVector 𝔟 α H`, `R.corootVector 𝔟 α`, `R.rootPairing 𝔟 λ α`, `R.IsDominant`,
  `R.IsRegularParameter`, `R.rootReflection`: the pairing through the trace form;
* for a Lie subalgebra `𝔥` with `B = R.compactCartanSubgroup 𝔥`: `R.IsCharacterDifferential`,
  `R.IsAnalyticallyIntegral`, `R.IsHarishChandraParameter`;
* `weylQuotient S B = N_S(B)/Z_S(B)` for subgroups of any group, `R.compactWeylGroup 𝔥`,
  `R.ambientWeylGroup 𝔥`, the action `R.weylAct` on forms, `R.IsWeylConjugate`,
  `R.RegularParameterOrbit`, and `IsRealizedReflection`.

The module proves no structure theorem: neither the finiteness of the set of roots, nor the
existence and uniqueness of coroot vectors, nor that `N_G(B)` preserves `𝔥`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped TensorProduct

universe u v w

/-! ## Weyl quotients of subgroups of a group -/

section WeylQuotient

variable {Γ : Type w} [Group Γ]

/-- The normalizer `N_S(B) = S ∩ N(B)` of a subgroup `B` in a subgroup `S`. -/
def weylNormalizer (S B : Subgroup Γ) : Subgroup Γ :=
  S ⊓ Subgroup.normalizer (B : Set Γ)

/-- The conjugation action `N_S(B) →* Aut(B)` (Mathlib's `Subgroup.normalizerMonoidHom` on the
normalizer of `B`). -/
def weylConjugation (S B : Subgroup Γ) : weylNormalizer S B →* MulAut B :=
  B.normalizerMonoidHom.comp (Subgroup.inclusion inf_le_right)

/-- **The Weyl quotient `W(B : S) = N_S(B)/Z_S(B)`** (Knapp 1986, §IV.9, printed p. 101;
Knapp–Zuckerman 1982, Part I, §1, printed p. 394): the normalizer of `B` in `S` modulo the
kernel of its conjugation action on `B`, which is the centralizer `S ∩ Z(B)`
(`weylConjugation_ker`). -/
abbrev weylQuotient (S B : Subgroup Γ) : Type w :=
  weylNormalizer S B ⧸ (weylConjugation S B).ker

/-- The kernel of the conjugation action is the centralizer `Z_S(B) = S ∩ Z(B)`. -/
theorem weylConjugation_ker (S B : Subgroup Γ) :
    (weylConjugation S B).ker =
      (S ⊓ Subgroup.centralizer (B : Set Γ)).subgroupOf (weylNormalizer S B) := by
  rw [weylConjugation, ← MonoidHom.comap_ker, Subgroup.normalizerMonoidHom_ker]
  ext ⟨n, hnS, hnN⟩
  simp only [Subgroup.mem_comap, Subgroup.mem_subgroupOf, Subgroup.mem_inf]
  exact ⟨fun h => ⟨hnS, h⟩, fun h => h.2⟩

end WeylQuotient

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

namespace RealReductiveGroup

/-! ## Roots and positive systems -/

section Roots

variable (𝔟 : LieSubalgebra ℝ R.lieAlgebra)

/-- **The root space of a form `α : 𝔟 → ℂ`**: the `Y ∈ 𝔤_ℂ` with `[1 ⊗ X, Y] = α(X) Y` for
every `X ∈ 𝔟` (Knapp 1986, Chapter IX, printed p. 310). -/
def rootSpace (α : 𝔟 →ₗ[ℝ] ℂ) : Submodule ℂ R.complexLieAlgebra :=
  ⨅ X : 𝔟, LinearMap.ker
    (LieAlgebra.ad ℂ R.complexLieAlgebra ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)) -
      α X • LinearMap.id)

/-- `Y` lies in the root space of `α` if and only if `[1 ⊗ X, Y] = α(X) Y` for `X ∈ 𝔟`. -/
theorem mem_rootSpace {α : 𝔟 →ₗ[ℝ] ℂ} {Y : R.complexLieAlgebra} :
    Y ∈ R.rootSpace 𝔟 α ↔ ∀ X : 𝔟, ⁅(1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra), Y⁆ = α X • Y := by
  simp only [rootSpace, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    LieAlgebra.ad_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]

/-- **Roots**: nonzero forms with a nonzero root space. -/
def IsRoot (α : 𝔟 →ₗ[ℝ] ℂ) : Prop :=
  α ≠ 0 ∧ R.rootSpace 𝔟 α ≠ ⊥

/-- **Compact roots**: roots whose root space lies in `𝔨_ℂ = R.kAlgebra`. -/
def IsCompactRoot (α : 𝔟 →ₗ[ℝ] ℂ) : Prop :=
  R.IsRoot 𝔟 α ∧ R.rootSpace 𝔟 α ≤ R.kAlgebra.toSubmodule

/-- **Regular elements of `𝔟`**: `α(X₀) ≠ 0` for every root `α`. -/
def IsRegularElement (X₀ : 𝔟) : Prop :=
  ∀ α : 𝔟 →ₗ[ℝ] ℂ, R.IsRoot 𝔟 α → α X₀ ≠ 0

/-- The roots `α` with `Im α(X₀) > 0`. -/
def positiveRootsOf (X₀ : 𝔟) : Set (𝔟 →ₗ[ℝ] ℂ) :=
  {α | R.IsRoot 𝔟 α ∧ 0 < (α X₀).im}

/-- **Positive systems**: the sets of roots `{α root | Im α(X₀) > 0}` for a regular `X₀ ∈ 𝔟`
(the roots in the Weyl chamber of `X₀`; Knapp 1986, (9.49), printed p. 310). -/
def IsPositiveSystem (Δ : Set (𝔟 →ₗ[ℝ] ℂ)) : Prop :=
  ∃ X₀ : 𝔟, R.IsRegularElement 𝔟 X₀ ∧ Δ = R.positiveRootsOf 𝔟 X₀

/-- A positive system consists of roots. -/
theorem IsPositiveSystem.isRoot {Δ : Set (𝔟 →ₗ[ℝ] ℂ)} (h : R.IsPositiveSystem 𝔟 Δ)
    {α : 𝔟 →ₗ[ℝ] ℂ} (hα : α ∈ Δ) : R.IsRoot 𝔟 α := by
  obtain ⟨X₀, -, rfl⟩ := h
  exact hα.1

end Roots

/-- **Simple roots** of a set `Δ` of forms: the elements of `Δ` that are not the sum of two
elements of `Δ`. -/
def IsSimpleRoot {V : Type*} [AddCommGroup V] (Δ : Set V) (α : V) : Prop :=
  α ∈ Δ ∧ ∀ β ∈ Δ, ∀ γ ∈ Δ, α ≠ β + γ

/-- **The half sum `ρ_Δ = ½ Σ_{α ∈ Δ} α`** of a set of forms (`finsum`; for a positive system
the set is finite). -/
def rho {𝔟 : Type*} [AddCommGroup 𝔟] [Module ℝ 𝔟] (Δ : Set (𝔟 →ₗ[ℝ] ℂ)) : 𝔟 →ₗ[ℝ] ℂ :=
  (2⁻¹ : ℂ) • ∑ᶠ α ∈ Δ, α

/-! ## The pairing -/

section Pairing

variable (𝔟 : LieSubalgebra ℝ R.lieAlgebra)

/-- `H ∈ 𝔟` is a **coroot vector** of the form `α` if `−Tr(H X) = Im α(X)` for every `X ∈ 𝔟`
(`traceForm`, module `Langlands.Representation.RealReductive.Parabolic`). -/
def IsCorootVector (α : 𝔟 →ₗ[ℝ] ℂ) (H : 𝔟) : Prop :=
  ∀ X : 𝔟, -traceForm ((H : R.lieAlgebra) : 𝔸) ((X : R.lieAlgebra) : 𝔸) = (α X).im

open Classical in
/-- **The coroot vector `H_α`**: a coroot vector of `α` when one exists, and `0` otherwise. -/
def corootVector (α : 𝔟 →ₗ[ℝ] ℂ) : 𝔟 :=
  if h : ∃ H, R.IsCorootVector 𝔟 α H then h.choose else 0

/-- `corootVector α` is a coroot vector of `α` when `α` has one. -/
theorem isCorootVector_corootVector {α : 𝔟 →ₗ[ℝ] ℂ} (h : ∃ H, R.IsCorootVector 𝔟 α H) :
    R.IsCorootVector 𝔟 α (R.corootVector 𝔟 α) := by
  have e : R.corootVector 𝔟 α = h.choose := by simp [corootVector, h]
  rw [e]
  exact h.choose_spec

/-- **The pairing `⟨λ, α⟩ = Im λ(H_α)`**. -/
def rootPairing (lam α : 𝔟 →ₗ[ℝ] ℂ) : ℝ :=
  (lam (R.corootVector 𝔟 α)).im

/-- **Dominance**: `⟨λ, α⟩ ≥ 0` for every `α ∈ Δ`. -/
def IsDominant (Δ : Set (𝔟 →ₗ[ℝ] ℂ)) (lam : 𝔟 →ₗ[ℝ] ℂ) : Prop :=
  ∀ α ∈ Δ, 0 ≤ R.rootPairing 𝔟 lam α

/-- **Regular parameters**: `⟨λ, α⟩ ≠ 0` for every root `α`. -/
def IsRegularParameter (lam : 𝔟 →ₗ[ℝ] ℂ) : Prop :=
  ∀ α : 𝔟 →ₗ[ℝ] ℂ, R.IsRoot 𝔟 α → R.rootPairing 𝔟 lam α ≠ 0

/-- **The root reflection** `s_α X = X − 2 (Im α(X) / Im α(H_α)) H_α` of `𝔟`. -/
def rootReflection (α : 𝔟 →ₗ[ℝ] ℂ) : 𝔟 →ₗ[ℝ] 𝔟 :=
  LinearMap.id -
    (2 / (α (R.corootVector 𝔟 α)).im) • (Complex.imLm.comp α).smulRight (R.corootVector 𝔟 α)

theorem rootReflection_apply (α : 𝔟 →ₗ[ℝ] ℂ) (X : 𝔟) :
    R.rootReflection 𝔟 α X =
      X - (2 / (α (R.corootVector 𝔟 α)).im * (α X).im) • R.corootVector 𝔟 α := by
  simp [rootReflection, mul_smul]

end Pairing

/-! ## Characters of the compact Cartan subgroup and Harish-Chandra parameters -/

section Parameters

variable (𝔥 : LieSubalgebra ℝ R.lieAlgebra)

/-- **The differential of a character** `ξ` of `B = R.compactCartanSubgroup 𝔥` is `ν` if
`ξ(exp X) = e^{ν(X)}` for every `X ∈ 𝔥` with `exp X ∈ B` (for a compact Cartan subalgebra,
`exp 𝔥 ⊆ B`). -/
def IsCharacterDifferential (ξ : R.compactCartanSubgroup 𝔥 →* ℂˣ) (ν : 𝔥 →ₗ[ℝ] ℂ) : Prop :=
  ∀ (X : 𝔥) (b : R.compactCartanSubgroup 𝔥), (b : G) = R.exp (X : R.lieAlgebra) →
    ((ξ b : ℂˣ) : ℂ) = Complex.exp (ν X)

/-- **Analytically integral forms** `dX^*(B)`: the differentials of the continuous characters of
`B = R.compactCartanSubgroup 𝔥`. -/
def IsAnalyticallyIntegral (ν : 𝔥 →ₗ[ℝ] ℂ) : Prop :=
  ∃ ξ : R.compactCartanSubgroup 𝔥 →* ℂˣ, Continuous ξ ∧ R.IsCharacterDifferential 𝔥 ξ ν

/-- **Harish-Chandra parameters** (Knapp 1986, §XII.7, printed p. 460; Harish-Chandra 1966,
§1, printed p. 3): `λ − ρ_Δ` is analytically integral for some positive system `Δ` of the roots
of `𝔥` making `λ` dominant. -/
def IsHarishChandraParameter (lam : 𝔥 →ₗ[ℝ] ℂ) : Prop :=
  ∃ Δ : Set (𝔥 →ₗ[ℝ] ℂ), R.IsPositiveSystem 𝔥 Δ ∧ R.IsDominant 𝔥 Δ lam ∧
    R.IsAnalyticallyIntegral 𝔥 (lam - rho Δ)

/-! ## Weyl groups and their action on forms -/

/-- **The compact Weyl group `W(B : G⁰) = N_{G⁰}(B)/Z_{G⁰}(B)`** of
`B = R.compactCartanSubgroup 𝔥`, the Weyl group of Harish-Chandra's character formula. -/
abbrev compactWeylGroup : Type v :=
  weylQuotient (Subgroup.connectedComponentOfOne G) (R.compactCartanSubgroup 𝔥)

/-- **The action of `n ∈ G` on forms**, `(n · λ)(X) = λ(Ad(n)⁻¹ X)`, for an `n` such that
`Ad(n)⁻¹` maps `𝔥` into itself (for instance an element of the normalizer of `B`, when `𝔥` is
a compact Cartan subalgebra). -/
def weylAct (n : G) (hn : ∀ X ∈ 𝔥, R.adjoint n⁻¹ X ∈ 𝔥) (lam : 𝔥 →ₗ[ℝ] ℂ) : 𝔥 →ₗ[ℝ] ℂ where
  toFun X := lam ⟨R.adjoint n⁻¹ X, hn X X.2⟩
  map_add' X Y := by
    rw [← map_add]
    congr 1
    ext
    simp
  map_smul' c X := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    ext
    simp

/-- `(n · λ)(X) = λ(Ad(n)⁻¹ X)`. -/
theorem weylAct_apply (n : G) (hn : ∀ X ∈ 𝔥, R.adjoint n⁻¹ X ∈ 𝔥) (lam : 𝔥 →ₗ[ℝ] ℂ)
    (X : 𝔥) : R.weylAct 𝔥 n hn lam X = lam ⟨R.adjoint n⁻¹ X, hn X X.2⟩ :=
  rfl

/-- **Weyl conjugate forms**: `λ' = n · λ` for some `n ∈ N_{G⁰}(B)`. -/
def IsWeylConjugate (lam lam' : 𝔥 →ₗ[ℝ] ℂ) : Prop :=
  ∃ n ∈ weylNormalizer (Subgroup.connectedComponentOfOne G) (R.compactCartanSubgroup 𝔥),
    ∃ hn : ∀ X ∈ 𝔥, R.adjoint n⁻¹ X ∈ 𝔥, lam' = R.weylAct 𝔥 n hn lam

/-- **The regular Harish-Chandra parameters modulo `W(B : G⁰)`**: the quotient of the regular
Harish-Chandra parameters by `IsWeylConjugate`. -/
def RegularParameterOrbit : Type u :=
  Quot fun (a b : {lam : 𝔥 →ₗ[ℝ] ℂ //
      R.IsHarishChandraParameter 𝔥 lam ∧ R.IsRegularParameter 𝔥 lam}) =>
    R.IsWeylConjugate 𝔥 a b

end Parameters

/-- **The ambient Weyl group `W(B : G) = N_G(B)/Z_G(B)`** for a Lie subalgebra `𝔥` of the Lie
algebra of the identity component, `B` the image in `G` of the compact Cartan subgroup
`R.identityComponent.compactCartanSubgroup 𝔥` of `G⁰`. -/
abbrev ambientWeylGroup (𝔥 : LieSubalgebra ℝ R.identityComponent.lieAlgebra) : Type v :=
  weylQuotient (⊤ : Subgroup G)
    ((R.identityComponent.compactCartanSubgroup 𝔥).map
      (Subgroup.connectedComponentOfOne G).subtype)

/-- **Realized reflections**: for a real reductive group `R'` on the same algebra `𝔸` and a
form `α` on a Lie subalgebra `𝔟` of `𝔤`, some `h` in the group of `R'` acts on `𝔟` by
conjugation in `𝔸` as the root reflection `s_α`: `h X h⁻¹ = s_α X` for `X ∈ 𝔟`. -/
def IsRealizedReflection {G' : Type*} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
    (R' : RealReductiveGroup 𝔸 G') (𝔟 : LieSubalgebra ℝ R.lieAlgebra)
    (α : 𝔟 →ₗ[ℝ] ℂ) : Prop :=
  ∃ h : G', ∀ X : 𝔟,
    ((R'.toUnits h : 𝔸ˣ) : 𝔸) * ((X : R.lieAlgebra) : 𝔸) * (((R'.toUnits h)⁻¹ : 𝔸ˣ) : 𝔸) =
      ((R.rootReflection 𝔟 α X : R.lieAlgebra) : 𝔸)

end RealReductiveGroup

end Langlands.RealReductive
