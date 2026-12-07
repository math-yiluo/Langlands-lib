import Langlands.Representation.RealReductive.LieAlgebra
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Topology.Algebra.Constructions

/-! # Parabolic pairs of real reductive groups

For a linear real reductive group `R : RealReductiveGroup 𝔸 G`, a parabolic pair is described
by its split component `𝔞` and an element `H₀` of the open chamber of `𝔞` that defines the
positive roots (Wallach 1988, §2.2, printed pp. 48–51; Knapp 1986, Ch. V, printed
pp. 132–133). The module defines the restricted roots of `𝔞` and their root spaces, the
positive roots, the half-sum `ρ`, the trace form, the nilradicals `𝔫` and `𝔫̄`, the
subgroups `Z_G(A)` and `M = ⁰Z_G(A)` of `G`, the normalizer of `𝔞` in `K` with its action on
`𝔞`, roots and parameters, the length of a Weyl element, the complexified dual `𝔞*_ℂ`
with its normed space structure, the translates of the positive cone and the affine root
hyperplanes of `𝔞*_ℂ`.
-/

noncomputable section

namespace Langlands.RealReductive

open Langlands.Shimura

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

section Adjoint

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

namespace RealReductiveGroup

/-- The adjoint action `Ad(g) X = g X g⁻¹` of `G` on `𝔸`, computed in `𝔸` through
`toUnits`. -/
def ad (g : G) : 𝔸 →ₗ[ℝ] 𝔸 :=
  (LinearMap.mulLeft ℝ ((R.toUnits g : 𝔸ˣ) : 𝔸)).comp
    (LinearMap.mulRight ℝ (((R.toUnits g)⁻¹ : 𝔸ˣ) : 𝔸))

theorem ad_apply (g : G) (X : 𝔸) :
    R.ad g X = ((R.toUnits g : 𝔸ˣ) : 𝔸) * X * (((R.toUnits g)⁻¹ : 𝔸ˣ) : 𝔸) := by
  simp [ad, mul_assoc]

theorem ad_mul (g h : G) (X : 𝔸) : R.ad (g * h) X = R.ad g (R.ad h X) := by
  simp only [ad_apply, map_mul, mul_inv_rev, Units.val_mul, mul_assoc]

theorem ad_one (X : 𝔸) : R.ad 1 X = X := by
  simp [ad_apply]

end RealReductiveGroup

/-- The trace form `B(X, Y) = Tr_{𝔸/ℝ}(L_{X Y})` of `𝔸`. For a positive involution `†`, it
is positive definite on the `†`-fixed vectors, in particular on a split component. -/
def traceForm (X Y : 𝔸) : ℝ :=
  LinearMap.trace ℝ 𝔸 (LinearMap.mulLeft ℝ (X * Y))

end Adjoint

section Parabolic

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **A parabolic pair** of `R` (Wallach 1988, §2.2.1–2.2.7, printed pp. 48–51; Knapp 1986,
Ch. V, printed pp. 132–133), given by its split component and a regular element.

* `splitPart` is the split component `𝔞`: a commuting subspace of `R.lieAlgebra` of
  `†`-fixed vectors (so `𝔞 ⊆ 𝔭` for the Cartan involution `X ↦ -X†`) that contains every
  `†`-fixed `X ∈ 𝔤` commuting with the centralizer `𝔷_𝔤(𝔞)`; that is, `𝔞` is the split part
  `𝔷(𝔩) ∩ 𝔭` of the centre of the Levi factor `𝔩 = 𝔷_𝔤(𝔞)`.
* `regular` is an element `H₀ ∈ 𝔞` whose centralizer in `𝔤` is `𝔷_𝔤(𝔞)`, so that no
  restricted root of `𝔞` vanishes at `H₀`. The positive roots are those positive at `H₀`.

The parabolic subalgebra is `𝔩 ⊕ 𝔫`, with `𝔫` the sum of the positive root spaces
(`ParabolicPair.nilradical`). Elements `H₀` of the same open chamber of `𝔞` give the same
parabolic subgroup. -/
structure ParabolicPair (R : RealReductiveGroup 𝔸 G) where
  /-- The split component `𝔞`. -/
  splitPart : Submodule ℝ 𝔸
  splitPart_le : splitPart ≤ R.lieAlgebra.toSubmodule
  /-- `𝔞` consists of `†`-fixed vectors. -/
  dagger_eq : ∀ X ∈ splitPart, R.dagger X = X
  /-- `𝔞` is commutative. -/
  commute : ∀ X ∈ splitPart, ∀ Y ∈ splitPart, X * Y = Y * X
  /-- `𝔞` is the whole split part of the centre of its centralizer `𝔷_𝔤(𝔞)`. -/
  mem_splitPart : ∀ X ∈ R.lieAlgebra, R.dagger X = X →
    (∀ Y ∈ R.lieAlgebra, (∀ H ∈ splitPart, H * Y = Y * H) → X * Y = Y * X) → X ∈ splitPart
  /-- The regular element `H₀`. -/
  regular : 𝔸
  regular_mem : regular ∈ splitPart
  /-- The centralizer of `H₀` in `𝔤` is the centralizer of `𝔞`. -/
  regular_spec : ∀ Y ∈ R.lieAlgebra, regular * Y = Y * regular →
    ∀ H ∈ splitPart, H * Y = Y * H

namespace ParabolicPair

variable {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

/-- The regular element `H₀` as an element of `𝔞`. -/
def regularElement : P.splitPart :=
  ⟨P.regular, P.regular_mem⟩

/-! ### Restricted roots -/

/-- The restricted root space `𝔤_α = {Y ∈ 𝔤 | H Y - Y H = α(H) Y for all H ∈ 𝔞}` of a real
linear form `α` on `𝔞` (Wallach 1988, §2.1.6, printed p. 44; Knapp 1986, Ch. V, printed
p. 132). -/
def rootSpace (α : Module.Dual ℝ P.splitPart) : Submodule ℝ 𝔸 :=
  R.lieAlgebra.toSubmodule ⊓
    ⨅ H : P.splitPart, LinearMap.ker
      (LinearMap.mulLeft ℝ (H : 𝔸) - LinearMap.mulRight ℝ (H : 𝔸) - α H • LinearMap.id)

/-- `α` is a restricted root of `𝔞`: `α ≠ 0` and `𝔤_α ≠ 0`. -/
def IsRoot (α : Module.Dual ℝ P.splitPart) : Prop :=
  α ≠ 0 ∧ P.rootSpace α ≠ ⊥

/-- A reduced root: a root `α` such that `α / 2` is not a root. -/
def IsReducedRoot (α : Module.Dual ℝ P.splitPart) : Prop :=
  P.IsRoot α ∧ ¬ P.IsRoot ((1 / 2 : ℝ) • α)

/-- The positive roots: the roots `α` with `α(H₀) > 0`. -/
def positiveRoots : Set (Module.Dual ℝ P.splitPart) :=
  {α | P.IsRoot α ∧ 0 < α P.regularElement}

/-- The negative roots: the roots `α` with `α(H₀) < 0`. -/
def negativeRoots : Set (Module.Dual ℝ P.splitPart) :=
  {α | P.IsRoot α ∧ α P.regularElement < 0}

/-- **The half-sum of positive roots with multiplicities**,
`ρ = ½ ∑_{α > 0} (dim 𝔤_α) α` (Knapp 1986, Ch. VII, printed p. 168). -/
def rho : Module.Dual ℝ P.splitPart :=
  (1 / 2 : ℝ) • ∑ᶠ (α : Module.Dual ℝ P.splitPart) (_ : α ∈ P.positiveRoots),
    (Module.finrank ℝ (P.rootSpace α) : ℝ) • α

/-- The nilradical `𝔫 = ⊕_{α > 0} 𝔤_α` of the parabolic subalgebra. -/
def nilradical : Submodule ℝ 𝔸 :=
  ⨆ (α : Module.Dual ℝ P.splitPart) (_ : α ∈ P.positiveRoots), P.rootSpace α

/-- The opposite nilradical `𝔫̄ = ⊕_{α < 0} 𝔤_α`. -/
def oppositeNilradical : Submodule ℝ 𝔸 :=
  ⨆ (α : Module.Dual ℝ P.splitPart) (_ : α ∈ P.negativeRoots), P.rootSpace α

/-- `H ∈ 𝔞` is dual to the linear form `α` for the trace form: `B(H, H') = α(H')` for every
`H' ∈ 𝔞`. For a root `α`, the real multiples of this `H` are the multiples of the coroot
`α^∨`. -/
def IsTraceDual (α : Module.Dual ℝ P.splitPart) (H : P.splitPart) : Prop :=
  ∀ H' : P.splitPart, traceForm (H : 𝔸) (H' : 𝔸) = α H'

/-! ### The subgroups `Z_G(A)` and `M` -/

/-- The centralizer `Z_G(A) = {g ∈ G | Ad(g) H = H for H ∈ 𝔞}` of the split component
(Wallach 1988, §2.2.4 and §2.2.6, printed pp. 49–50, the group `M_F`). -/
def leviSubgroup : Subgroup G where
  carrier := {g | ∀ H ∈ P.splitPart, R.ad g H = H}
  mul_mem' {g h} hg hh H hH := by
    rw [R.ad_mul, hh H hH, hg H hH]
  one_mem' H _ := R.ad_one H
  inv_mem' {g} hg H hH := by
    conv_lhs => rw [← hg H hH]
    rw [← R.ad_mul, inv_mul_cancel, R.ad_one]

theorem mem_leviSubgroup {g : G} : g ∈ P.leviSubgroup ↔ ∀ H ∈ P.splitPart, R.ad g H = H :=
  Iff.rfl

/-- **The group `M = ⁰Z_G(A)`** (Wallach 1988, §2.2.2, printed p. 48): the elements `m` of
`Z_G(A)` with `χ(m)² = 1` for every continuous homomorphism `χ : Z_G(A) → ℝˣ`. -/
def zeroLeviSubgroup : Subgroup G where
  carrier := {g | ∃ hg : g ∈ P.leviSubgroup,
    ∀ χ : P.leviSubgroup →* ℝˣ, Continuous χ → χ ⟨g, hg⟩ ^ 2 = 1}
  mul_mem' {g h} := by
    rintro ⟨hg, hg'⟩ ⟨hh, hh'⟩
    refine ⟨P.leviSubgroup.mul_mem hg hh, fun χ hχ => ?_⟩
    have e : (⟨g * h, P.leviSubgroup.mul_mem hg hh⟩ : P.leviSubgroup) = ⟨g, hg⟩ * ⟨h, hh⟩ := rfl
    rw [e, map_mul, mul_pow, hg' χ hχ, hh' χ hχ, one_mul]
  one_mem' := ⟨P.leviSubgroup.one_mem, fun χ _ => by
    have e : (⟨1, P.leviSubgroup.one_mem⟩ : P.leviSubgroup) = 1 := rfl
    rw [e, map_one, one_pow]⟩
  inv_mem' {g} := by
    rintro ⟨hg, hg'⟩
    refine ⟨P.leviSubgroup.inv_mem hg, fun χ hχ => ?_⟩
    have e : (⟨g⁻¹, P.leviSubgroup.inv_mem hg⟩ : P.leviSubgroup) = (⟨g, hg⟩)⁻¹ := rfl
    rw [e, map_inv, inv_pow, hg' χ hχ, inv_one]

/-! ### Weyl elements -/

/-- The normalizer `N_K(𝔞) = {k ∈ K | Ad(k) 𝔞 = 𝔞}` of the split component in the maximal
compact subgroup `K` (Wallach 1988, §2.1.10, printed p. 47; Knapp 1986, Ch. VII, printed
p. 174). Its elements represent the Weyl elements `w`. -/
def weylNormalizer : Subgroup G where
  carrier := {k | k ∈ R.maximalCompact ∧
    ∀ H ∈ P.splitPart, R.ad k H ∈ P.splitPart ∧ R.ad k⁻¹ H ∈ P.splitPart}
  mul_mem' {g h} hg hh := by
    refine ⟨R.maximalCompact.mul_mem hg.1 hh.1, fun H hH => ⟨?_, ?_⟩⟩
    · rw [R.ad_mul]
      exact (hg.2 _ (hh.2 H hH).1).1
    · rw [mul_inv_rev, R.ad_mul]
      exact (hh.2 _ (hg.2 H hH).2).2
  one_mem' := ⟨R.maximalCompact.one_mem, fun H hH => by simpa [R.ad_one] using hH⟩
  inv_mem' {g} hg := ⟨R.maximalCompact.inv_mem hg.1, fun H hH => by
    simpa [inv_inv, and_comm] using hg.2 H hH⟩

theorem mem_weylNormalizer {k : G} : k ∈ P.weylNormalizer ↔ k ∈ R.maximalCompact ∧
    ∀ H ∈ P.splitPart, R.ad k H ∈ P.splitPart ∧ R.ad k⁻¹ H ∈ P.splitPart :=
  Iff.rfl

/-- The action `H ↦ Ad(w)⁻¹ H` of a Weyl element on `𝔞`. A linear form `ν` on `𝔞` is moved to
`w ν = ν ∘ Ad(w)⁻¹` (Knapp 1986, Ch. VII, (7.12), printed p. 174). -/
def weylAction (w : P.weylNormalizer) : P.splitPart →ₗ[ℝ] P.splitPart :=
  (R.ad (w : G)⁻¹).restrict fun H hH => ((P.mem_weylNormalizer.mp w.2).2 H hH).2

theorem coe_weylAction (w : P.weylNormalizer) (H : P.splitPart) :
    (P.weylAction w H : 𝔸) = R.ad (w : G)⁻¹ H :=
  rfl

/-- The action `w α = α ∘ Ad(w)⁻¹` of a Weyl element on real linear forms on `𝔞`. -/
def weylDual (w : P.weylNormalizer) (α : Module.Dual ℝ P.splitPart) :
    Module.Dual ℝ P.splitPart :=
  α ∘ₗ P.weylAction w

/-- **The length of a Weyl element**: the number of positive reduced roots `α` with `w α`
negative (for the minimal parabolic and `w` in the Weyl group of the restricted roots, as for
connected `G`, the length `l(w)` of Knapp 1986, Proposition 7.10 and its remarks, printed
p. 182). -/
def length (w : P.weylNormalizer) : ℕ :=
  Set.ncard {α | P.IsReducedRoot α ∧ 0 < α P.regularElement ∧
    P.weylDual w α P.regularElement < 0}

theorem conj_mem_leviSubgroup {k x : G} (hk : k ∈ P.weylNormalizer)
    (hx : x ∈ P.leviSubgroup) : k⁻¹ * x * k ∈ P.leviSubgroup := by
  intro H hH
  have h1 : R.ad k H ∈ P.splitPart := ((P.mem_weylNormalizer.mp hk).2 H hH).1
  rw [R.ad_mul, R.ad_mul, hx _ h1, ← R.ad_mul, inv_mul_cancel, R.ad_one]

/-- Conjugation `x ↦ k⁻¹ x k` by an element of `N_K(𝔞)`, as an endomorphism of `Z_G(A)`. -/
def leviConj {k : G} (hk : k ∈ P.weylNormalizer) : P.leviSubgroup →* P.leviSubgroup :=
  MonoidHom.mk' (fun x => ⟨k⁻¹ * x * k, P.conj_mem_leviSubgroup hk x.2⟩) fun a b => by
    ext
    simp only [Subgroup.coe_mul]
    group

/-- `M` is stable under conjugation by `N_K(𝔞)`. -/
theorem conj_mem_zeroLeviSubgroup {k m : G} (hk : k ∈ P.weylNormalizer)
    (hm : m ∈ P.zeroLeviSubgroup) : k⁻¹ * m * k ∈ P.zeroLeviSubgroup := by
  obtain ⟨hm, hm'⟩ := hm
  refine ⟨P.conj_mem_leviSubgroup hk hm, fun χ hχ => ?_⟩
  have hc : Continuous (P.leviConj hk) :=
    Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).mul continuous_const) _
  exact hm' (χ.comp (P.leviConj hk)) (hχ.comp hc)

/-! ### The complexified dual `𝔞*_ℂ` -/

/-- **The complexified dual `𝔞*_ℂ`** of the split component: the real linear maps `𝔞 → ℂ`,
a complex vector space of dimension `dim 𝔞`. Its norm is transported from `ℂ^{dim 𝔞}`
through a basis of `𝔞`; all norms on it are equivalent, so the topology and the complex
manifold structure do not depend on that basis. -/
def ComplexDual : Type u :=
  P.splitPart →ₗ[ℝ] ℂ

instance : AddCommGroup P.ComplexDual :=
  inferInstanceAs (AddCommGroup (P.splitPart →ₗ[ℝ] ℂ))

instance : Module ℂ P.ComplexDual :=
  inferInstanceAs (Module ℂ (P.splitPart →ₗ[ℝ] ℂ))

instance : FunLike P.ComplexDual P.splitPart ℂ :=
  inferInstanceAs (FunLike (P.splitPart →ₗ[ℝ] ℂ) P.splitPart ℂ)

instance : LinearMapClass P.ComplexDual ℝ P.splitPart ℂ :=
  inferInstanceAs (LinearMapClass (P.splitPart →ₗ[ℝ] ℂ) ℝ P.splitPart ℂ)

/-- Coordinates of `𝔞*_ℂ`: the values on the basis `Module.finBasis ℝ 𝔞`. -/
def ComplexDual.coordinates :
    P.ComplexDual ≃ₗ[ℂ] (Fin (Module.finrank ℝ P.splitPart) → ℂ) :=
  ((Module.finBasis ℝ P.splitPart).constr ℂ).symm

instance : NormedAddCommGroup P.ComplexDual :=
  NormedAddCommGroup.induced P.ComplexDual (Fin (Module.finrank ℝ P.splitPart) → ℂ)
    (ComplexDual.coordinates P).toLinearMap (ComplexDual.coordinates P).injective

instance : NormedSpace ℂ P.ComplexDual :=
  NormedSpace.induced ℂ P.ComplexDual (Fin (Module.finrank ℝ P.splitPart) → ℂ)
    (ComplexDual.coordinates P).toLinearMap

/-- A real linear form on `𝔞`, as an element of `𝔞*_ℂ`. -/
def ComplexDual.ofReal (α : Module.Dual ℝ P.splitPart) : P.ComplexDual :=
  Complex.ofRealCLM.toLinearMap ∘ₗ α

/-- The action `w ν = ν ∘ Ad(w)⁻¹` of a Weyl element on `𝔞*_ℂ` (Knapp 1986, Ch. VII, (7.12),
printed p. 174). -/
def weylParam (w : P.weylNormalizer) (ν : P.ComplexDual) : P.ComplexDual :=
  LinearMap.comp (show P.splitPart →ₗ[ℝ] ℂ from ν) (P.weylAction w)

/-- **A translate of the positive cone**: the parameters `ν` with `Re ν(H_α) > c` for every
positive root `α`, where `H_α ∈ 𝔞` is dual to `α` for the trace form. -/
def positiveConeTranslate (c : ℝ) : Set P.ComplexDual :=
  {ν | ∀ α ∈ P.positiveRoots, ∀ H : P.splitPart, P.IsTraceDual α H → c < (ν H).re}

/-- **An affine root hyperplane** `⟨ν, α^∨⟩ = c` of `𝔞*_ℂ`: the set `{ν | ν(H) = c}` for a
root `α`, a vector `H ∈ 𝔞` dual to `α` for the trace form and a complex number `c`. -/
def IsRootHyperplane (S : Set P.ComplexDual) : Prop :=
  ∃ α, P.IsRoot α ∧ ∃ H : P.splitPart, P.IsTraceDual α H ∧ ∃ c : ℂ, S = {ν | ν H = c}

/-- A locally finite family of affine root hyperplanes, given as a set of subsets of
`𝔞*_ℂ`. -/
def IsLocallyFiniteRootHyperplaneFamily (𝓗 : Set (Set P.ComplexDual)) : Prop :=
  (∀ S ∈ 𝓗, P.IsRootHyperplane S) ∧ LocallyFinite (fun S : 𝓗 => (S : Set P.ComplexDual))

end ParabolicPair

end Parabolic

end Langlands.RealReductive
