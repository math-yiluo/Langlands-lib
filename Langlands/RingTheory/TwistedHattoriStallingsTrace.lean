import Langlands.RingTheory.TwistedCocentre
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Finiteness.Basic

/-!
# The twisted Hattori–Stallings trace

Let `B` be a ring (associative, unital, not necessarily commutative) and `θ : B →+* B` a ring
endomorphism (in the applications an automorphism; invertibility is not used here). Modules are
left `B`-modules. A `θ`-semilinear endomorphism of `P` is an additive `φ : P → P` with
`φ (b • x) = θ b • φ x`; in Lean, `φ : P →ₛₗ[θ] P`.

For a finitely generated projective `P`, a *finite dual family* is a finite family
`x_i ∈ P`, `f_i ∈ Hom_B(P, B)` with `x = Σ_i f_i(x) • x_i` for every `x ∈ P`
(`Langlands.FiniteDualFamily`; one exists by `Langlands.FiniteDualFamily.nonempty`). The twisted
trace `tr_θ(φ)` is the class of `Σ_i f_i(φ(x_i))` in the twisted cocentre
`B_θ = Langlands.TwistedCocentre B θ`. The definition `Langlands.twistedTrace` uses one
family, chosen once for each module by `Langlands.FiniteDualFamily.choose`; that the class is
the same for every finite dual family is not proved in this file. For `θ = id` the trace is the Hattori–Stallings trace (Hattori 1965,
Stallings 1965, Bass 1976).

The file also contains two auxiliary items used by the statements on the trace:

* `Langlands.projective_span_singleton_of_isIdempotentElem`: for an idempotent `p`, the left
  ideal `B p = Submodule.span B {p}` is projective (it is a direct summand of `B`);
* `Langlands.IsExtensionOfScalars u ι`: a `u`-semilinear `ι : P → Q` exhibits the
  `B'`-module `Q` as the extension of scalars `B' ⊗_B P` along `u : B →+* B'`, by the
  universal property. Mathlib's tensor product is only defined over commutative rings.
-/

namespace Langlands

universe u v w u' w'

section DualFamily

variable (B : Type u) [Ring B] (P : Type v) [AddCommGroup P] [Module B P]

/-- A finite dual family of a left `B`-module `P`: elements `vec i ∈ P` and `B`-linear forms
`coord i : P → B`, indexed by `Fin card`, with `x = Σ_i coord i x • vec i` for every `x ∈ P`.
Such a family exists exactly when `P` is finitely generated and projective (dual basis
lemma). -/
structure FiniteDualFamily where
  /-- The number of members of the family. -/
  card : ℕ
  /-- The elements `x_i` of `P`. -/
  vec : Fin card → P
  /-- The linear forms `f_i : P → B`. -/
  coord : Fin card → (P →ₗ[B] B)
  /-- Every `x` is `Σ_i f_i(x) • x_i`. -/
  sum_coord_smul : ∀ x : P, ∑ i, coord i x • vec i = x

variable {B P}

/-- A finitely generated projective module has a finite dual family. -/
theorem FiniteDualFamily.nonempty [Module.Finite B P] [Module.Projective B P] :
    Nonempty (FiniteDualFamily B P) := by
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := B) (M := P)
  have hπ : LinearMap.range (Finsupp.linearCombination B s) = ⊤ := by
    rw [Finsupp.range_linearCombination, hs]
  obtain ⟨g, hg⟩ := (Finsupp.linearCombination B s).exists_rightInverse_of_surjective hπ
  refine ⟨⟨n, s, fun i => (Finsupp.lapply i).comp g, fun x => ?_⟩⟩
  have hx : Finsupp.linearCombination B s (g x) = x := by
    simpa using congrArg (fun F : P →ₗ[B] P => F x) hg
  conv_rhs => rw [← hx]
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (fun i => zero_smul B (s i))]
  rfl

variable (B P)

/-- The finite dual family of a finitely generated projective module used to define the
twisted trace, chosen once for each module. -/
noncomputable def FiniteDualFamily.choose [Module.Finite B P] [Module.Projective B P] :
    FiniteDualFamily B P :=
  Classical.choice FiniteDualFamily.nonempty

end DualFamily

section Trace

variable {B : Type u} [Ring B] {θ : B →+* B} {P : Type v} [AddCommGroup P] [Module B P]

/-- For a finite family `x_i ∈ P`, `f_i ∈ Hom_B(P, B)` and a `θ`-semilinear endomorphism `φ` of
`P`, the class of `Σ_i f_i(φ(x_i))` in the twisted cocentre `B_θ`. -/
def twistedTraceOfFamily {ι : Type w} [Fintype ι] (x : ι → P) (f : ι → (P →ₗ[B] B))
    (φ : P →ₛₗ[θ] P) : TwistedCocentre B θ :=
  TwistedCocentre.mk θ (∑ i, f i (φ (x i)))

/-- The twisted Hattori–Stallings trace `tr_θ(φ) ∈ B_θ` of a `θ`-semilinear endomorphism `φ` of
a finitely generated projective left `B`-module `P`: the class of `Σ_i f_i(φ(x_i))` for the
finite dual family `(x_i, f_i)` chosen by `FiniteDualFamily.choose`. -/
noncomputable def twistedTrace [Module.Finite B P] [Module.Projective B P] (φ : P →ₛₗ[θ] P) :
    TwistedCocentre B θ :=
  twistedTraceOfFamily (FiniteDualFamily.choose B P).vec (FiniteDualFamily.choose B P).coord φ

theorem twistedTrace_def [Module.Finite B P] [Module.Projective B P] (φ : P →ₛₗ[θ] P) :
    twistedTrace φ = TwistedCocentre.mk θ
      (∑ i, (FiniteDualFamily.choose B P).coord i (φ ((FiniteDualFamily.choose B P).vec i))) :=
  rfl

end Trace

section Idempotent

variable {B : Type u} [Ring B]

/-- For an idempotent `p`, the left ideal `B p = Submodule.span B {p}` is a projective left
`B`-module: `b ↦ b * p` is a retraction of `B` onto it. -/
theorem projective_span_singleton_of_isIdempotentElem {p : B} (hp : IsIdempotentElem p) :
    Module.Projective B (Submodule.span B {p}) := by
  let r : B →ₗ[B] Submodule.span B {p} :=
    { toFun := fun b => ⟨b * p, Submodule.smul_mem _ b (Submodule.mem_span_singleton_self p)⟩
      map_add' := fun a b => Subtype.ext (add_mul a b p)
      map_smul' := fun a b => Subtype.ext (mul_assoc a b p) }
  refine Module.Projective.of_split (Submodule.span B {p}).subtype r ?_
  ext ⟨y, hy⟩
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
  change b * p * p = b * p
  rw [mul_assoc, hp.eq]

end Idempotent

section ExtensionOfScalars

variable {B : Type u} [Ring B] {P : Type v} [AddCommGroup P] [Module B P]
  {B' : Type u'} [Ring B'] {Q : Type w'} [AddCommGroup Q] [Module B' Q]

/-- `ι : P → Q`, additive with `ι (b • x) = u b • ι x`, exhibits the left `B'`-module `Q` as the
extension of scalars `B' ⊗_B P` of `P` along the ring homomorphism `u : B →+* B'` (with
`ι x = 1 ⊗ x`): every `u`-semilinear map `h` from `P` to a left `B'`-module `M` is `g ∘ ι` for
exactly one `B'`-linear `g : Q → M`. The test modules `M` range over the universe of `B'` and
`Q`, which contains copies of both. -/
def IsExtensionOfScalars (u : B →+* B') (ι : P →ₛₗ[u] Q) : Prop :=
  ∀ (M : Type (max u' w')) [AddCommGroup M] [Module B' M] (h : P →ₛₗ[u] M),
    ∃! g : Q →ₗ[B'] M, ∀ x : P, g (ι x) = h x

end ExtensionOfScalars

end Langlands
