# Two-sided ideals and traces on simple and semisimple modules

The module `Langlands.Algebra.SimpleModuleIsolatedTrace` (namespace
`Langlands.Algebra.SimpleModuleIsolation`) proves three facts of finite-dimensional
algebra over a field `k`. Throughout, `R` is a `k`-algebra (a ring with `Algebra k R`)
and the modules are `R`-modules whose `k`-structure is compatible (`IsScalarTower k R _`).
They are used to compare traces of Hecke operators on finite-dimensional Hecke modules
when the operators isolate a single simple constituent.

## Statements

**The image of `R` in `End_k(σ)`.** For an `R`-module `σ`, `image k R σ` is the
`k`-subalgebra of `End_k(σ)` given by the range of `r ↦ (v ↦ r • v)`
(`Algebra.lsmul`). `image_smul` says this algebra acts on `σ` through `R`, and
`isSimpleModule_image` says that `σ` is simple over it when it is simple over `R`.

**`isSimpleRing_image`.** If `σ` is a finite-dimensional simple `R`-module, then
`image k R σ` is a simple ring (`IsSimpleRing`): its only two-sided ideals are `0` and the
whole ring.

**`smul_eq_zero_of_mem`.** Let `σ` be a finite-dimensional simple `R`-module and `I` a
two-sided ideal of `R` (`TwoSidedIdeal R`) that contains every element annihilating `σ` and
does not contain `1`. Then every element of `I` annihilates `σ`.

**`trace_eq_mul_trace_of_isolated`.** Let `B` be a finite-dimensional `R`-module that is
semisimple (`IsSemisimpleModule R B`) and `P` an `R`-module. Let `x, y ∈ R` and `c ∈ k`
satisfy:

- `tr_k(x | P) = c · tr_k(y | P)` (traces are `LinearMap.trace`; no finiteness of `P` is
  assumed, and `P` is finite dimensional as soon as it is isomorphic to a submodule of `B`);
- for every simple `R`-submodule `σ ⊆ B` that is not isomorphic to `P`, both `x` and `y`
  act as zero on `σ`.

Then `tr_k(x | B) = c · tr_k(y | B)`.

## Origin

These are standard consequences of the Wedderburn–Artin theory of semisimple rings
(for example N. Bourbaki, *Algèbre*, Ch. VIII, or S. Lang, *Algebra*, XVII §3); the module
states them in the form needed for Hecke algebras of a level, which need not be
finite dimensional. The trace comparison is the linear-algebra step behind the isolating Hecke
function of R. Kottwitz, *On the λ-adic representations associated to some simple Shimura
varieties*, Invent. Math. 108 (1992). In §1 (printed p. 655) Kottwitz chooses `f^∞` in the
Hecke algebra of level `K`, acting by `0` on every irreducible constituent of the cohomology
other than those isomorphic to `π_f^K` and normalized by `tr π_f(f^∞) = 1`. Its factor `f^p`
away from a good prime `p` (condition (c), printed p. 656) is used in §5 (printed p. 663,
passage from (5.4) to (5.5)), where only the summand indexed by `π_f` survives.

## The Lean proof

**Simplicity of the image.** Choose a `k`-basis `b` of `σ` (`Module.finBasis`). The
evaluation map `a ↦ (a • b_i)_i` from `image k R σ` to `σ^ι` is linear over
`image k R σ` and injective because an endomorphism is determined by its values on a
basis. A finite power of a simple module is semisimple and isotypic of the type of that
module (the private lemma `isIsotypicOfType_pi`: a nonzero simple submodule of `σ^ι` has
some nonzero coordinate projection, which is an isomorphism by Schur's lemma,
`LinearMap.bijective_of_ne_zero`). So `image k R σ` is a semisimple and isotypic module
over itself, and it is nontrivial because it contains `id ≠ 0`. Mathlib's characterization
of simple Artinian rings (`isSimpleRing_isArtinianRing_iff`) then gives `IsSimpleRing`.

**Ideals between the annihilator and the unit.** Let `φ : R → image k R σ` be the action
map. The image `J = φ(I)` is a two-sided ideal of `image k R σ` (built with
`TwoSidedIdeal.mk'`; left and right multiples by `φ(r)` come from `r * a` and `a * r`). By
simplicity `J = 0` or `J` is everything. If `J = 0` every element of `I` acts as zero, which
is the claim. If `J` contains `1`, then `φ(a) = 1` for some `a ∈ I`; so `1 - a` annihilates
`σ`, lies in `I` by hypothesis, and `1 = (1 - a) + a ∈ I`, a contradiction.

**Traces.** A finite-dimensional module over `R` is finitely generated over `R`, and a
finitely generated semisimple module is the internal direct sum of finitely many simple
submodules (`IsSemisimpleModule.finite_tfae`). The trace of an operator preserving each
summand is the sum of the traces of its restrictions
(`LinearMap.trace_eq_sum_trace_restrict`). On a summand isomorphic to `P`, the trace of
`x` or `y` equals its trace on `P` by conjugating with the isomorphism (the private lemma
`trace_restrict_eq_of_equiv`, using `LinearMap.trace_conj'`); there the hypothesis gives the
factor `c`. On every other summand both restrictions are zero. Summing gives
`tr(x | B) = c · tr(y | B)`.
