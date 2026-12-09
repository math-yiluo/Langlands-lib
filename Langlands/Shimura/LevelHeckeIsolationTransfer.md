# Isolating Hecke elements across an extension of coefficients

The module `Langlands.Shimura.LevelHeckeIsolationTransfer` (namespace
`Langlands.Shimura.LevelHecke`) compares the action of a Hecke element on a finite-dimensional
Hecke module `B` over a field `k` with its action on a model `N ≅ M ⊗_k B` over an extension
field `M`, and computes traces of isolating Hecke elements.

## Setting

`G` is a topological group, `K` a compact open subgroup (`CompactOpenLevel G`),
`H = LevelHeckeAlgebra k K.subgroup` and `H_M = LevelHeckeAlgebra M K.subgroup` the algebraic
level Hecke algebras over `k` and over a field extension `M` of `k`, and
`chg = changeCoefficientRing K.subgroup (algebraMap k M) : H → H_M` the map extending
coefficients. `B` is an `H`-module over `k`, `N` an `H_M`-module over `M`, and
`e : M ⊗_k B ≃ N` an `M`-linear isomorphism with

`e((1 ⊗ a) t) = chg(a) • e(t)` for all `a ∈ H` and `t ∈ M ⊗_k B` (hypothesis `he`; here
`1 ⊗ a` is `a` acting on the factor `B`, written `(DistribSMul.toLinearMap k B a).baseChange M`).

## Main statements

**Scalar extension of a submodule.** For an `H`-submodule `σ ⊆ B`,
`baseChangeInclusion K e σ : M ⊗_k σ → N` is `e` composed with the base change of the
inclusion; it is injective (`baseChangeInclusion_injective`, flatness of `M` over `k`) and
intertwines `1 ⊗ a` with `chg(a)` (`changeCoefficientRing_smul_baseChangeInclusion`). Its
image `baseChangeSubmodule K e he σ` is an `H_M`-submodule `σ_M` of `N`, because the images of
`chg` span `H_M` over `M` (the Library's `span_range_changeCoefficientRing`).
`baseChangeSubmoduleEquiv` is the isomorphism `M ⊗_k σ ≃ σ_M`, and
`baseChangeSubmoduleEquiv_doubleCoset` says it carries the double-coset operator of `g` on
`σ`, extended to `M ⊗_k σ`, to the double-coset element `[KgK] ∈ H_M`.

**`isEmpty_equiv_map_of_isEmpty`.** Let `P` be a finite-dimensional simple `H`-module and
`P_M` an `H_M`-module with an isomorphism `M ⊗_k P ≃ P_M` carrying the extended double-coset
operators to the double-coset elements of `H_M`. If a simple submodule `σ ⊆ B` is not
isomorphic to `P`, then no `H_M`-submodule of `σ_M` is isomorphic to `P_M`.

**`smul_eq_zero_of_isolated_baseChange`.** In this setting, with `B` finite dimensional, let
`x ∈ H` be such that `chg(x)` acts as zero on every simple `H_M`-submodule of `N` not isomorphic
to `P_M`. Then `x` acts as zero on every simple `H`-submodule of `B` not isomorphic to `P`.

**`trace_changeCoefficientRing`.** For `B` finite dimensional and `a ∈ H`,
`tr_M(chg(a) | N)` is the image in `M` of `tr_k(a | B)`.

**`isSimpleModule_fixedVectors_of_absolute`.** If `k` has characteristic zero and `π` is an
admissible representation of `G` over `k`, irreducible after extension of scalars to the
algebraic closure `k̄` (`baseChangeRepresentation (AlgebraicClosure k) π`), with a nonzero
`K`-fixed vector, then `π^K` is a simple `H`-module.

**`trace_changeCoefficientRing_eq_mul_finrank`.** Let `k` have characteristic zero, let `π`
be as in the previous statement, and let `B` be finite dimensional and semisimple over `H`.
Write `π_M = baseChangeRepresentation M π` for the representation on `M ⊗_k V`. If `x ∈ H` has
trace `c` on `π^K` and `chg(x)` acts as zero on every simple `H_M`-submodule of `N` not
isomorphic to `π_M^K`, then

`tr_M(chg(x) | N) = c · dim_M Hom_{H_M}(π_M^K, N)`.

**`trace_changeCoefficientRing_mul_eq_mul_finrank`.** In the same setting, let `x ∈ H` have
trace `1` on `π^K` with `chg(x)` killing every simple submodule of `N` not isomorphic to
`π_M^K`, and let `y ∈ H` act
on `π^K` as a scalar `c`. Then `tr_M(chg(xy) | N) = c · dim_M Hom_{H_M}(π_M^K, N)`.

## Origin

R. Kottwitz, *On the λ-adic representations associated to some simple Shimura varieties*,
Invent. Math. 108 (1992), chooses in §1 (printed p. 655) a function `f^∞` in the Hecke algebra
of level `K`, with values in the coefficient field `L`. It acts by `0` on every irreducible
constituent of the cohomology `H^i(S_K(ℂ), 𝓕)` other than those isomorphic to `π_f^K`, and it is
normalized by `tr π_f(f^∞) = 1`. At a prime `p` outside a finite set it factors as
`f^p · 1_{K_p}` (condition (c), printed p. 656). Section 5 recalls this choice (printed p. 661)
and uses `f^p` in (5.4) (printed p. 663), so that only the `π_f`-part contributes to the trace
of a Hecke operator in (5.5). (The function `h` in the proof of Lemma 4.2, printed p. 661, is a
different isolating function, used there to compare two archimedean test functions in the
trace formula.) Matsushima's formula, through which Kottwitz reads off the Hecke modules, is
over `ℂ`. This
module supplies the coefficient bookkeeping needed when the Hecke module `B` is defined over a
subfield `k` and the cohomology is over an extension `M` (for instance a completion `K_λ`):
isolation over `M` descends to `B`, and the trace on `N` is computed from `B`. The arguments
are standard finite-dimensional algebra (simple rings, semisimple modules) together with the
Library's isolating element `isolatingLevelHeckeElement` (module
`Langlands.Shimura.LevelHeckeIsolatingElement`).

## The Lean proof

**Simple submodules of the extension.** For `isEmpty_equiv_map_of_isEmpty`, an isomorphism of
`P_M` with a submodule of `σ_M` gives a nonzero `H_M`-map `P_M → σ_M`; since `P_M ≠ 0` (faithful
flatness of `M` over `k`), the Library's `nontrivial_heckeHom_iff_of_baseChange` descends it to
a nonzero `H`-map `P → σ`, which is an isomorphism of simple modules by Schur's lemma, against
the hypothesis.

**Transfer of isolation.** For `smul_eq_zero_of_isolated_baseChange`, let `σ ⊆ B` be simple
and not isomorphic to `P`. The module `σ_M ≅ M ⊗_k σ` is nonzero and finite dimensional over
`M`, hence Artinian over `H_M`, so it contains a simple `H_M`-submodule `A`; its image `S` in
`N` is simple and, by the previous statement, not isomorphic to `P_M`. The set
`I = {a ∈ H | chg(a) kills S}` is a two-sided ideal of `H` (built with `TwoSidedIdeal.mk'`).
It contains every `a` killing `σ` (such `a` act as `0` on `M ⊗_k σ`), it does not contain `1`
(because `S ≠ 0`), and it contains `x` by hypothesis. By
`Langlands.Algebra.SimpleModuleIsolation.smul_eq_zero_of_mem`, every element of `I` kills `σ`;
in particular `x` does.

**Traces.** `trace_changeCoefficientRing` is invariance of the trace under base change
(`LinearMap.trace_baseChange`) and under conjugation by `e` (`LinearMap.trace_conj'`).

**Simplicity of `π^K`.** `isSimpleModule_fixedVectors_of_absolute` uses the Library's
`surjective_hecke_action_of_absolute`: the action map `H → End_k(π^K)` is surjective. Given a
nonzero `w ∈ π^K` and any `v`, choose a functional `l` with `l(w) = 1` and `a ∈ H` acting as
`u ↦ l(u) v`; then `a • w = v`, so every nonzero vector generates.

**Trace of an isolated element.** For `trace_changeCoefficientRing_eq_mul_finrank`, take the
isolating element `h₀ = isolatingLevelHeckeElement K π (fun _ : Unit => B) …`. It has trace
`1` on `π^K`; for the model `e`, `chg(h₀)` kills every simple submodule of `N` not isomorphic to
`π_M^K`, and for every Hecke endomorphism `γ` of `N` the trace of `chg(h₀) ∘ γ` on `N`
equals the trace of composition with `γ` on `Hom_{H_M}(π_M^K, N)` (`postcompose`). For
`γ = id` this says `tr(chg(h₀) | N) = dim_M Hom_{H_M}(π_M^K, N)`. The `H`-isomorphism
`M ⊗_k π^K ≃ π_M^K` is `fixedVectorsBaseChangeEquiv`, compatible with double cosets by
`fixedVectorsBaseChangeEquiv_doubleCoset`. By the transfer of isolation, `x` and `h₀` kill every
simple submodule of `B` not isomorphic to `π^K`. Since `B` is semisimple and
`tr(x | π^K) = c = c · tr(h₀ | π^K)`,
`Langlands.Algebra.SimpleModuleIsolation.trace_eq_mul_trace_of_isolated` gives
`tr(x | B) = c · tr(h₀ | B)`. Applying `trace_changeCoefficientRing` to `x` and `h₀` gives
`tr(chg(x) | N) = c · tr(chg(h₀) | N) = c · dim_M Hom_{H_M}(π_M^K, N)`.

**Product with a scalar operator.** For `trace_changeCoefficientRing_mul_eq_mul_finrank`, `xy`
acts on `π^K` as `c · x`, so its trace is `c`; and `chg(xy) = chg(x) chg(y)` kills a simple
submodule `S` whenever `chg(x)` does, since `S` is stable under `chg(y)`. The previous theorem
applies to `xy`.
