# Elementary chains whose step roots are inverted roots

Module `Langlands.Global.AdelicIntertwiningInvertedElementaryChain`. It contains the statement
`Langlands.Global.IntertwiningInvertedElementaryChainStatement`, its proof
`Langlands.Global.intertwiningInvertedElementaryChain :
IntertwiningInvertedElementaryChainStatement.{u}`, and two lemmas in the namespace
`Langlands.Global.StandardParabolicFamily`:
`rootFunctional_eq_of_one_tmul_eq` and `exists_invertedRoot_weylParameter`.

The statement refines `IntertwiningElementaryChainStatement` (module
`Langlands.Global.AdelicIntertwiningElementaryChainStatement`) for Weyl elements given by
normalizer points: the root of `P_I` attached to each step is a root inverted by the Weyl
element, a member of `StandardParabolicFamily.invertedRoots I n` (module
`Langlands.Global.AdelicIntertwiningInvertedRootStatement`). The chain ends at the target
index, and on regular parameters, for functions left invariant under `U_I(𝔸) M_I(F)`, the
normalized intertwining operator of `(n, c, π)` agrees with the operator attached to the
composed Weyl data `(W m, C m, πs m)` of the chain.

The statement does not compose operators. The composition of the operator of `(W m, C m)` from
the step operators is the multiplicativity of intertwining operators, a separate input
(`IntertwiningCocycleStatement`, module `Langlands.Global.AdelicIntertwiningCocycleStatement`;
compare its use in `intertwiningRootFactorization_of_inputs`). Combined with it, the chain gives
the form in which Bernstein–Lapid §8.6 locate the singularities of `M(w, λ)`: on hyperplanes
`⟨λ, β^∨⟩ = c` with `β ∈ Φ_P` and `wβ < 0`.

`IntertwiningInvertedElementaryChainGeometryStatement` extracts the geometric
data used by both the linear and covering operators. It records the
one-simple-root Levi containing each step representative, the transport of
the inverted root forms, and the rational source-Levi element relating the
given representative to the last partial composite. The linear chain applies
parameter-shift invariance and change of representative to these data.

## Sources

- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer.
  Math. Soc. 37 (2024), registered as
  `bernstein-lapid-2024-meromorphic-continuation-eisenstein`, §8.6, pp. 225–226 (TeX
  `1911.02342.tex`, lines 3517–3523): "If `w` is an elementary symmetry `s_α` for some
  `α ∈ Δ_P`, then as a function of `λ ∈ 𝔛_P`, `M(w, λ)` depends only on `⟨λ, α^∨⟩`. In general,
  by decomposing `w` into elementary symmetries [MW, I.1.8] and using the multiplicativity of
  intertwining operators (cf. [MW, II.1.6]), it follows that the singularities of `M(w, λ)` are
  of the form `⟨λ, β^∨⟩ = c` for some `β ∈ Φ_P` such that `wβ < 0` and `c ∈ ℂ`."
- C. Mœglin and J.-L. Waldspurger, *Spectral decomposition and Eisenstein series* (1995),
  registered as `moeglin-waldspurger-1995-spectral-decomposition`: I.1.7 and I.1.8 (c),
  pp. 13–15 (the decomposition of `w ∈ W(M)` into `ℓ(w)` elementary symmetries through standard
  Levis), and II.1.6, pp. 87–90 (intertwining operators and their multiplicativity).
- I. N. Bernstein and A. V. Zelevinsky, *Induced representations of reductive p-adic groups I*,
  Ann. Sci. ENS 10 (1977), registered as `bernstein-zelevinsky-1977-induced-i`, 6.5(2)–(4),
  journal pp. 469–470: the recursion that builds the chain.

Provenance: derived. Neither source states the refinement as a separate result. Bernstein–Lapid
deduce the location of the singularities from the decomposition; the step that each elementary
symmetry, transported back to `P_I`, contributes a root `β > 0` with `wβ < 0` is implicit there.
The statement makes it explicit on regions of regular parameters, as identities of the
normalized intertwining operators defined from the integrals (no continuation is involved).
The multiplicativity of the operators, which Bernstein–Lapid use alongside the decomposition, is
not part of the statement.

## `IntertwiningInvertedElementaryChainStatement`

**Setting.** As in `IntertwiningElementaryChainStatement`: a number field `F`, an affine group
scheme `G` of finite type, a standard parabolic family `fam` with the instances
`Fintype (relativeWeylGroup fam.i)`, `∀ J, IsClosedImmersion (fam.p J)` and
`∀ J, Mono (fam.f J)`, a maximal compact subgroup `K` with
`hK : ∀ J, IsIwasawaCompact (fam.p J) K`, standard indices `I`, `I'`, and a retraction `π` of
`fam.l I'`. The one change in the setting: the Weyl element is a rational point
`n : normalizerPoints fam.i` normalizing the maximal split torus, with
`IsWeylConjugation (fam.p I) (fam.l I) (fam.p I') (fam.l I') n.val c`.

**Assertion.** The conclusion of `IntertwiningElementaryChainStatement` for `w = n.val`
(clauses 1–5 there, with `m` in place of `n` for the length of the chain), with two changes:

- an added first clause `(Fin.cons I J) (Fin.last m) = I'`: the chain of indices ends at the
  target index;
- in clause 4 the root `β` of `P_I` is taken in `fam.invertedRoots I n` instead of
  `(fam.rootPresentation I).unipotentRoots`.

The first clause lets the functions automorphic along the last parabolic `P_{J' m}` of the
chain be read as automorphic along `P_{I'}`. Explicitly, clause 4 says that for every step `t`
there are
`α ∈ (fam.rootPresentation (J' t)).unipotentRoots` such that

- there is `R` with: if `μ` and `μ + ν` are `R`-regular for `fam.rootPresentation (J' t)` and
  the root form of `α` vanishes at `ν`, then for every `ψ` and `g` the step operator takes the
  same value at `μ + ν` and at `μ`;
- there is `β ∈ fam.invertedRoots I n` such that the vanishing of the root form of `β` at
  `ν ∈ X^*(P_I) ⊗ ℂ` implies the vanishing of the root form of `α` at
  `weylParameter (fam.l I) (C t) (πs t) ν`.

Since `fam.invertedRoots I n ⊆ (fam.rootPresentation I).unipotentRoots` by definition, the
assertion implies the conclusion of `IntertwiningElementaryChainStatement` for `w = n.val`
(drop the first clause).

Recall that `fam.invertedRoots I n` consists of the roots `β` of `A_I` in `U_I` of the form
`β = χ ∘ f_I` with `χ` a positive relative root and `[n] χ` not positive, where `[n]` is the
class of `n` in the relative Weyl group acting by `schemeWeylCharacterAction`.

## Lemmas

- `rootFunctional_eq_of_one_tmul_eq`: the root form of a character `β` of the split component
  `A_J` depends only on `1 ⊗ β ∈ X^*(A_J) ⊗ ℝ`. Both root forms unfold to the real root form
  applied to `1 ⊗ β`.
- `exists_invertedRoot_weylParameter`: let `(W, C)` be a Weyl conjugation from `P_I` to `P_K`
  with `W` a normalizer point whose action carries the simple roots of `I` into `K`, let `π` be
  a retraction of `fam.l K`, let `α ∉ K` be a simple root, and let `u` be a relative Weyl
  element in `relativeWeylRestrictionStabilizer fam.i (fam.f I)` (it fixes restrictions to
  `A_I`). If `χ = ([W] u)⁻¹ α` is a positive relative root and `[n]([W] u)⁻¹ α` is not, then
  `χ ∘ f_I ∈ fam.invertedRoots I n`, and the vanishing of its root form at `ν` implies the
  vanishing of the root form of `α ∘ f_K` at `weylParameter (fam.l I) C π ν`.

  Proof. Put `g = [W]⁻¹ α`, so `χ = u⁻¹ g`. Since `u⁻¹` fixes restrictions to `A_I`,
  `1 ⊗ (χ ∘ f_I) = 1 ⊗ (g ∘ f_I)`, so the two root forms agree
  (`rootFunctional_eq_of_one_tmul_eq`). If `g ∘ f_I` restricted to zero in the real
  characters, `1 ⊗ g` would lie in `span_ℝ (1 ⊗ I)` (`ker_restrictReal_splitComponent`);
  applying `[W]` (`relativeWeylRealCharacterAction_tmul`), `1 ⊗ α` would lie in
  `span_ℝ (1 ⊗ K)`, contradicting `one_tmul_notMem_span`. So `χ ∘ f_I ≠ 0`, `χ ∘ f_I` is a
  root of `A_I` in `U_I` with positive lift `χ`, and `[n] χ` is not positive: `χ` is inverted
  by `n`. Finally `rootFunctional_weylParameter` (module
  `Langlands.Global.AdelicStandardRootFunctional`) identifies the root form of `α ∘ f_K` at
  `weylParameter (fam.l I) C π ν` with the root form of `g ∘ f_I` at `ν`, which is the root
  form of `χ ∘ f_I` at `ν`.

## Proof of `intertwiningInvertedElementaryChain`

The proof follows `intertwiningElementaryChain` (module
`Langlands.Global.AdelicIntertwiningElementaryChainProof`), with two changes: no normalizing
representative is needed, since `n` is already a normalizer point; and the chain is the reduced
chain of `hasReducedRankOneChain_of_right_minimal` (module
`Langlands.Group.RelativeWeylReducedRankOneChain`).

1. **Coxeter system.** `relativeWeylCoxeter` gives a Coxeter system `cs` on the relative Weyl
   group realizing the root action (`IsRelativeWeylCoxeterRealization`: in particular
   `ℓ w < ℓ (w s_a)` if and only if `w a` is a positive root, and
   `W_L = standardRelativeWeylGroup (rootSet L)`). Write `I = rootSet IL`, `I' = rootSet IM`.
   By `mem_standardRelativeWeylGroup_iff_of_isWeylConjugation`, `[n]` conjugates `W_IL` onto
   `W_IM`.
2. **Minimal element.** `exists_right_minimal_decomposition` writes `[n] = x u` with
   `u ∈ W_IL` and `x` right `IL`-minimal; `x` still conjugates `W_IL` onto `W_IM`, and
   `ℓ (x u) = ℓ x + ℓ u` (`length_mul_of_right_minimal`). Since `u` lies in the standard Levi
   Weyl group of `I`, it fixes restrictions to `A_I`
   (`ParabolicRootPresentation.standardRelativeWeylGroup_le_restrictionStabilizer`). A lift
   `m₀ ∈ M_I(F)` of `u` gives the normalizer point `n' = n m₀⁻¹` with `[n'] = x`.
3. **Chain, lifts, composites, retractions.** From the reduced chain `Ls`, `as`, `gs`, `xs` for
   `x` from `IL` to `IM`, the indices `J s = rootSet L_{s+1}`, the steps `ws t = n_t` (normalizer
   lifts of `g_t` in the rational points of the Levi of `L_t ∪ {a_t}`), their conjugations
   `cs t`, the composites `W t`, `C t` by `Fin.induction` and the retractions `πs t` are built
   exactly as in `intertwiningElementaryChain`. By induction, `(W t, C t)` is a Weyl conjugation
   from `P_I` to `P_{J' t}`, `W t` carries the simple roots of `I` into `J' t`, and the class of
   `W t` is `x_t`.
4. **Clause 4.** For a step `t`, `α = a_t ∘ f_{J' t}` and the invariance of the step operator
   are as in `intertwiningElementaryChain` (`restrict_simple_mem_unipotentRoots`,
   `intertwiningOperator_add_of_rootFunctional_eq_zero`). For the inverted root:
   `length_lt_simple_mul_mul_of_reducedSteps`, applied to `u`, gives
   `ℓ (x_t u) < ℓ (s_{a_t} x_t u)`, that is `ℓ ((x_t u)⁻¹) < ℓ ((x_t u)⁻¹ s_{a_t})`, so
   `(x_t u)⁻¹ a_t` is positive by the realization property. Moreover
   `[n](x_t u)⁻¹ a_t = (x x_t⁻¹) a_t`, and `a_t` is a right descent of `x x_t⁻¹` (clause 4 of
   `HasReducedRankOneChain`), so this root is not positive. Then
   `exists_invertedRoot_weylParameter`, with `(W t, C t)`, `πs t` and `u`, gives
   `β ∈ fam.invertedRoots I n` with the required transport of kernels.
5. **Last index and clause 5.** `J' m = I'`, since both have value `rootSet IM`
   (`Subtype.ext`); this is the added first clause. The classes of `n'` and `W m` are both `x`,
   so `n'⁻¹ W m` lies in `M_I(F)` (`centralizerPoints_le_levi`); hence
   `n⁻¹ W m = m₀⁻¹ (n'⁻¹ W m)` lies in `M_I(F)`, and `intertwiningOperator_eq_of_eq_mul_levi`
   gives the equality of the operators of `(n, c, π)` and `(W m, C m, πs m)` on left
   `U_I(𝔸)M_I(F)`-invariant functions at every `μ` (with `R = 0`).

## Scope

As for `IntertwiningElementaryChainStatement`, the statement says nothing about continued
operators. The invariance of clause 4 and the identity of the last clause are identities of the
normalized intertwining operators `M(w, μ)φ (g) = m_Q(g)^{-wμ} ∫ φ_μ(w⁻¹ v g) dv`
(`IsIwasawaCompact.intertwiningOperator`), not of the raw integrals. Under the shift
`μ ↦ μ + ν` of clause 4 the raw integral is multiplied by a height factor of `g`, and the target
height normalization cancels it
(`StandardParabolicFamily.intertwiningOperator_add_of_rootFunctional_eq_zero`, module
`Langlands.Global.AdelicStandardWeylSteps`, which applies
`IsIwasawaCompact.intertwiningOperator_add_parameterRestrict` of module
`Langlands.Global.AdelicIntertwiningParameterShift`). In the
proof, `R = 0` serves as the witness for both operator identities: the invariance holds for all
`μ` and `ν` with the root form of `α` vanishing at `ν`, and the last identity for all `μ`.
