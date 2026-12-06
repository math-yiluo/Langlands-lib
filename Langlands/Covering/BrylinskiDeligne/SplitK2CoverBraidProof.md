# Braid relations for the Tits lifts in the K₂ cover

The module `Langlands.Covering.BrylinskiDeligne.SplitK2CoverBraidProof` proves
`Langlands.Covering.BrylinskiDeligne.SplitK2Cover.WeylLiftBraidStatement.{u, v}`,
stated in the module `SplitK2CoverNormalizer`. The theorem is

```lean
theorem weylLiftBraid : WeylLiftBraidStatement.{u, v}
```

For a field \(k\), a split pinning \(p\) of a connected reductive group \(G\) over
\(\operatorname{Spec} k\) with simply connected derived cover \(C \to D \to G\) and
compatible pinning \(q\), Chevalley Lie data and a Chevalley model \(M\) of
`q.pinning`, a Weyl-invariant quadratic form \(Q\), a bisector datum \(\delta\),
every cover `S : SteinbergTorusCover q M δ E`, all distinct simple roots
\(\alpha_i \ne \alpha_j\) and all units \(a, b\), it gives

\[
\mathrm{prod}(m;\ \tilde n_i(a), \tilde n_j(b)) =
\mathrm{prod}(m;\ \tilde n_j(b), \tilde n_i(a)),
\qquad m = \texttt{q.pinning.titsBraidExponent}\ i\ j,
\]

where \(\tilde n_\gamma(s)\) is `S.weylLift γ s` and \(\mathrm{prod}(m; x, y)\) is the
product of `CoxeterSystem.alternatingWord x y m`. No hypothesis on the field is
used.

## Notation

`Pr` is `pinnedFullSteinbergProjection`, the homomorphism from the full Steinberg
group of the Chevalley data to \(C(k)\). In the full Steinberg group,
\(x_\gamma(t)\) is `FullSteinbergGroup.rootGenerator _ γ t` and \(W(\gamma, s)\)
is the Weyl word `FullSteinbergGroup.weylWord _ γ s`. In the cover,
\(\tilde x_\gamma(t)\) is `S.rootLift γ t`, \(\tilde n_\gamma(s)\) is `S.weylLift γ s`,
and \(s_\gamma(x)\) is the coroot section `S.corootSection γ x`. The opposite root
\(-\gamma\) is `negIndex q.pinning.rootDatum γ`, and \(s_l\gamma\) is
`reflectionPerm l γ`.

## Results in \(C(k)\)

These use the module `SteinbergWeylConjugation` for the Chevalley model \(M\) and
transport along the Chevalley isomorphism \(M \cong C\) (`psi_injective`,
`projection_rootGenerator`, `projection_weylWord`).

- `weylWord_neg`: \(W(\gamma, -a) = W(\gamma, a)^{-1}\) in the full Steinberg group.
- `exists_projection_conj`: for a simple root \(\alpha_l\) and a root \(\gamma\) there
  is a sign \(c\), \(c^2 = 1\), such that conjugation by \(\mathrm{Pr}\,W(l, 1)\)
  carries \(\mathrm{Pr}\,x_\gamma(t)\), \(\mathrm{Pr}\,x_{-\gamma}(t)\) and
  \(\mathrm{Pr}\,W(\gamma, s)\) to \(\mathrm{Pr}\,x_{s_l\gamma}(ct)\),
  \(\mathrm{Pr}\,x_{-s_l\gamma}(ct)\) and \(\mathrm{Pr}\,W(s_l\gamma, cs)\). It follows
  from `exists_weylPoint_conj_steinbergX`, `conj_steinbergW_of_conj` and
  `steinbergW_simple_one`.
- `projection_weylWord_simple_one`: \(\mathrm{Pr}\,W(i, 1)\) is the pinned Tits
  lift `q.pinning.titsNormalizerPoint i`. By Tits's trijection,
  \(\mathrm{Pr}\,W(i,1) = y\,u\,y\) with \(u\) the point of coordinate one of the
  normalized simple root parametrization and \(y\) a point of the opposite root
  subgroup; it lies in the normalizer, so
  `SplitPinning.NormalizedRootParametrization.eq_oppositeFactorPair` identifies it with the
  reflection representative.
- `eq_one_of_projection_weylWord_eq`: if \(C\) is simply connected and
  \(\mathrm{Pr}\,W(i, \varepsilon) = \mathrm{Pr}\,W(i, 1)\), then \(\varepsilon = 1\).
  The quotient \(W(i,\varepsilon)W(i,-1)\) is the torus word, whose image is the
  coroot point \(\alpha_i^\vee(\varepsilon)\)
  (`pinnedFullSteinbergProjection_torusWord`). For \(C\) simply connected the
  simple coroots span the cocharacter lattice (`simpleCorootSpan_eq_top`), and
  the fundamental weight dual to \(\alpha_i^\vee\) (`fundamentalWeightEval`)
  recovers \(\varepsilon\) from \(\alpha_i^\vee(\varepsilon) = 1\).
- `eq_or_eq_opposite_of_projection_weylWord_eq`: if \(C\) is simply connected and
  \(\mathrm{Pr}\,W(\gamma, \varepsilon) = \mathrm{Pr}\,W(i, 1)\), then
  \(\gamma = \alpha_i\) and \(\varepsilon = 1\), or \(\gamma = -\alpha_i\) and
  \(\varepsilon = -1\). The roots agree up to sign by
  `eq_or_eq_opposite_of_steinbergW_eq`; in the second case
  \(W(-\alpha_i, \varepsilon) = W(\alpha_i, -\varepsilon^{-1})\) reduces to the
  previous item.

## General lemmas

- `eq_of_central_defect`: let \(f, g : K \to E\) be additive families
  (\(f(s+t) = f(s)f(t)\), likewise for \(g\)) whose quotients \(f(t)g(t)^{-1}\) are
  central, and let \(T \in E\) and \(z \ne 1\) satisfy
  \(T f(t) T^{-1} = f(zt)\) and \(T g(t) T^{-1} = g(zt)\). Then \(f = g\). The
  defect \(d(t) = f(t)g(t)^{-1}\) is a homomorphism with \(d(zt) = d(t)\), so
  \(d\) vanishes on \((z-1)K = K\).
- `reflectionPerm_negIndex_comm`: \(s_l(-\gamma) = -s_l(\gamma)\).
- `alternatingWord_map`: mapping an alternating word gives the alternating word of
  the images.
- `eq_of_smul_add_smul_eq`: coefficients along two linearly independent vectors
  are unique.
- `latticePairing_ambientRoot`, `charEval_ambientRoot_cocharacterPoint`,
  `charEval_ambientRoot_simpleCoroot`: the matched roots and coroots of \(G\) pair
  as those of \(C\) do, so \(\alpha(\beta^\vee(y)) = y^{\langle\alpha,\beta^\vee\rangle}\).

## Results in the cover \(E\)

- `mul_inv_mem_center_of_rightHom_eq`: two elements of \(E\) over the same point of
  \(G(k)\) differ by a central element.
- `eq_of_rightHom_eq_of_finite`: over a finite field two elements of \(E\) over the
  same point of \(G(k)\) are equal, since \(K_2\) of a finite field is trivial
  (`MilnorK2.eq_one_of_finite`).
- `weylLift_one_conj_rootLift`: if conjugation by \(\mathrm{Pr}\,W(l, 1)\) carries
  \(\mathrm{Pr}\,x_\gamma(t)\) to \(\mathrm{Pr}\,x_{s_l\gamma}(ct)\) for all \(t\), then
  \(\tilde n_l(1)\,\tilde x_\gamma(t)\,\tilde n_l(1)^{-1} = \tilde x_{s_l\gamma}(ct)\).
  Both sides lie over the same point of \(G(k)\). Over a finite field this
  suffices. Over an infinite field choose a unit \(y \notin \{0, 1, -1\}\) and a
  lift \(e\) of the torus point \(\gamma^\vee(y)\). Conjugation by
  \(\tilde t = \tilde n_l(1)\,\texttt{S.torusHom}\,e\,\tilde n_l(1)^{-1}\) rescales both
  families by \(y^2\): on the left by `conj_torusHom_rootLift` and
  \(\langle\gamma,\gamma^\vee\rangle = 2\); on the right because
  `weylLift_one_conj_torusHom` writes \(\tilde t\) as a torus element over
  \(\gamma^\vee(y)\,\alpha_l^\vee(y^{-\langle\alpha_l,\gamma^\vee\rangle})\), on which
  \(s_l\gamma\) takes the value \(y^2\). Since \(y^2 \ne 1\),
  `eq_of_central_defect` applies.
- `weylLift_one_conj_weylLift`: under the hypotheses of the previous item for
  \(\gamma\) and \(-\gamma\) with one sign \(c\), \(c^2 = 1\),
  \(\tilde n_l(1)\,\tilde n_\gamma(s)\,\tilde n_l(1)^{-1} = \tilde n_{s_l\gamma}(cs)\), by
  conjugating the three factors of \(\tilde n_\gamma(s)\).
- `weylLift_conj_weylLift`: with the same hypotheses,
  \(\tilde n_l(x)\,\tilde n_\gamma(s)\,\tilde n_l(x)^{-1} =
  \tilde n_{s_l\gamma}(x^{\langle s_l\gamma, \alpha_l^\vee\rangle} c s)\). Write
  \(\tilde n_l(x) = s_l(x)\,\tilde n_l(1)\) (`corootSection_eq_mul_inv`), and let the
  torus element \(s_l(x)\) act by `conj_torusHom_weylLift`.
- `exists_alternatingWord_conj`: for every \(n\), simple \(\alpha_i, \alpha_j\), units
  \(a, b\) and a root \(\gamma\), there are a root \(\delta\), a sign \(\varepsilon\) and
  integers \(e, f\) with \(\delta = \gamma + e\alpha_i + f\alpha_j\) such that
  conjugation by \(\mathrm{prod}(n; \tilde n_i(a), \tilde n_j(b))\) carries
  \(\tilde n_\gamma(s)\) to \(\tilde n_\delta(\varepsilon a^e b^f s)\), and conjugation by
  \(\mathrm{prod}(n; \mathrm{Pr}\,W(i,1), \mathrm{Pr}\,W(j,1))\) carries
  \(\mathrm{Pr}\,W(\gamma, s)\) to \(\mathrm{Pr}\,W(\delta, \varepsilon s)\). The proof is
  by induction on \(n\), peeling off the last factor with
  `exists_projection_conj` and `weylLift_conj_weylLift`; the sign of
  `exists_projection_conj` serves both statements.

## The final theorem

Since \(m \ge 1\) (`titsBraid`), write \(m = n + 1\). Let \(U\) be the product of
`alternatingWord ñ_j(b) ñ_i(a) n`. Mathlib's `alternatingWord x y (n + 1)` ends in
\(y\), so the left side of the braid relation is \(U\,\tilde n_j(b)\), and the
right side is \(\tilde n_X(x)\,U\), where \(\tilde n_X(x)\) is \(\tilde n_i(a)\) for
\(n\) even and \(\tilde n_j(b)\) for \(n\) odd. It remains to show
\(U\,\tilde n_j(b)\,U^{-1} = \tilde n_X(x)\).

Let \(U_C\) be the product of `alternatingWord (Pr W(j, 1)) (Pr W(i, 1)) n`
in \(C(k)\). The Library's theorem `titsBraid` gives the braid relation for the
pinned Tits lifts in \(C(k)\). By `projection_weylWord_simple_one` and
`alternatingWord_map`, it gives
\(U_C\,\mathrm{Pr}\,W(j,1)\,U_C^{-1} = \mathrm{Pr}\,W(X,1)\).
The lemma `exists_alternatingWord_conj` gives the same transported root and
sign for conjugation by \(U\) and \(U_C\), with additional powers of \(b\) and
\(a\) in \(E\). Applied with \(\gamma = \alpha_j\), it yields
\(U\,\tilde n_j(s)\,U^{-1} = \tilde n_\delta(\varepsilon b^e a^f s)\) and
\(U_C\,\mathrm{Pr}\,W(j,1)\,U_C^{-1} = \mathrm{Pr}\,W(\delta, \varepsilon)\), with
\(\delta = (1+e)\alpha_j + f\alpha_i\). The group \(C\) is simply connected, so by
`eq_or_eq_opposite_of_projection_weylWord_eq` either \(\delta = \alpha_X\) and
\(\varepsilon = 1\), or \(\delta = -\alpha_X\) and \(\varepsilon = -1\). Simple roots
are linearly independent (`eq_of_smul_add_smul_eq`), which fixes \(e\) and \(f\):

| parity of \(n\) | case | \((e, f)\) | \(U\,\tilde n_j(b)\,U^{-1}\) |
| --- | --- | --- | --- |
| even | \(\delta = \alpha_i\) | \((-1, 1)\) | \(\tilde n_i(b^{-1} a b) = \tilde n_i(a)\) |
| even | \(\delta = -\alpha_i\) | \((-1, -1)\) | \(\tilde n_{-\alpha_i}(-a^{-1}) = \tilde n_i(a)\) |
| odd | \(\delta = \alpha_j\) | \((0, 0)\) | \(\tilde n_j(b)\) |
| odd | \(\delta = -\alpha_j\) | \((-2, 0)\) | \(\tilde n_{-\alpha_j}(-b^{-1}) = \tilde n_j(b)\) |

The second and fourth rows use the opposite-root identity
\(\tilde n_{-\alpha}(-x^{-1}) = \tilde n_\alpha(x)\), proved as
`SteinbergTorusCover.weylLift_opposite` in `SplitK2CoverCorootCocycleProof`.

## Relation to the source

Brylinski and Deligne state the relation as (11.4.1) in Proposition 11.4. They
cite §2.4 of Tits's article on structure constants, where Proposition 3,
relation (14), gives the braid relation for arbitrary representatives in the
rank-one normalizer components. Their proof compares the two products in
\(G(k)\) and uses compatibility of the sections \(\tilde n\) with inversion
and conjugation by \(N(T)\).

The Lean proof uses `titsBraid` for the pinned representatives in the simply
connected cover \(C(k)\), where `eq_or_eq_opposite_of_projection_weylWord_eq`
determines the root and parameter of the conjugate up to the opposite-root
identity. The rigidity of central defects in \(E\) (`weylLift_one_conj_rootLift`)
leads to the conjugation formula for the alternating products
(`exists_alternatingWord_conj`). Conjugation of root points by the simple Weyl
points in \(C(k)\) uses Steinberg's Lemma 20(b), in the form
`exists_weylPoint_conj_steinbergX` of the module `SteinbergWeylConjugation`.

## Sources

- J.-L. Brylinski and P. Deligne, *Central extensions of reductive groups by
  K₂*, Publ. Math. IHÉS 94 (2001), registered as
  `brylinski-deligne-2001-central-extensions` with SHA-256
  `24ea359c677a6c767a5eeeffad7d39f7019d875d3f18c5280f5086414e182ba5`:
  Proposition 11.4 with (11.4.1) and its proof, printed p. 75 (PDF p. 71).
- J. Tits, *Sur les constantes de structure et le théorème d'existence des
  algèbres de Lie semi-simples*, Publ. Math. IHÉS 31 (1966), pp. 21–58.
  §2.4, Proposition 3, relation (14) and its proof, printed pp. 30–31.
  The local PDF has SHA-256
  `58bb39649327caa83f1eb2f50c42ebe7e7e52052f1aa5cf4adaed51ce62aa203`.
  [Numdam PDF](https://www.numdam.org/item/PMIHES_1966__31__21_0.pdf)
- R. Steinberg, *Lectures on Chevalley groups*, AMS, 2016, registered as
  `steinberg-2016-lectures-chevalley-groups` with SHA-256
  `e3f9ab93111dd88ff3d944a951f4d39b7e08539f6a9b57f22fba0d9bbc19eb89`, Chapter 3,
  Lemma 20(b) (printed p. 23, PDF p. 36), through the module
  `SteinbergWeylConjugation`.
