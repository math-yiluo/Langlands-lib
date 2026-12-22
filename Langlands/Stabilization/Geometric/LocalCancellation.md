# Germ cancellations composed with the Shalika expansions

Source: J. Arthur, *A stable trace formula III. Proof of the main
theorems*, §3, printed pp. 30–31 (ordinary case, (3.3)–(3.4)) and
pp. 34–36 (stable case, (3.5)–(3.7))
(`arthur-stable-trace-formula-III`, SHA-256
`47e66b17ffa93aa45ef0be2ccedabfb250685e04521dadcef6874c8dff8e63db`).

The module `Langlands.Stabilization.Ordinary.Local.GermCancellation`
states two finite-sum lemmas,
`OrdinaryGermCancellationStatement` and
`StableGermCancellationStatement`, which compare the right hand sides of
Arthur's germ expansions at one semisimple class and one test. Arthur
concludes from them that the right hand side of (3.4) "represents an
invariant orbital integral" (p. 31), and that of (3.7) "a stable orbital
integral" (p. 36), because the germs left over are the (stabilized)
Shalika germs of the Levi subgroup.
This module carries out that last step in the abstract framework of
`Langlands.Endoscopy.Weighted.OrbitalGerm`. Its conclusions have exactly
the form of the hypothesis `expansion` of
`Langlands.Stabilization.Geometric.epsilon_construction` in
`Langlands.Stabilization.Geometric.LocalEpsilon`. The two cancellation
statements are hypotheses of the theorems here; this module does not prove
them.

## Setting

`A` is the orbital test space of the Levi subgroup \(M_v\) (ordinary case)
or the stable test space of \(\widetilde M'_v\) (stable case). `F` is a
filter on its regular indices, in the application `classFilter p c` for a
semisimple class `c`. `hg : IsGerm A F g₀` is a germ representative, and
`germAt hg x` its value at the regular index `x`, an element of the local
dual `geometricAt A F`. For a basis `b` of the local dual, the functions
`fun x => Ordinary.Local.shalikaCoord b hg x r` are the Shalika germs of
`A` at the class in the basis `b`
(`Langlands.Stabilization.Ordinary.Local.ShalikaCoordinates`).

## Results

- `singularForm b d` is the linear form `b.constr ℂ d` on the local dual
  taking the basis vector `b k` to `d k` (`singularForm_basis`). With
  `d` the singular coefficients it is the linear form \(\delta_c f\) of
  `epsilon_construction`.

- `eventuallyEq_singularForm_germAt b hg G shalika d`. If each `G k` is
  near the class the `k`-th Shalika coordinate, then near the class
  \(\sum_k G_k(x)\,d_k\) is the value at `germAt hg x` of
  `singularForm b d`. The proof rewrites with `apply_germAt_eq_sum` of
  `LocalEpsilon` and `singularForm_basis` on a common neighbourhood
  (`Filter.eventually_all`, the index set being finite).

- `ordinary_expansion hC hg …`, Arthur (3.3)–(3.4). The data are those of
  `OrdinaryGermCancellationStatement` with `X = A.Index`: `Λ` indexes
  \(\mathcal L(M)\), `m` and `a` are \(M\) and \(G\), `R l` indexes
  \(R_{d_v}(L_v,\zeta_v)\), `rational` is \(R_{c_v}(M_v,\zeta_v)\),
  `g`, `gE` are the germs \(g^L_M\), \(g^{L,\mathcal E}_M\), and `c`,
  `cE` the coefficients \(I_L(\alpha,f_v)\), \(I^{\mathcal E}_L(\alpha,f_v)\).
  Its hypotheses are
  - `expansion`: near the class, `φ` equals
    \(\sum_{L,\alpha}\bigl(g^{L,\mathcal E}_M(x,\alpha)\,I^{\mathcal E}_L(\alpha,f_v)
    -g^L_M(x,\alpha)\,I_L(\alpha,f_v)\bigr)\), the difference of the
    expansions (3.3) of \(I^{\mathcal E}_M(x,f_v)\) and \(I_M(x,f_v)\);
  - `shalika`: for \(\alpha\in R_{c_v}(M_v,\zeta_v)\) the germ
    \(g^M_M(\cdot,\alpha)\) is the Shalika coordinate in a basis `b` of
    the local dual indexed by `rational`;
  - `hma : m ≠ a` and the seven hypotheses of the cancellation
    statement, named
    `proper_germ`, `rational_germ`, `larger_coeff`, `top_coeff`,
    `noncentral_germ`, `elliptic_germ` and `parabolic_coeff` (their
    meaning is explained in `Langlands/Stabilization/Ordinary/Local/GermCancellation.md`).

  The conclusion: near the class, `φ x` is the value at `germAt hg x` of
  `singularForm b (fun r => cE m r - c m r)`, the linear form on the local
  dual sending the basis vector of \(\alpha\) to
  \(I^{\mathcal E}_M(\alpha,f_v)-I_M(\alpha,f_v)\). This is Arthur's (3.4)
  read through the Shalika expansion of \(M_v\).

- `stable_expansion hC hg …`, Arthur (3.5)–(3.7). The data are those of
  `StableGermCancellationStatement` with `X = A.Index`; `τ` is the
  coefficient array called `t` there, \(f^{\mathcal E}_{v,G}(\sigma)\).
  The germs `k m e₀ r` are \(h^{\widetilde M'}_{\widetilde M'}(x,\sigma')\)
  and the coefficients `s m e₀ r` are \(S^G_M(M'_v,\sigma',f_v)\). Its
  hypotheses are `expansion` (near the class `φ` equals the sum of (3.5)
  and (3.6)), `shalika` (the germs `k m e₀ r` are the Shalika coordinates
  in a basis `b` of the stable local dual indexed by `S m e₀`), and the
  ten hypotheses of the stable cancellation statement under descriptive
  names (`maximal_unstable` through `weight_one`). The conclusion: near the class, `φ x` is the value at
  `germAt hg x` of `singularForm b (s m e₀)`, which is (3.7).

## Use

Given, for every test `f` and class `c`, the data above with `φ = Φ f`,
the theorems give the hypothesis `expansion` of `epsilon_construction`
with `δ c f` the displayed linear form. `epsilon_construction` and the
almost compact version `almostEpsilon_construction` in
`Langlands.Stabilization.Geometric.LocalAlmostEpsilon` then produce the
local maps (3.2) and (3.2′) with the displayed singular values.

The germ expansions and the inputs of the cancellations (the proper-group
comparisons, descent, the elliptic unipotent comparison and the test
restrictions) are hypotheses, as in `Langlands/Stabilization/Ordinary/Local/GermCancellation.md`. No hypothesis
asserts equality of all top germs in the central case.
