# Proof of twisted stabilization at each radius from the spectral identity on pairs

`heckeHypothesis` proves [HeckeHypothesisStatement](HeckeHypothesis.md), the
conditional form of Arthur, *The endoscopic classification of
representations*, §3.2, (3.2.3) and Hypothesis 3.2.1, pp. 134–137, and Mok,
arXiv:1206.0882v5, §4.2, (4.2.1) and Hypothesis 4.2.1, pp. 88–90, with the
equality at individual pairs of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, X.8.1 (2), p. 1241, as the spectral input
`B.SpectralIdentity d`. The implemented proof is a formal deduction from the
fields of `HeckeHypothesis.Laws` and the hypotheses of the statement; it does
not follow a printed argument. Every hypothesis of the statement and every
field of `Laws` is used.

Throughout, `H` denotes the Hecke Levi datum `levi C M r₀` of
[HeckeOrigin](HeckeOrigin.md), built from the model `M`, the test chart `C`
and the reference label `r₀`.

## The split centre and the cofinal comparison

`HeckeOriginStatement` (the field `origin`) is applied to `C`, `M`, `r₀`,
`S`, `N`, `d`, the inversion `X.D.θ z = z⁻¹` on the canonical split centre
and the realization `M.Realizes K S N d`.

- Its first clause is `Subsingleton M.A`: the fixed height space is trivial.
  This is the first conjunct of the conclusion, and it is also the instance
  used below by `HeckeHypothesis.evaluation_of_radius`.
- Its last clause, applied to `I` and the hypothesis `AtLevels C M r₀ N S d I`
  on the selected operators of `M`, gives `H.Cofinal S N d I`.

## Coefficients, distribution and pair traces

`AdelicSpectralIdentityStatement` (the field `identity`) is applied to `B`,
`M`, `N`, `d`, the realization, `B.Inputs N` and `P.full : B.Exhausts false`.
Of its six clauses the proof uses the second, third and fourth, which are
equivalences:

- the second, from left to right, turns `B.SpectralIdentity d` into
  `d = B.coefficients`;
- the third, from right to left, turns it into `B.UnitTraceIdentity M`;
- the fourth, from right to left, turns that into `B.TraceIdentity M`, the
  pair trace identity on both test classes of X.5.9.

For the distribution, rewrite `d` as `B.coefficients`. The second clause of
`AdelicDiscreteDecompositionStatement` (the field `decompose` of the field
`trace`), applied to `B`, `N` and `B.Inputs N`, is exactly
`S.trace B.coefficients = B.distribution`.

## Transfer and one level for all active data

`HeckeCoverageStatement` (the field `coverage`) is applied to the fields
`chart`, `levels`, `unit`, `whittaker`, `product`, `normalization` and
`transfer`, then to `H`, `P`, `N`, `d`, `I`, `ε`, the Artin product
`HasArtinProduct ε`, the orbital charts at every datum, the test chart `C`,
`B.Inputs N` and the cofinal comparison of the first section. It gives
`P.Transfers`, a conjunct of the conclusion, and `P.Covers H N d I`.

## Evaluation on every Hecke test

`HeckeTestChartStatement` (the field `chart`, passed the fields `levels` and
`unit`) applied to the test chart `C` gives an equivalence
`e : X.D.space ≃ T.Test` with `(e f).val = f.val` for every `f`, and,
eventually in `V` along `atTop`, the conditions `X.V ⊆ V`,
`f.val ∈ X.Level V` and `IsUnitOff K.L V (e f).val`.

For each Hecke test `f`:

- `HeckeHypothesis.radius_on_display`, applied to `C`, `r₀`, `N`, `d`, `I`,
  the inversion on the split centre, the realization, `AtLevels`, `f`,
  `e f`, `(e f).val = f.val` and the eventual conditions above, gives
  `I t f = piece S N d t (e f)` for every `t ≥ 0`.
- `HeckeHypothesis.evaluation_of_radius`, applied to `N`, `d`, `I`, `f`,
  `e f`, the same equality of functions, the realization, `B.Inputs N`,
  `B.TraceIdentity M` and these radius equalities, gives
  `HeckeHypothesis.Evaluation B M N d I f (e f)`.

So `e` witnesses the existential conjunct of the conclusion. By the fields of
`Evaluation`, at every level `V ⊇ ram` at which `e f` has outside units a
matching family exists, and for every matching family `g` and every `t ≥ 0`
the value `I t f` is the sum over the infinitesimal characters of imaginary
norm `t` of the inner sums over outside characters, both of `M.value` at
frequency zero and of `B.pairTrace g`; the zero-height coefficient of `M` at
each pair is `B.pairTrace g`; and the values `I t f` sum over `t ≥ 0` to
`S.trace d (e f)`.

## Twisted stabilization

`HeckeTwistedStatement` (the field `twisted`) is applied to the fields
`centre`, `trace`, `fixed`, `pairs`, `component`, `proper`, `dictionary` and
`ordinary`, then to `H`, `P`, `N`, `d`, `I`, `R`, `D.Inputs`, the
admissibility of `P.system`, the Hecke expansions `ExpandsAt X.V (I t) (R t)`
for `t ≥ 0`, the semi-finiteness `S.IsSemiFinite N d` (the first part of
`M.Realizes K S N d`), `B.Inputs N`, `PreservesSize B N`, the pair identities
and `P.Covers H N d I`. The pair identities `AtPairs B d V` for
`X.V ⊆ V` and `ram ⊆ V` are `B.SpectralIdentity d` at `V`: both unfold to
`∀ ν c, S.part d V ν c = B.atPair V ν c`, and the condition `X.V ⊆ V` is not
needed. The result is the equality `P.system.iota j = B.weight j` of all
weights, `P.Identity t (I t)` for every `t ≥ 0` and
`P.system.Stabilizes I R P.forms`, the last three conjuncts of the conclusion.
