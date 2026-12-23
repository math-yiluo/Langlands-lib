# Proposition 3.1 at a place, from the germ cancellations

Source: J. Arthur, *A stable trace formula III. Proof of the main
theorems*, §3: the statement of Proposition 3.1, printed pp. 29–30; the
expansions and cancellations (3.3)–(3.4), pp. 30–31, and (3.5)–(3.7),
pp. 34–36; the construction of \(c\epsilon_M(f_v)\) and
\(\epsilon_M(f_v)\), pp. 32–33; Corollary 3.2, (3.8)–(3.9), pp. 38–39
(`arthur-stable-trace-formula-III`, SHA-256
`47e66b17ffa93aa45ef0be2ccedabfb250685e04521dadcef6874c8dff8e63db`).

Arthur proves Proposition 3.1 at a finite place \(v\) in two steps. First,
near each semisimple class, the germ expansions of the two weighted orbital
integrals and the cancellations (3.3)–(3.7) show that the difference is the
germ of an orbital integral of \(M_v\) (or a stable orbital integral of
\(\widetilde M'_v\)). Second, the local pieces are glued by a finite
partition of unity to a function \(c\epsilon_M(f_v)\) in
\(\mathcal I(M_v,\zeta_v)\), and \(\epsilon_M(f_v)\) is obtained by
subtracting an almost compact correction. This module joins the two
steps. It bundles the data of one class into the structures
`OrdinaryGermData` and `StableGermData`. It then composes the theorems
`ordinary_expansion` and `stable_expansion` of
`Langlands.Stabilization.Geometric.LocalCancellation` with
`centralEpsilon_construction` of
`Langlands.Stabilization.Geometric.LocalCentralEpsilon`. The two
cancellation statements of
`Langlands.Stabilization.Ordinary.Local.GermCancellation` are hypotheses
of the theorems here; this module does not prove them.

## Setting

In the section `Data`, `A` is an orbital test space, `F` a filter on its
regular indices and `hg : IsGerm A F g₀` a germ representative, as in
`LocalCancellation`. In the section `Central`, the setting is that of
`LocalCentralEpsilon`. `O` is an orbital chart on a height chart `D` of the
totally disconnected group `M` (standing for \(M_v\)). `Z` is a subgroup
with a character `ζ`. `S` is a set of class representatives with every
class a central translate of one in `S`. The quotient
`(centralTests O Z ζ).Q` stands for \(\mathcal I_{\rm ac}(M_v,\zeta_v)\),
and `centralCompactTests O Z ζ S` is the test space of
\(\mathcal H(M_v,\zeta_v)\) at the classes in `S`. The filter at a
semisimple class `c` is `classFilter p c`.

## Definitions

- `OrdinaryGermData hg φ`: the data of (3.3)–(3.4) at one class for a
  regular difference `φ`. These are the arguments of
  `OrdinaryGermCancellationStatement` with `X = A.Index`, together with
  the two hypotheses `expansion` and `shalika` of `ordinary_expansion`.
  `Λ` indexes \(\mathcal L(M)\), `m` and `a` are \(M\) and \(G\), and
  `R l` indexes the germs at \(L\). `germ`, `germE` are
  \(g^L_M\), \(g^{L,\mathcal E}_M\), and `coeff`, `coeffE` are
  \(I_L(\alpha,f_v)\), \(I^{\mathcal E}_L(\alpha,f_v)\). The field
  `expansion` says that near the class `φ` is the difference of the
  expansions (3.3). The field `shalika` says that the germs at \(M\) of
  the rational classes are the Shalika coordinates in the basis `basis` of
  the local dual. The fields `proper_germ` through `parabolic_coeff` are
  the hypotheses of the cancellation statement, explained in
  `Langlands/Stabilization/Ordinary/Local/GermCancellation.md`.
- `OrdinaryGermData.singular d`: the linear form
  `singularForm d.basis (fun r => d.coeffE d.m r - d.coeff d.m r)` on the
  local dual. It takes the basis vector of \(\alpha\) to
  \(I^{\mathcal E}_M(\alpha,f_v)-I_M(\alpha,f_v)\)
  (`OrdinaryGermData.singular_basis`).
- `StableGermData hg φ`: the data of (3.5)–(3.7) at one class for a
  stable regular difference `φ`. These are the arguments of
  `StableGermCancellationStatement` with `X = A.Index`, with the
  hypotheses `expansion` (the sum of (3.5) and (3.6)) and `shalika` of
  `stable_expansion`. `germ m e₀` and `coeff m e₀` are the germs
  \(h^{\widetilde M'}_{\widetilde M'}(\cdot,\sigma')\) and the
  coefficients \(S^G_M(M'_v,\sigma',f_v)\) of the datum of the given Levi
  subgroup.
- `StableGermData.singular d`: the linear form
  `singularForm d.basis (d.coeff d.m d.e₀)` on the stable local dual
  (`StableGermData.singular_basis`).

## Results

- `OrdinaryGermData.eventuallyEq hC d`: under
  `OrdinaryGermCancellationStatement`, near the class `φ x` is the value
  of `d.singular` at `germAt hg x`. This is Arthur's (3.4), and the proof
  is `ordinary_expansion` applied to the fields of `d`.
- `StableGermData.eventuallyEq hC d`: the same under
  `StableGermCancellationStatement`, which is (3.7), by
  `stable_expansion`.
- `centralEpsilon_of_ordinaryGerms hC O hZ hS P hloc hht hfin g hg Φ hΦ κ
  data bounded`. Proposition 3.1(a), without its cuspidality assertion,
  together with (3.8), at a place with a central character. The inputs are
  `Φ f`, the regular difference
  \(I^{\mathcal E}_M(\gamma_v,f_v)-I_M(\gamma_v,f_v)\), which transforms
  under `Z` by `ζ⁻¹` (`hΦ`), and the almost compact correction
  `κ f`, standing for \(c^{\mathcal E}_M(f)-c_M(f_v)\). For every test
  `f` and class `c`, `data f c : OrdinaryGermData (hg c) (fun j => Φ f j)`
  gives the data at `c`. The conclusions are as follows. There is a unique
  linear map `ε` into `(centralTests O Z ζ).Q` whose value at every index
  `i : ι` of the chart is `Φ f i`, which is (3.1) at these classes. Every such `ε` has `ε f + κ f` in the
  image of the classes with compact support modulo `Z`, which is (3.8).
  On the local dual at every class `c`, the central component of `ε f`
  takes the values of `(data f c).singular`.
- `centralEpsilon_of_stableGerms hC …`: Proposition 3.1(b) and (b′),
  without the cuspidality assertion, together with (3.9). Here `O` is the
  chart of the stable orbital integrals of \(M_v\) or of
  \(\widetilde M'_v\), and `data f c` is a `StableGermData`. The
  conclusions have the same form, with `(data f c).singular` as the
  singular values.

Both theorems are `centralEpsilon_construction` with
`δ c f = (data f c).singular`. The hypothesis `expansion` there is
`(data f c).eventuallyEq hC`.

Cuspidality is the separate theorem `isCentralCuspidalOn_of_descent` of
`LocalCentralEpsilon`. Its hypothesis `hsing` is the last conclusion of
the theorems here.

## Scope

Hypotheses not proved here:

- the cancellation statements `OrdinaryGermCancellationStatement` and
  `StableGermCancellationStatement`;
- the germ data at every class and test (the fields of `OrdinaryGermData`
  and `StableGermData`: the germ expansions and the comparisons of germs and
  coefficients at proper Levi subgroups, by descent and in the central
  case);
- the hypotheses of `centralEpsilon_construction`: the central translation
  of orbital values (`hZ`), the presentation `P` of the tests with compact
  support modulo `Z` at the classes in `S`, the finiteness of the local
  duals (`hfin`), the locally constant height (`hloc`, `hht`), and the
  compact bound `bounded` on the support of `Φ f + κ f` at the classes in
  `S`.

No hypothesis asserts that all the top germs agree in the central case.
The central case uses the elliptic and parabolic alternatives
(`elliptic_germ`, `parabolic_coeff`).
