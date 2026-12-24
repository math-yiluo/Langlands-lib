# Local representatives of the epsilon values on the Levi subgroup

Source: J. Arthur, *A stable trace formula III. Proof of the main
theorems*, §3: the spaces \(\mathcal H_{\rm ac}(M_v,\zeta_v)\) and
\(\mathcal I_{\rm ac}(M_v,\zeta_v)\) and the definition of cuspidal
functions, pp. 28–29; Proposition 3.1, pp. 29–30; the extension of (3.1)
from the rational classes to all singular arguments, pp. 33–34; the proof
of cuspidality by descent, p. 34 for (a) and p. 38 for (b′)
(`arthur-stable-trace-formula-III`, SHA-256
`47e66b17ffa93aa45ef0be2ccedabfb250685e04521dadcef6874c8dff8e63db`).

Proposition 3.1 gives at a place \(v\) a function \(\epsilon_M(f_v)\) in
\(\mathcal I_{\rm ac}(M_v,\zeta_v)\). Its values are
\(I^{\mathcal E}_M(\gamma_v,f_v)-I_M(\gamma_v,f_v)\) at every
\(\gamma_v\in\Gamma(M_v,\zeta_v)\) (3.1), or the stable distributions
(3.2), (3.2′). The function is cuspidal. An element of
\(\mathcal I_{\rm ac}(M_v,\zeta_v)\) is by definition the family of orbital
integrals of a function in \(\mathcal H_{\rm ac}(M_v,\zeta_v)\). So the
proposition gives a test function on the Levi subgroup whose orbital
integrals are the values of \(\epsilon_M(f_v)\). Cuspidality means that
these orbital integrals vanish at the induced elements. This module states
the proposition in that form, as a representative. It composes
`centralEpsilon_of_ordinaryGerms` and `centralEpsilon_of_stableGerms` of
`Langlands.Stabilization.Geometric.LocalCentralCancellation` with the
extension to all singular arguments and with the descent argument for
cuspidality.

The conclusion `∃ y, orbital y = a f ∧ (Cf f → y ∈ cusp)` has the shape of
the field `weighted` of `EpsilonData.LocalLifts` in
`Langlands.Stabilization.Geometric.TraceRepresentatives`. There `H` is the
local domain `J v`, `a` is `E.a v`, `orbital` and `cusp` are the orbital
map and the cuspidal subspace of the Levi test space at `v`, and `Cf x` is
`x.val ∈ C v`.

## Setting

The setting is that of `LocalCentralEpsilon` and
`LocalCentralCancellation`. `O` is an orbital chart on a height chart `D`
of the totally disconnected group `M` (standing for \(M_v\)). `Z` is a
subgroup with a character `ζ`. `S` is a set of class representatives with
every class a central translate of one in `S`. The quotient
`(centralTests O Z ζ).Q` stands for \(\mathcal I_{\rm ac}(M_v,\zeta_v)\),
and `centralTests O Z ζ` has the test space `centralAc D Z ζ`, standing for
\(\mathcal H_{\rm ac}(M_v,\zeta_v)\). The test space
`centralCompactTests O Z ζ S` has the tests with compact support modulo
`Z` at the classes in `S`. The filter at a semisimple class `c : Y` is
`classFilter p c`, and `centralComponent O S (hY c)` cuts a class to the
heights of the `Z`-orbit of the height of `c`.

## Definitions

- `LeviRealization O Z ζ S p hY orbital`: a test space `Hm` of the Levi
  subgroup at the place, with orbital values `orbital : Hm →ₗ[ℂ] (Γ → ℂ)`
  at the arguments `Γ`, realized in \(\mathcal I_{\rm ac}(M_v,\zeta_v)\).
  The field `cl` takes a test to its class, and `cl_surjective` says that
  every class comes from a test. Every argument `γ` lies over the
  semisimple class `pt γ` and is the element `dual γ` of the local dual
  there. The field `orbital_eq` says that the orbital value of a test `y`
  at `γ` is the value of `dual γ` on the central component at `pt γ` of
  the class `cl y`.
- `acOrbital O Z ζ S p hY pt dual`: the orbital values of the functions in
  `centralAc D Z ζ` at the arguments `dual`, that is, the value of
  `dual γ` on the central component at `pt γ` of the class of the function.
- `acRealization O Z ζ S p hY pt dual`: `centralAc D Z ζ` with
  `acOrbital` and the quotient map as `cl`. This is
  \(\mathcal H_{\rm ac}(M_v,\zeta_v)\) itself as a realization.

## Results

- `OrdinaryGermData.singular_eq_sub d IE I hE hI`: if the coefficients
  `coeffE m r` and `coeff m r` of the given Levi subgroup at the rational
  classes are the values on the basis vectors of two linear forms `IE`
  and `I` on the local dual, then `d.singular = IE - I`. Arthur passes
  from the rational classes \(R_{c_v}(M_v,\zeta_v)\) to the basis
  \(\Gamma_{c_v}(M_v,\zeta_v)\) of the same local dual in this way. The
  proof compares the two forms on the basis (`Basis.ext`).
- `StableGermData.singular_eq d SG h`: in the stable case, if the
  coefficients of the datum of the given Levi subgroup are the values of
  the linear form `SG` on the basis, then `d.singular = SG`.
- `descent_sum_eq_zero top d e coeff vanish`: the descent sum
  \(\sum_L d_L e_L\) vanishes if the coefficient of the top Levi subgroup
  vanishes and the terms of the other Levi subgroups vanish.
- `LeviRealization.exists_lift R ε δ hsing a ha cusp induced hcusp Cf hvan
  f`. Suppose the central component of `ε f` at every class `c` takes the
  values `δ c f` on the local dual (`hsing`). Suppose `a f γ` is
  `δ (pt γ) f (dual γ)` (`ha`). Then there is a test `y` with
  `orbital y = a f`. Suppose also that `a f` vanishes at the induced
  arguments whenever `Cf f` (`hvan`). Suppose a test whose orbital values
  vanish at the induced arguments lies in `cusp` (`hcusp`, the definition
  of cuspidal functions). Then `y ∈ cusp` whenever `Cf f`. The test `y`
  is any preimage of `ε f` under `cl`.
- `weighted_of_ordinaryGerms hC hZ hS P hloc hht hfin g hg Φ hΦ κ data
  bounded R IE I hE hI a ha cusp induced hcusp Cf top d Iε Il descent coeff
  induction f`: Proposition 3.1(a) at a place, as a representative. The
  inputs up to `bounded` are those of `centralEpsilon_of_ordinaryGerms`.
  For each test `f` and class `c`, `IE f c` and `I f c` are linear forms
  on the local dual at `c`, standing for \(I^{\mathcal E}_M(\cdot,f_v)\)
  and \(I_M(\cdot,f_v)\). Their values on the rational basis are the
  coefficients of the given Levi subgroup in `data f c` (`hE`, `hI`). The
  value `a f γ` is the difference of the two forms at `dual γ`, which is
  (3.1) at `γ` (`ha`). At the induced arguments of a test with `Cf f`,
  `descent` is the descent formula
  \(a(f,\gamma)=\sum_L d^G_R(M,L)\,(\hat I^{L,\mathcal E}_R(\gamma,f_L)
  -\hat I^L_R(\gamma,f_L))\) over `𝓛`. Here `coeff` says that the
  coefficient of the top Levi subgroup vanishes, and `induction` is the
  induction hypothesis (1.2) for the other Levi subgroups. The conclusion
  is that for every test `f` there is a test `y` of the Levi subgroup with
  `orbital y = a f`, and `y ∈ cusp` whenever `Cf f`. The proof takes `ε`
  from `centralEpsilon_of_ordinaryGerms`. It identifies
  `(data f c).singular` with `IE f c - I f c` by
  `OrdinaryGermData.singular_eq_sub`, and it applies
  `LeviRealization.exists_lift` with `descent_sum_eq_zero`.
- `weighted_of_stableGerms … R SG hSG a ha cusp induced hcusp Cf top e Sl
  descent coeff vanish f`: Proposition 3.1(b) and (b′) at a place, as a
  representative. Here `O` is the chart of the stable orbital integrals of
  \(M_v\) or of \(\widetilde M'_v\), and `data f c` is a
  `StableGermData`. `SG f c` is the stable distribution
  \(S^G_M(\cdot,f_v)\) (or \(S^G_M(M'_v,\cdot,f_v)\)) as a linear form on
  the stable local dual, with the coefficients of the datum of the given
  Levi subgroup as its values on the basis (`hSG`). The value `a f γ` is
  `SG f (pt γ) (dual γ)`, which is (3.2) or (3.2′) at `γ`. The descent
  formula is \(a(f,\gamma)=\sum_L e^G_R(M,L)\,\hat S^L_R(\gamma,f^L)\)
  over `𝓛`. The coefficient of the top Levi subgroup vanishes (`coeff`),
  and the terms of the other Levi subgroups vanish (`vanish`). For
  \(M'=M\) this vanishing comes from the stability given by the induction
  hypothesis and from the instability of \(f_v\). When \(M'\neq M\),
  Arthur's descent formula is \(S^G_M(M'_v,\delta'_v,f_v)=0\). It is the
  case of a sum with zero coefficients. The conclusion has the same form
  as in the ordinary case.

## Scope

The values are cuspidal for every test with `Cf f`. Arthur's argument
gives cuspidality for every test, which is the case `Cf = fun _ => True`.

Hypotheses not proved here:

- the hypotheses of `centralEpsilon_of_ordinaryGerms` and
  `centralEpsilon_of_stableGerms`, listed in
  `LocalCentralCancellation.md`, in particular the two cancellation
  statements;
- the realization `R` of the Levi test space (for
  \(\mathcal H_{\rm ac}(M_v,\zeta_v)\) itself, `acRealization` provides
  it);
- the description of the weighted orbital integrals and of the stable
  distributions at the arguments by linear forms on the local duals
  (`IE`, `I`, `SG` with `hE`, `hI`, `hSG`, `ha`);
- the condition `hcusp` relating the cuspidal subspace of the Levi test
  space to the induced arguments;
- the descent formulas at the induced arguments and the vanishing of
  their terms (`descent`, `coeff`, `induction`, `vanish`).
