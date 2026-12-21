# Regular elliptic orbital integrals for SL₂

`OrbitalStatement` specializes the [two-character
expansion](LabesseLanglands.md) to the actual orbital integrals of
$G=\mathrm{SL}_2$ over a number field $F$. The test $f$ is continuous
with compact support on $G(\mathbb A)$, which includes the smooth
compactly supported case. Use the trivial auxiliary centre of
Labesse–Langlands (1979), p. 755.

## Classes and measures

For a nonsplit trace $t$ write $b_t$ for its [geometric class](TraceIndex.md).
`OrbitalData` gives independent rational and adelic representatives
over each $b_t$. At $y$ in its adelic locus, write $I_y$ for the
centralizer in $G(\mathbb A)$. Use `dg.full` for the ambient Haar
measure and the Haar and compatible quotient measures in
`RegularOrbitalMeasures` for $I_y$ and $I_y\backslash G(\mathbb A)$.
The centralizer measures transform by conjugation. The value on an
adelic class $a$ represented by $y$ is
$$
O_a(f)=\int_{I_y\backslash G(\mathbb A)} f(x^{-1}yx)\,d\dot x.
$$
`M.diagonal f t c` uses the principal image of the representative of
the rational class $c$ in the same formula. The statement asserts that
this equals $O_{\ell(c)}(f)$ for localization $\ell$ and that the
family $O_a(f)$ has finite support over all pairs $(t,a)$.

For each quadratic field $E$, let $T_E$ be its norm-one torus in
the specified square root coordinates. Use [adelic volumes](../AdelicVolume.md)
`V E` on these tori and set
$$
v_E=\operatorname{vol}_{V_E}(T_E(F)\backslash T_E(\mathbb A)^1).
$$
This anisotropic torus has no nontrivial rational character, so the
norm-one subgroup in the volume is the full adelic torus. The
definition `traceVolume` reads $v_t$ from either point of trace
$t$. The first volume identity states $v_t=v_E$ for every such point
in $T_E(F)$. The formula holds for arbitrary choices of the volume
factors. For the measure convention of (5.7), use the centralizer Haar
measure transported from `V E` by the torus embedding and a general
linear conjugator. Thus the same torus measure enters the volume and
the denominator of the quotient integral.

## Matching and the sum

Write $S_t(f)=\sum_{a\in A_{b_t}} O_a(f)$ for the unsigned adelic
sum. The centralizers are tori, whose local signs are $+1$. The
transfer to the identity datum is any $f_0$ with
$S_t(f_0)=S_t(f)$ for all $t$. For the quadratic data take functions
$h_E$ on $T_E(\mathbb A)$. `torusValue` evaluates $h_E$ at the
principal image of $z\in T_E(F)$ via `rationalTorusEquiv`.
`OrbitalData.MatchesTori` asks for the nontrivial character case of
Kottwitz (9.3.1) in [determinant coordinates](Determinant.md),
$$
h_E(z)=\sum_{a\in A_{b_t}}\epsilon_{E/F}([\det g_a])\,O_a(f),
\qquad t=\operatorname{tr}(z).
$$
Here $g_a$ transports the reference matrix of $z$ to a representative
of $a$. The expression uses the quadratic Artin character. Only
regular $z$ occur. The assertion takes matching as input.

The resulting family $h_E(z)$ on all these rational points has
finite support. With $R_t(f)=\sum_c O_{\ell(c)}(f)$ the identity is
$$
\sum_t v_t R_t(f)=\tfrac12\sum_t v_t S_t(f_0)
 +\sum_E\iota(G,T_E)\,v_E\sum_{z\in T_E(F)}'h_E(z).
$$
This is the stable term and (5.9) with the coefficient from the
[global dictionary](Comparison.md). The prime removes $1,-1$. The
index two in (5.8) and the two regular inverse points of each trace
give the two divisors of two.

The last clause uses the explicit inputs `KottwitzVolume` and
`OnoVolume` at all the indicated torus models. They equate the
respective volumes to the relative Tamagawa factors. It concludes
$v_G=1$, $v_E=2$, $\iota(G,T_E)=1/4$ and hence
$$
T_e^{\rm reg}(f)
 =v_G\sum_t S_t(f_0)+\sum_E\tfrac14\,v_E\sum_{z\in T_E(F)}'h_E(z),
\qquad T_e^{\rm reg}(f)=\sum_t v_t R_t(f).
$$

## Sources

* Labesse and Langlands, *L-indistinguishability for SL(2)*,
  `labesse-langlands-1979-l-indistinguishability-sl2`,
  `fa8caeff1c665eda645902d9c60c682347b141700a73d5f033c5fd0bb956745c`,
  §5, pp. 755–757, (5.7)–(5.9) and the prime on the torus sum.
* Kottwitz, *Stable trace formula: elliptic singular terms*,
  `kottwitz-1986-elliptic-singular-terms`,
  `149834aeeb299d6c591b89fbe0cb26e6b188a2a0cd04fcebfca8a8d925e0a538`,
  §8.2, pp. 390–391, and §§9.1–9.6, pp. 391–395,
  in particular (9.3.1), (9.6.1) and (9.6.4)–(9.6.5).
