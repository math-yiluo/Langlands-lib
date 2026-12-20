# The obstruction character expansion in one geometric class

R. E. Kottwitz, *Stable trace formula: elliptic singular terms* (1986),
§9.6, pp. 394–395, passes from the rational orbital sum (9.6.1) to the
character expansion (9.6.5). `AdelicRegroupingStatement` isolates this
step for one fixed geometric class $z$. In that application $z$ is the
class of the image of $\gamma_0$ under an inner twist. The definition
allows the rational fibre of $z$ to be empty.

## Points, representatives and measures

Let $G$ be a group scheme over a number field $F$, with affine total
space, locally of finite type, separated and quasi-compact over $F$.
Use `RationalClasses F G z` and `AdelicClasses F G z` of `AdelicFibre`,
with localization $p$ between them. The set `adelicLocus` consists of all
points of $G(\mathbb A_F)$ in the prescribed geometric adelic class.
Choose a representative $r_c$ of each rational class and a representative
$s_a$ of each adelic class independently. `diagonalPoint` sends $r_c$ to
its adelic image, and `adelicPoint` uses $s_a$ itself.

Fix a Haar measure $dg$ on $G(\mathbb A_F)$. The measure family is
`Langlands.BaseChange.RegularOrbitalMeasures` for the identity twist on
`adelicLocus`. This structure supplies a two-sided Haar measure on the
full point centralizer of every $y$ in the locus and a compatible Borel
quotient measure $d\dot g_y$ for $dg$. The structure accepts any set as
its locus, including one containing singular points. The additional
condition `CentralizerMeasuresConjugate` requires that conjugation by
$g^{-1}$ push the centralizer measure at $y$ to that at $g^{-1}yg$.

For a complex-valued function $f$ on the adelic points, assume the orbit
functions are integrable on these quotients. `orbitalValue` uses
`Langlands.TraceFormula.orbitalIntegral`, with no discriminant factor,

$$
 O_y(f)=\int_{G(\mathbb A_F)_y\backslash G(\mathbb A_F)}
 f(g^{-1}yg)\,d\dot g_y.
$$

Write $R_c$ for this integral at the diagonal image of $r_c$ and $O_a$
for its value at $s_a$. Assume the function $a\mapsto O_a$ has finite
support. In the application the measures must be the canonical ones of
§9, the centralizers are connected in the range used there, and the
support bound comes from §§7–8. The statement retains integrability
and the support bound as hypotheses.

## Arithmetic inputs

Let $K$ be a finite abelian group. For every $a$ take a character
$\mathrm{obs}(a):K\to\mathbb C^\times$ that is trivial exactly on
$a\in\operatorname{im}(p)$, and take a complex weight $e(a)$ equal to
one on that image. These are the properties needed of the obstruction of
§6.5 and the product of local signs on p. 395. Their construction, the
rationality criterion of Theorem 6.6 in these indices, and the global sign
identity are separate arithmetic inputs.

For real constants $\tau_I,\tau_G$, `CentralizerCount` requires that for
every rational section $x$ over $z$ the full centralizer be represented by
some smooth geometrically connected $i:I\to G$, with finite relative Hasse
kernel $D_i$ satisfying

$$
 \tau_I |D_i|=\tau_G |K|,\qquad
 D_i=\ker[\ker^1(F,I)\longrightarrow\ker^1(F,G)].
$$

In (9.6.1)–(9.6.5) the specializations are $K=\mathfrak K(I_0/F)$,
$\tau_I=\tau(I_0)$ and $\tau_G=\tau_1(G)$. The displayed equation is the
combination of the dual cokernel count (9.6.3), the ratio on p. 395 and
the required Tamagawa number comparison. The module assumes that equation
at the level of Hasse kernels. It does not assume a count of the fibres of
$p$ or an equality of orbital sums.

## Conclusions and dependencies

The statement gives (9.6.4) at every adelic class,

$$
 |K|^{-1}\sum_{\kappa\in K}\mathrm{obs}(a)(\kappa)
   =\mathbf 1_{\operatorname{im}(p)}(a),
$$

finite support of $c\mapsto R_c$ and of
$(a,\kappa)\mapsto \mathrm{obs}(a)(\kappa)e(a)O_a$, and the equality

$$
 \tau_I\sum_c R_c
 =\tau_G\sum_a\sum_{\kappa\in K}\mathrm{obs}(a)(\kappa)e(a)O_a.
$$

The outer sums are `finsum` over the actual class types. The support
conclusions justify their use even for infinite index sets. Orthogonality
of characters gives the indicator. Conjugation of quotient measures and
uniqueness for the Weil formula give $R_c=O_{p(c)}$. The relevant Library
results are `Langlands.BaseChange.isCompatible_map_twistedConj`,
`Langlands.QuotientIntegration.IsCompatible.unique` and
`Langlands.BaseChange.twistedOrbitalIntegral_map_conj`. With
`AdelicFibreStatement` a nonempty fibre contributes $|D_i|$ copies of the
same value. Empty fibres contribute zero by the indicator, independently
of the weight there. This describes the reduction underlying the
statement. The module supplies no proof of the arithmetic or analytic
inputs and does not sum over geometric classes or compare with endoscopy.
