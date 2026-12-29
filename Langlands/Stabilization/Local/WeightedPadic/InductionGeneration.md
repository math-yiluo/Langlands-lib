# Generating families for rational tempered traces

`InductionGenerationStatement` asks for an expansion of whole families of
twisted distributions, together with a level finiteness assertion on
tempered representatives. It is a derived formulation of the elliptic
induction step. It does not assert Paley–Wiener realization.

## Data and assertions

Let $M$ be a rational twisted source over a nonarchimedean local field of
characteristic zero, with admissible character. A `TemperedInducingFamily`
chooses a rational twisted Levi $N$ with admissible character, a parabolic
chart `Q`, full height lattice coordinates in a small real vector space
and one `TemperedOmega` of $N$. The normalized induced action uses
`SameRestriction` and `Induces` of `TwistedInduction`. For each imaginary
parameter $s$, an ambient `TemperedOmega` is required to have trace
$D(s)$ equal to the integrated twisted trace of the induced action, with
measure `M.D.dg`. Only equality of distributions is required of these
representatives.

There should be a collection $D_j$ indexed by a type in universe zero with
the following properties.

* One maximal split torus of the underlying group factors through each
  embedded Levi as a morphism of group schemes over the field.
* For each compact open $H$, outside a finite set of indices every chosen
  ambient representative has zero $H$-fixed space, uniformly in $s$.
* Every ambient tempered twisted trace belongs to the complex span of the
  $D_j(s)$.
* Every family tested by `OnInductions` in `UniformTraceImage` belongs to
  `inducedFamilySpan`. For an inducing lattice $\Gamma$ this means a finite
  linear combination, as a function of $\nu$, of terms
  $$
  e_y(\nu) D_j(t+r\nu),\qquad
  e_x(r\nu)=e_{p(x)}(\nu).
  $$
  Here $y\in\Gamma$, $t$ belongs to the parameter torus of $D_j$, $p$
  maps the lattice of $D_j$ additively to $\Gamma$, and $r$ is a dual
  homomorphism of tori. The notation $e_x$ means `phase x`.

The last assertion requires a single identity at all parameters including
reducibility points. It is stronger than membership in a span at each point
separately. The finite set in the second assertion concerns the representatives
before applying a linear form.

## Origin of the formulation

The sources are J.-L. Waldspurger, *La formule des traces locale tordue*,
arXiv:1205.1100v2, `waldspurger-2012-formule-traces-locale-tordue`, SHA-256
`1b9968515769449494c58d418cd3ddf79bbeed48f2b8b4ff02d2de8d81abc89d`,
§§2.5–2.6 pp. 37–38, §§2.9–2.12 pp. 42–47, §3.24 pp. 92–93 and §6.2
pp. 129–130, and *La formule de Plancherel pour les groupes p-adiques,
d'après Harish-Chandra*, `waldspurger-2003-plancherel`, SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`,
Theorem VIII.1.2 and Remark VIII.1.3(i), p. 321.

The intended choice takes representatives of the imaginary orbits of
elliptic inducing data up to conjugation and scalar, with the inducing
Levis containing the fixed minimal Levi of §6.2. Its split torus gives the
first condition. The representation attached to a lifted elliptic datum
in §2.9 can be reducible. This explains why the chosen $D_j$ may use
reducible inducing representations even though `OnInductions` tests
ordinary-irreducible ones. The decomposition of §2.9, the induction
identity of §2.10 and the minimality criterion of §2.11 explain the
spanning condition. For the family assertion one applies the decomposition
in the inducing Levi at zero, twists that fixed finite relation by each
imaginary parameter and induces in stages. In passing to the chosen
representative one needs the parameter translation $t$, the pullback
$r$ for the Levi height projection and the phase for any change of
rational origin. A constant scalar on a lift enters the linear coefficient.
This description uses equality of trace distributions and does not choose
a convention for transporting lifted normalizers.

For level finiteness the ordinary induced representations from discrete
series meeting $H$ involve only finitely many inducing orbits by the 2003
result. The quotient of compatible twists in §3.24 is finite modulo the
periods and the directions fixed by the twisted Weyl element. In the
elliptic case §2.11 identifies these directions with those of the inducing
twisted Levi. The remaining Weyl choices are finite. One uses the induced
representations themselves as ambient representatives for this argument.
The statement records the consequences needed from this reasoning, including
realization in rational charts and the small indexing type. The module does
not prove those consequences or require a classification of the collections.
