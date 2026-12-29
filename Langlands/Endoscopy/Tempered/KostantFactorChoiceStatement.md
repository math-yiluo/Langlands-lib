# The first factor in an ordinary Lie diagram with a central shift

`Langlands.Endoscopy.Tempered.KostantFactorChoiceStatement` applies the
Kostant calculation of $\Delta_I$ to `LieTrace.OrdinaryContext.FactorChoice`.
It is derived from Kottwitz, *Transfer factors for Lie algebras*, §§5.5–5.9,
pp. 136–137, and the use of the splitting factor in AGIKMS, Appendix D,
Lemma D.3.1, pp. 185–188. Allowing an additive central tangent accounts
for the passage from the simply connected cover of the derived group to
a reductive group. Root characters are trivial on the center.

Work over a nonarchimedean local field $F$ with separable closure $K$.
Take an ordinary context with affine groups $G,S,H$ locally of finite type,
$S$ connected reductive, an ordinary Lie diagram and a factor choice $b$.
Write $T$ for the torus of its target chart in $S$ and $T_{\rm sc}$ for
the associated torus on the cover. Use the splitting of the cover in this
context. Scale its pinning by the principal coefficients and suppose good
characteristic. Take a regular Cartan point $z$, a chart with its group
map given by inverse affine base change, a fixed Kostant endpoint with the
same characteristic, and a transporter to it. Assume its conjugation
induces $e$ from the pinned torus to $T_{\rm sc,K}$.

Suppose the target chart's rational torus tangent, transported to $K$,
is the image of $z.\xi$ under $e$ followed by the projection to $T_K$,
plus the image of a tangent $s$ under a homomorphism $w:Z\to T_K$ whose
composite into $S_K$ is central. In Lean the sum of these tangents is a
product of points over the dual numbers. Then `b.I = 1`. This gives the
first-factor input used in `WhittakerWeilCoefficientStatement`. Existence
of such a presentation of the target tangent is an assumption.
