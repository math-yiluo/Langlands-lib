# The two paths in the classical standard-module diagram

`Langlands.Endoscopy.CoTempered.MainDiagram.Commutes` expresses the part
of AGIKMS Theorem 6.5.1 used in Corollary 6.5.2. All spaces are the
[normalized smooth inductions](MaximalReduction.md) of `Inducing`, with
right translation by the same topological group. `Commutes` takes two
self-intertwiners, an intertwiner between the inductions, and a scalar
function. It imposes no co-tempered condition. This allows the general
irreducible conjugate-self-dual GL block of §6.4.

## Columns and rows

The following table gives the interpretation of a `Column P₂ I` in the
notation of pp. 111–114. The letters in the Lean column stand for inducing
data, and each arrow acts on their section spaces.

| Data | Induction | Arrow to the next row |
| --- | --- | --- |
| `P₂` | $I_{P_2}(\pi_{M_2})$, ordered by decreasing exponents | `reorder`, the operator $R(w_2)$ |
| `P₁` | $\mathcal I(\mathfrak m_{\rm GL})\times\mathcal I(\mathfrak m_0)\rtimes\tau_0$ | `quotient`, the surjection given by $R(w_1)$ with codomain its image |
| `I` | $I_P(\pi_{\rm GL}\boxtimes\pi_0)$ | `includeImage`, the injection induced by the subrepresentation in the reverse ordering |
| `P₀` | ${}^c\mathcal I(\mathfrak m_{\rm GL})^\vee\times{}^c\mathcal I(\mathfrak m_0)^\vee\rtimes\tau_0$ | |

`long` is the composite of `quotient` with `includeImage`.
`vertical` is $V=\mathtt{quotient}\circ\mathtt{reorder}$.
`selected` precomposes $V$ with the map into the first row from
$\mathcal I(\mathfrak m)\rtimes\tau$. For $\kappa=1$ this map comes from
$\tau\hookrightarrow\Delta([-\alpha,\alpha]_{\rho_{\rm GL}})\rtimes\tau_0$.
For $\kappa=1/2$ the standard module is already the first row, and one
can take the identity. The definitions allow an explicit change of model.

On the entire first row let $T$ be the normalized self-intertwiner
for $w'_u$, and on `I` let $A$ be the normalized operator for $w_u$
including the paired Levi action once. The two paths are
$\mathtt{acrossDown}=VT$ and $\mathtt{downAcross}=AV$. With scalar function

\[
 h(s)=\frac{\gamma_A(s,{}^c\psi_{\rm GL}\otimes\psi_0,\psi_E)}
 {\gamma_A(s,{}^c\psi_{\rm GL}\otimes\phi_{\pi_0},\psi_E)},
\]

`Commutes T A V h` asks for a nonzero $c$ obtained by holomorphic
[extension of the quotient](../ArthurGamma.md) at zero and the equality
$AVv=c\,VTv$ for every $v$. Thus the horizontal arrow at `I` is $c^{-1}A$.
The bottom dotted arrow may have a pole on the whole of `P₀`.
The predicate makes no assertion of regularity there.

These are definitions. The group and parabolic data, identification of
the intertwiners and scalar function, and the image and injectivity
properties of a column have to be supplied in an application. The
commutation predicate alone asks nothing about how a column is obtained,
the image of `selected` or the action on the tempered residual summand.

The source is Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
§6.4 pp. 109–114, Theorem 6.5.1 p. 114, Steps 3–5 pp. 115–118 and
Corollary 6.5.2 p. 118.
