# Systems of functions on the roots of semisimple centralizers

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.9(1)–(2), printed p. 209, specifies two conditions on a
system $B$ for a quasi-split space with inner twist. `IsSystemB` is
the predicate on the functions in geometric point coordinates.

Use $\Omega=\overline F$, $\Gamma=\Gamma_F$ and the natural action
`σ` on $G(\Omega)$. `D` is the `Endoscopy.TwistedSpace` of geometric
points and `S` the set of rational semisimple elements in it.
`CentralizerRootData` records for each $\eta\in S$ the geometric
points `C η` of the **connected** centralizer $G_\eta$, a maximal
torus in it, the absolute roots in their Euclidean space `E η`,
their characters on that torus, and the quasi-split action on roots.
The realizations of the groups, tori, root systems and actions are
inputs. The structure records subgroup inclusions and the character
maps. It does not characterize connectedness or maximality.

1. `IsRootFunctionB` imposes the component, Weyl, sign and quasi-split
   Galois invariance conditions of II.1.8 at each $\eta$.
2. If $x\sigma(x)^{-1}\in G_\eta$ for every Galois element and
   $\eta'=x^{-1}\eta x$, compare the functions via the inner twist
   $\operatorname{Ad}(x)\colon G_{\eta'}\to G_\eta$.
   `TwistedSpace.conj x` sends $\eta$ to $\eta'$.

`MatchesRoot` expresses the comparison on chosen maximal tori.
Conjugate the transported torus onto the chosen torus of $G_\eta$
by $z\in G_\eta(\Omega)$. A root $\alpha'$ corresponds to $\alpha$
if $\alpha'(t')=\alpha((zx)t'(zx)^{-1})$ for every geometric torus
point $t'$. The subgroup image equality ensures that the right hand
side can always be evaluated. Characters of tori over an algebraically
closed field are determined by these values. The condition applies
for every matching pair, since changing the adjusting conjugator
changes the identification by a Weyl element. The two Galois actions
have different roles here. The test on $x$ uses the natural action,
while the invariance in (1) uses the quasi-split action.
