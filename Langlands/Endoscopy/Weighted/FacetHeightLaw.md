# Height distributions with a finite grade action

`Facet.HeightLawStatement` states a two-field comparison derived from
Waldspurger, *Endoscopie et changement de caractéristique, intégrales
orbitales pondérées*, §4.1, Proposition 4.5 and Corollary 4.6. It uses
the distributions needed in §§5.3 and 6.9. This module proves the
single-field identities below and states the comparison.

## Probability normalization

Use `FacetInheritedParabolic` and write \(Q=LU\), with \(T\) the roots
of \(L\). With \(dx\) giving the special compact at \(v_0\) mass one,
let \(V_v=\int_{K_v}dx\), where \(K_v\) is the full fixer at \(v\).
`At.volume` is \(V_v\). `Parabolic.mass` at \(n,H\) is

\[
 p_n(H)=\frac{1}{V_v}
 \int_{K_v} {\bf1}_{H_Q(nx)=\mathrm{ev}_L(H)}\,dx,
 \qquad H\in\mathfrak a_L.
\]

Here \(\mathrm{ev}_L\) evaluates a vector of the common flat on rational
characters. Multiplying by \(V_v\) gives the analogue of
\(\bar\mu_{Q,n,v}\) of §4.6 with the indicated Haar normalization.
Local constancy of the height and compactness give finite support.

Let \(\rho_d(x)\) be the permutation induced by reduction of \(x\) on
the grade at \((v,d)\). `Parabolic.actionMass` is the joint probability

\[
 p(H,\sigma)=\frac{1}{V_v}
 \int_{K_v}{\bf1}_{H_Q(x)=\mathrm{ev}_L(H)}
              {\bf1}_{\rho_d(x)=\sigma}\,dx .
\]

Thus all residual elements inducing the same permutation contribute
together. The kernel of reduction is open, so on the open neighborhood
of \(g\) given by \(g^{-1}x\) in that kernel, the reduction is constant.
This proves `locallyConstant_red`, hence local constancy of the action.
`sum_actionMass` applies `heightMass_marginal` to recover \(p_1(H)\).

In §5.3, formula (6), a compact in a smaller group acts through the
residual group in a larger one. `At.Inclusion` gives a chart inclusion
with compatible transport taking the compact into the enclosing compact.
`outerMass` uses its action on the enclosing grade in place of \(\rho_d\)
above, still taking the height and the probability in the smaller group.
Inclusions compose by restriction of charts and transports. The map
of compacts is continuous by continuity on rational points. Hence the
action is locally constant and `sum_outerMass` gives the same marginal.
The identity inclusion recovers `actionMass` by `outerMass_refl`.

## Comparison and translation

In the good characteristic and rank range of `FacetInherited`, the two
realizations share the Euclidean frame, descent data, normalizing words,
positions, finite grade and residual action. The statement asserts equality
of \(V_v\), of the joint probabilities for common parabolic and Levi roots,
and of their versions for inclusions into corresponding larger groups
with common finite grade at the same depth.

For translated distributions it asserts equality of \(p_n(H)\) and
\(p_{n'}(H)\) at every common \(H\) under the following conditions.
The representatives carry the geometric Lie lattices at \(v\) to those
at a common position \(v'\) in every rational depth (`Chart.CarriesBounds`).
Their valuation heights on characters of the whole group are evaluations
of a common vector in \(\mathfrak a_G\). These hypotheses encode the
motion relevant to the translated integral of §6.9. The formulation
allows rational positions and uses the actual lattice transport in place
of a chosen lift of a reduced normalizer element.

Indeed, in one field `At.coset_iff` proves that for such \(n\) the
elements \(a\) carrying the same lattices with the same central height
form exactly \(nK_v\). Write \(a=ng\). The lattice conditions reduce to
preservation at \(v\) by \(g\), and additivity of the valuation height
reduces the second condition to zero height for \(g\). Together these
are the defining conditions for membership in the full fixer.
For `Chart.Carries` in `FacetMotion`, the central height is prescribed
by the displacement. `motion_coset_iff` therefore recovers the same
coset from the full motion alone.
