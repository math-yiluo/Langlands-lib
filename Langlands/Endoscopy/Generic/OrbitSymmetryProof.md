# Proof of the regular orbit symmetry criterion

The module proves `Langlands.Endoscopy.Generic.OrbitSymmetryStatement` as
`Langlands.Endoscopy.Generic.orbitSymmetry`. The statement, the predicate
`InvariantOrbital` and their place in AGIKMS (arXiv:2410.13504v3) are
described in `Langlands.Endoscopy.Generic.OrbitSymmetry`.

The symmetry `A.Symmetry c` is witnessed by the given involution $E$. Its
chart and pairing conditions are hypotheses of the statement, so only the
invariance of each regular distribution under pullback by $E^{-1}$ needs
proof. Since $E$ is an involution, $E^{-1}=E$.

## The orbit and the involution on it

Fix a regular index $r$ and let $W$ be the orbit of $x_r$, with the subspace
topology. Choosing a basis identifies the representation space homeomorphically
with a finite power of the local field, so the space is totally
disconnected; it is Hausdorff by finite dimensionality. Hence $W$ is
Hausdorff and totally disconnected, and `InvariantOrbital` supplies local
compactness and second countability of $W$, together with a measure $\nu$
on $W$, finite on compact sets and invariant under $G$, that integrates the
restrictions of ambient tests to the regular distribution.

If $x=g x_r$ then $E x=c(g)\,E x_r$ by intertwining, and $E x_r=a x_r$ for
some $a$ by hypothesis, so $E x=(c(g)a)x_r\in W$. Thus $E$ restricts to a
continuous involution of $W$, that is an involutive homeomorphism $\sigma$,
which intertwines the action on $W$ with its twist by $c$. The action of $G$
on $W$ is continuous because the ambient action is.

## Invariance of the orbital measure: `measure_involution`

Let $D$ be the distribution on $W$ given by integration against $\nu$
(`ofMeasure`). Invariance of $\nu$ makes $D$ invariant under the action.
Intertwining makes $\sigma_*D$ invariant as well: testing against $f$ and
translating by $g$ reduces to the invariance of $D$ under $c^{-1}(g)$. Since
$\sigma$ is an involution, $\sigma_*\sigma_*D=D$, so the difference
$\sigma_*D-D$ is $G$-invariant and satisfies
$\sigma_*(\sigma_*D-D)=-(\sigma_*D-D)$. The action on $W$ is transitive, and
the vanishing theorem `homogeneousAntiInvariantVanishing` on homogeneous
spaces of $\sigma$-compact, locally compact nonarchimedean groups gives
$\sigma_*D=D$.

## From distributions to measures: `measure_eq_from_tests`

Compact clopen subsets of $W$ form a basis of its topology, closed under
intersection, so they form a $\pi$-system generating the Borel
$\sigma$-algebra. For such a set $C$ its characteristic function is a test,
and $\sigma_*D=D$ evaluated on it gives
$\nu(\sigma^{-1}C)=\nu(C)$; both values are finite since $\nu$ is finite on
compact sets and $\sigma^{-1}C$ is compact. Second countability gives a
countable cover of $W$ by such sets, so uniqueness of measures agreeing on a
generating $\pi$-system with a countable cover of finite measure gives
$\sigma_*\nu=\nu$. Thus $\sigma$ preserves $\nu$.

## Conclusion

For an ambient test $f$, the regular distribution of $f\circ E^{-1}=f\circ E$
is $\int_W f(E u)\,d\nu(u)=\int_W f(\sigma u)\,d\nu(u)$, and the change of
variables along the measure preserving homeomorphism $\sigma$ turns this into
$\int_W f(u)\,d\nu(u)$, the regular distribution of $f$. The change of
variables applies to every integrand, so no compact support of the
restriction of $f$ to the orbit is needed.
