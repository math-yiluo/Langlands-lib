# Ordinary induction in a common dual torus

Halleck-Dubé, *The weighted fundamental lemma for non-split groups*,
arXiv:2611.26750v1, pp. 127–128, Definition 14.18, and pp. 151–152,
Definition 16.5 and Theorem 16.6, uses a splitting quotient for the
original and endoscopic actions. In common torus coordinates let $M$ be
the roots of the ordinary Levi, $S$ the roots of the endoscopic Levi and
$\kappa$ the dual torus element specifying the latter. Write
$Z_\tau(R)$ for `CentralProjection.originalSystem D τ` applied to a
root subset $R$ by `CorootSystem.center`. It is the subgroup of the
complex dual torus fixed by $\tau$ and annihilating the coroots in $R$.

`RootInduction ρ σ S M` records the root and action conditions used in
the computation. The original action $\sigma$ preserves the Levi,
the endoscopic action $\rho$ differs from $\sigma$ by Levi Weyl elements,
and $\rho$ fixes $\kappa$. The roots in $S$ are precisely those in $M$
whose coroots evaluate to one at $\kappa$. The Levi index
$[Z_\rho(S):Z_\sigma(M)]$ is finite. `center_le` proves the inclusion
because each generating Levi reflection acts trivially on $Z_\sigma(M)$.
These data describe the computation once actions on a common torus have
been chosen. They do not construct pinned group schemes or classify the
endoscopic torsors.

`RootInduction.lifts` uses the full quotient
$$
  \kappa Z_\sigma(M)/Z_\sigma(\Phi)
$$
where $\Phi$ is the ambient root set. For a class $q$ the induced roots
$R(q)$ are those with coroot value one at a representative. The lemma
`node_of_mk` proves independence of the representative by evaluating its
ratio with the chosen one on each coroot. `node_inter` proves
$R(q)\cap M=S$. Ellipticity is finiteness of
$[Z_\rho(R(q)):Z_\sigma(\Phi)]$, with the inclusion given by
`ambient_le`. Different classes with the same root subset still count
separately.

The finiteness proof uses the image of each $Z_\rho(R)$ in the original
quotient torus modulo $Z_\sigma(\Phi)$. For elliptic $R$ its cardinality
is the nonzero relative index. The fixedness of the representative
places each elliptic class in one of these finite images and the number
of root subsets is finite.

`weight_twist` carries the twist to the character lattice.
`image` and `projects` use `RegularParameter.project` to pass from
the endoscopic to the ordinary Levi orbit of the same toral vector.
`trivial` specializes to the original action and parameter one.
