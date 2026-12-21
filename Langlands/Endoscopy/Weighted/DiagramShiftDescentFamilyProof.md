# Descent along a moved shift datum

`Langlands.Endoscopy.Weighted.diagramShiftDescentFamily` proves
[`DiagramShiftDescentFamilyStatement`](DiagramShiftDescentFamily.md).
The key is to use the **same** cocharacter identification `R.inner` at every
representative $t(y)$. The lemma `diagramShiftDescentFamily_of` derives the
result from two statements. The final theorem supplies their proofs
[`diagramShiftTransport`](DiagramShiftTransportProof.md) and
[`diagramDescentFamily`](DiagramDescentFamilyProof.md).

## Transport at the original representative

Fix $y$ and write $N=h(D(K))$. Moving the shift datum `R` along $q_y$ gives
a shift datum `R'` on `n.moved (q y)`. The moved pinning keeps the torus and
its cocharacter lattice. The shift transport theorem gives pointwise equality
of the two cocharacter maps, so `LinearEquiv.ext` gives `R'.inner = R.inner`.

In the last clause of shift transport the subgroup is the image of $u$ on
$K$-points. Rewrite the base transport and $d_y\in N$ using the given equality
of this image with $N$. Now apply that clause with $w_y\circ q_y=c_y\circ u$
and the action of $c_y$ by conjugation by $t(y)d_y$. The correction $d_y$
belongs to $N$, so the resulting transport is at $t(y)$ and the image is
$$
 w_y(H_y(K)) = t(y)N t(y)^{-1}.
$$
Rewriting the cocharacter map and subgroup back gives `htransport`, whose
two projections prove the first two assertions.

## Descent with the prescribed coordinates

`Iso.eq_inv_comp` gives $w_y=c_y\circ u\circ q_y^{-1}$. As $u$ is a closed
subgroup, `IsClosedSubgroup.comp_iso` and `IsClosedSubgroup.iso_comp` show
that $w_y$ is one too. This and the image equality let us apply the general
descent theorem to the moved diagrams with inclusions $w_y$.

Its second conjunct accepts **every** family of identifications realizing
the torus transports. Apply it to `fun _ => R.inner`, the transport proofs
from `htransport` and the given representative sets $S_y$. The stable toral
classes $W_y$ then have exactly the requested coordinates. Writing
$\Phi_y=$ `leviLieTransport K (w y)` and $j=$ `GaloisPoint.extend F K M`,
we obtain the bijection and rational image equality
$$
 \Phi_y : W_y \xrightarrow{\sim} (t(y)\cdot (N\cdot Z_0))^\Gamma,
 \qquad N_y := \texttt{rationalConjugate}\ j\ N\ (t(y)) = j(w_y(H_y(F))).
$$
The same application characterizes the locus using all twists in $Y_\eta$.
For the chosen representatives it gives a `DescentFamily` with members
$$
 \phi(y,Z)=\exp(Z)\,t(y)\eta_0 t(y)^{-1},\qquad Z\in\Phi_y(S_y).
$$
Inside $N_y$ the centralizer of $\phi(y,Z)$ equals the stabilizer of $Z$.
Every member lies in the locus and every point there is $M(F)$-conjugate
to a member. At fixed $y$, separation holds under $N_y$. Distinct members
may still be $M(F)$-conjugate.

## Relation to Waldspurger

J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4,
pp. 152–153 (`waldspurger-2009-twisted-weighted-fl`, SHA-256
`dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`),
uses representatives $X\in\Xi[y]$ in the $\mathrm{sc}$ Lie algebra. Here
$Z$ denotes the full vector in the exponential, corresponding to
$\bar\psi[y]^{-1}(X_Z^*+X)$ on p. 152. On p. 153 the representative for
an integral twist is corrected on the right by an element of $M_\eta$ to
make $\bar\psi[y]$ rational. The theorem assumes the correction, rational
isomorphism and compatible ambient automorphism for each index. It leaves
their construction and the choice of the representative sets to the application.
