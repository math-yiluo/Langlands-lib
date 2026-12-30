# Conjugating a chart torus by a tame point of the derived cover

`FacetTameConjugacyStatement` concerns one chart $C$ over a nonarchimedean local
field $F$ with finite framed residue field $k$. Write $K=F^{\mathrm{sep}}$ and
$F^t=B.\mathrm{tameField}\subseteq K$. Suppose $C$ realizes the transport $t$,
`WaldspurgerGood N (ringChar k)` holds and the character lattice of the based
datum has rank at most $N$.

Take a simply connected derived cover $J\xrightarrow{\pi}H\xrightarrow{d}C.G$
and a rational maximal torus $i:T\to C.G$. The structure maps of $J$ and $T$ are
assumed affine. There is a point $x\in J(K)$ fixed by every automorphism of $K/F$
fixing $F^t$ pointwise. For $g=d(\pi(x))$, the set of points of the recharted
torus is exactly $i(T(K))$. In particular the fixedness assertion concerns the
lift $x$ itself.

This is an internal ingredient for `FacetMaxTorusStatement`. It separates the
choice of a conjugator in one field from comparison of transports in two fields.
The rank bound makes the character actions of rational maximal tori have order
prime to the residue characteristic. The inertia orbit criterion in
`TameDescentStatement` then provides tame splitting fields. Over a common
splitting field, `exists_cover_conjugacy_of_maximal_split_centralizers` applies
because each of these maximal tori represents its own centralizer. The assertion
imposes no pairing condition on the conjugator.
