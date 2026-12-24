# Change of $a$-data for values of $\Delta_I$

`Langlands.Endoscopy.TransferFactor.Weil.deltaIValueADataChange` proves
`Weil.DeltaIValueADataChangeStatement` in `WeilRelativeSteps`. For two
admissible choices differing only in $a$-data, put $b_\alpha=a'_\alpha/a_\alpha$.
Every original value $v$ of $\Delta_I$ gives the new value
$$
  v\prod_{O\text{ symmetric in }R\setminus R_H}\chi_{\alpha_O}(b_{\alpha_O}),
$$
where $\alpha_O$ is the representative used by `aDataChangeFactor`. A
symmetric Galois orbit contains the negative of each of its roots.
The proof constructs a witness for this value, so it requires no uniqueness
of $\Delta_I$. Of the Weil transfer data it uses reductivity of $G$.

The source is Langlands and Shelstad, *On the definition of transfer factors*,
Math. Ann. **278** (1987), §§2.2–2.3 and Lemmas 3.2.C–D, especially PDF
pp. 10–12 and 23 (`langlands-shelstad-1987-definition-transfer-factors`,
SHA-256 `ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`).

## Which roots come from $H$?

The original admissible choice supplies a Galois root pairing and compatible
dual splittings through its $\Delta_{III_2}$ witness. `mem_endoscopic_roots_iff`
in `ADataChangeRoots` identifies the roots of $H$ by the condition
$s_T(\alpha^\vee)=1$. A dual root group of this weight commutes with $s$.
A commutator with a suitable torus element puts every element of that root
group in the connected centralizer. The root subpairing and the specified
range of the roots of $H$ then give the criterion on the finite root set.

## How the splitting class changes

Start from a cocycle $z$ witnessing the given value $v$. The second
admissible choice supplies a lift of the new $a$-data to $T_{\mathrm{sc}}$.
Keep the conjugator of $z$. Via `scRootPullback` and `conjugatingIsoRoots`,
`ADataChangeTransport` transports the pinned positive system to a gauge on
$R$ and attaches to each root its lifted coroot $y_\alpha$ on $T_{\mathrm{sc}}$.
It maps to $\alpha^\vee$ on $T$. With these signs, (2.3.2) becomes
$$
 z'(\sigma)=z(\sigma)z_b(\sigma),\qquad
 z_b(\sigma)=\prod_{\alpha>0,\ \sigma^{-1}\alpha<0} y_\alpha(b_\alpha).
$$
`ADataChangeSplitting` proves this by reindexing the two torus products.
The Tits representatives remain unchanged. The evenness and equivariance
of $b$ and the oddness and equivariance of $y$ give a cocycle by the sign
calculation in `ADataChangeCocycle`. Its local constancy follows from the
open kernel of the character action. The calculation works for the gauge
from the original witness, so a separate change of gauge is unnecessary.

As in Lemma 2.2.C, an equivariant factorization $b_x=d_xd_{-x}$ makes the
change cocycle a coboundary, with trivializing point $\prod_{x>0}y_x(d_x)$.
On asymmetric pairs of orbits choose $d=b$ on one orbit and $d=1$ on the
opposite orbit. Only symmetric orbits can contribute to the pairing.

## The pairing on a symmetric orbit

Write $\kappa$ for the fixed restriction of $s_T$ to the dual of
$T_{\mathrm{sc}}$. For a symmetric orbit $O$ and $\alpha\in O$, the
stabilizer of $\{\alpha,-\alpha\}$ fixes $b_\alpha$. If $b_\alpha$ is a
norm from $F_\alpha$ to $F_{\pm\alpha}$, translating a norm witness gives
the factorization above. The pairing is then $1$.

For the other case, `ADataChangeLattice` uses the signed lattice of odd
integer functions on $O$, with $e_x=\mathbf 1_x-\mathbf 1_{-x}$. Realize
this lattice as the cocharacters of a torus $S$ mapping to $T_{\mathrm{sc}}$
by $e_x\mapsto y_x$. Form the same cocycle first on $S$. The proof replaces
the Shapiro reduction of Lemma 3.2.D by two direct computations.

1. In `ADataChangeEvaluation`, the coordinate at a positive representative
   sends a coboundary $t/\sigma(t)$ to the equation for a norm. The root
   stabilizer fixes that coordinate $u$ of $t$, and any $\tau$ exchanging
   the two signs gives $b_\alpha=u\tau(u)$. Evenness covers a negative
   representative too. Thus a non-norm yields a nontrivial class on $S$.
2. All $e_x$ have the same image in the coinvariants. They generate and
   $e_{-x}=-e_x$, so there is at most one nonzero coinvariant. Tate–Nakayama
   duality must send the nontrivial class to the class of $e_\alpha$.
   `ADataChangePairing` uses functoriality along $S\to T_{\mathrm{sc}}$ to
   obtain $\kappa(y_\alpha)=s_T(\alpha^\vee)$.

This last value is $1$ inside $R_H$. Outside $R_H$ it is $-1$, since Galois
fixedness makes it equal to its inverse. The quadratic restriction of
$\chi_\alpha$ therefore gives exactly the required value outside $R_H$ in
both norm cases. `ADataChangeOrbits` multiplies the contributions and
identifies the surviving index set with the symmetric orbits of
$R\setminus R_H$. Multiplicativity in the splitting class multiplies the
original pairing $v$ by this product.
