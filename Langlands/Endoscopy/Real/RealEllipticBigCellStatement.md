# Bruhat position of a diagonalizer of the negative Kostant section

## From a Borel pair to an opposite Bruhat cover

Let $G$ be connected reductive over an algebraically closed field, with Borel pair
$(B,T)$. Write $D$ for `normalizerPoints` of the torus. In the intended application
$U,V$ are the positive and negative unipotent radicals. `Radicals` records precisely
two properties used here. Every image of a Borel point factors as $u d$ with
$u\in U$, $d\in D$, and there is a $w\in D$ with $w^{-1}Uw\subseteq V$.

`RealEllipticBigCellStatement` states that every point of $G$ then factors as $u d v$
with $v\in V$. This is the opposite version of the absolute Bruhat covering in
`Langlands.GroupScheme.Absolute.BruhatCoveringStatement`. To see the relation,
apply the usual covering to $g w^{-1}$. Factor its first Borel term and the inverse
of its second Borel term using `Radicals.factor`. The intervening normalizer factors
multiply, and the rightmost unipotent term passes through $w$ into $V$.

## Why a diagonalizer is in the big cell

This is a derived route to the normalization used in Kottwitz, *Transfer factors
for Lie algebras* (1999), §§4.2–4.3, especially Lemma 4.3. It uses the coefficients
in the affine space $\mathfrak b_0+X_-$ that occurs in Theorem 5.1.

`RootSupport` uses a finite crystallographic root pairing, a regular chamber
functional $f$, a Weyl map on $D$ and a support function on a group action.
In the intended adjoint action, $i$ belongs to the support of $Y$ if the component
of $Y$ at **minus** the root indexed by $i$ is nonzero. The assumptions are that
all $U$-translates of $Z$ have the simple indices in their support, the support of
every $V$-translate of $H$ is positive, and support pulls back by the inverse Weyl
action. Elements in the kernel of the Weyl map must fix $H$ and normalize $V$.

Suppose $g=u d v$ takes $H$ to $Z$, and let $w$ be the Weyl image of $d$.
Then $d\cdot(v\cdot H)=u^{-1}\cdot Z$. If $w^{-1}$ is nonidentity, it has a
right descent at some simple index $i$. By the root-sign length law in
`Langlands.Group.rootPairingWeylCoxeterStatement_proof`, $w^{-1}$ cannot take this
root to a positive root. The support hypotheses force precisely that positivity.
This proves `RootSupport.position`. Now $d$ fixes $H$, so $u(d v d^{-1})$ is a
normalized diagonalizer. `RootSupport.normalize` also retains the removed factor $d$.

`RootSupport.of_conjugate` first removes a conjugating element from the target.
`RootSupport.fixed` uses uniqueness in the big cell to prove that the normalized
diagonalizer is fixed by any compatible symmetry preserving the two radicals and
both Lie elements, assuming the regular stabilizer bound and the two opposite
subgroup intersections. `normalized_cocycle` combines the opposite cover statement
with the verified product calculation in `EllipticKostant.cocycle`.

The file does not construct the radicals or verify the support and rank one
coordinate hypotheses on the simply connected cover of a particular orthogonal
group. These are inputs to the application to real twisted splitting invariants.
