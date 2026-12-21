# Measured rational classes on one strict coset

`LocalGroup.OrderedStrictStatement` is a local input for comparing the
orbital rows at large central powers in the Jacquet identity. This is an
internal criterion motivated by Hiraga, *On functoriality of Zelevinski
involutions*, Theorem 5.6, pp. 1641–1642. It uses the strict coset
comparison of [LocalPrincipalStrict](LocalPrincipalStrict.md) for
ordinary conjugation in the selected open subgroup $H$ and its Levi $M$.

## The two sets of classes

Fix a cut $C$ of $H$ in the packet group $L$, a deep level $T$ for a test
on $M$ and a central element $b$, an exponent $n$ and $h\in M$. Write
$i:M\to H$ for the inclusion, $K=T.K$, $z=b^n$, $V=i^{-1}K$ and
$S=Vh$. Assume $V$ is compact. `Cut.StrictCoset` requires the Haar
measures on $H$ and $M$ to be right invariant and `StrictAt` to hold
at $zh$ for $K$. The latter includes a strict Iwahori filtration and
the separation of Levi conjugators.

`Cut.CosetLabels` imposes three linear conditions on complex values $v$
on measured ordinary orbits in $H$ and $w$ on those in $M$.

* $v(x)=0$ if the class of $x$ misses $i(zS)$.
* $w(y)=0$ if the class of $y$ misses $S$.
* $v(x)=w(y)$ if the class of $y$ meets $S$ and `Corresponds` holds.
  This requires conjugacy of $x$ to $i(zy)$ with the indicated transport
  of centralizer Haar measures and the relation $D_x r(zh)=D_y$ between
  discriminant multipliers, where $r$ is the positive half modulus.

## Evaluation of the rows

Assume `PrincipalCuts.Descent.StrictOrbitStatement`. There exist labels
as above which evaluate **all** the measured rows of the two groups
simultaneously. On $M$ the test is the mass-one coset of $V$ at $h$.
On $H$ it is the mass-one coset of $K$ at $i(zh)$ multiplied by
$r(zh)^{-1}$, using `Cut.weight`. The test on $L$ is its extension by
zero. For each row admitting the corresponding presentation in
[OrderedDescent](OrderedDescent.md), its packet orbital integral on
this test equals the sum of the labels against the coefficients
$a_j/D_j$ of `Measured.eval`. Here $a_j$ is the packet term's weight.

The strict orbit comparison identifies the classes meeting the tests
and gives `Transports` for each corresponding pair that contributes.
The volume normalization in [LocalPrincipalTransport](LocalPrincipalTransport.md)
is designed to compare the two discriminant-normalized orbital integrals.
The statement leaves the construction of the levels, the presentations of
the rows, and their transfer-factor coefficients to separate geometric
arguments.
