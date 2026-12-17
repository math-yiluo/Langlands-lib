# The classifying groupoid of a finite group or the multiplicative group

`Langlands.Ngo.Counting.ClassifyingStatement` formulates Examples 8.1.7
and 8.1.8 of Ngô, *Le lemme fondamental pour les algèbres de Lie*, p. 138,
in the geometric presentation of §§8.1.2–3, pp. 136–137. It uses the
singleton `PUnit` for the geometric point of the base. An object of
`Classifying σ` amounts to a group element $p$. An arrow labelled by $h$
has target $hp\sigma(h)^{-1}$. Both counts take values in an arbitrary
field of characteristic zero.

For a finite group $P$ and any automorphism $\sigma$, the weight from an
invariant character $\chi$ has mass one if $\chi$ is trivial and zero
otherwise. Indeed, the finite action formula gives the sum of $\chi$ over
$P$ divided by $|P|$. Translation by any $h$ with $\chi(h)\ne 1$
makes this sum vanish. This argument
also applies to noncommutative finite groups.

For a finite field $k$ of order $q$ take $P=\bar k^\times$ and let
$\sigma$ act by geometric Frobenius. All objects are isomorphic. To see
why, the change of twist by $h=u^q$ multiplies $p$ by $u^{q-1}$, and
every nonzero element has such a root in $\bar k$. The automorphisms of
each object have exactly the labels fixed by $\sigma$. The statement
specifies a group isomorphism from $k^\times$ to these automorphisms
whose labels are given by the field inclusion. The endomorphism set has
$q-1$ elements and the mass with trivial weight is $(q-1)^{-1}$.
