# The coroot coefficient for split A₁ with torus Levi

`Langlands.Endoscopy.Nonstandard.AOne.coefficient` proves the three equalities in
[`CoefficientStatement`](LatticeCoefficientAOne.md). These are direct computations
with the [relative lattice index](LatticeCoefficient.md) of C. Halleck-Dubé,
*The weighted fundamental lemma for non-split groups*, §17.1, Notation 17.8 and
the coefficient in Theorem 17.9, pp. 173–174 (`halleck-dube-2611-26750-v1`,
SHA-256 `c02813f2fa918d3256c7032d4e903f56e5612eaf16266b742e95334bff4b4aed`).
The proof concerns only the lattice factor.

Write $u=1\otimes 1$ in $\mathbb Q\otimes_{\mathbb Z}\mathbb Z$.
The positive coroot is $1$, so its integral multiples already fill the
cocharacter lattice. The action fixes every integer. Thus `full_lattice`
identifies the image of the fixed coroot span with $\mathbb Zu$. For the torus
the empty set of coroots spans zero on both sides, so the Levi index is one.
Transport takes all multiples of $u$ to all multiples of $\psi_*u$. Hence
`value_eq` reduces the coefficient to $[\mathbb Zu:\mathbb Z\psi_*u]$.
For the identity the two subgroups coincide, giving **1**.

Suppose $\psi_*u=(a/b)u$ with $a,b$ coprime positive integers.
In `value_of_ratio` the additive map $f(n)=b^{-1}(1\otimes n)$ takes
$b\mathbb Z$ and $a\mathbb Z$ to these two lattices in that order.
The right unit equivalence for the tensor product sends $f(n)$ to $n/b$,
so $f$ is injective. By `AddSubgroup.relIndex_map_map_of_injective` we can
compute both indices in $\mathbb Z$. Mathlib's `Int.relIndex_zmultiples_mul`
gives

$$
[b\mathbb Z:b\mathbb Z\cap a\mathbb Z]\,\gcd(a,b)=a.
$$

`coprime_index` removes the gcd. Interchanging $a$ and $b$ gives the other
index $b$, so the ratio in the prescribed order is $a/b$. For $(a,b)=(2,1)$
this gives **2**. For $(2,3)$ the two lattices intersect in $2\mathbb Zu$,
which has index 2 in $\mathbb Zu$ and 3 in $(2/3)\mathbb Zu$. The coefficient
is therefore **2/3** even though neither lattice contains the other.
