# How the support of a constant term meets the inducing orbits

`LeviConstantIncidenceStatement` is a support consequence of the
normalized parabolic integral in the induction pairing of Arthur,
*A stable trace formula I. General expansions*, §1 (1.7). It applies to
arbitrary invariant basis indices, including those allowing transverse
derivatives. All supports below are topological supports in the height
domain viewed in the disjoint union of ambient components.

Assume `LeviConstantSupportStatement`. Fix a Levi induction $I$,
integration data $D$, the radical cells statement and a set $s$ of Levi
components. Let $C$ be a linear map of tests representing the normalized
integrals on $s$ and vanishing on the components with no lift in $s$.
On a component $i$ the point `D.kernelPoint` in the integral is
$$
 t_i(a,u,k)=k^{-1}(\iota_i(a) u)k,
$$
where $a$ is a Levi point in the height domain, $u$ belongs to the
radical and $k$ belongs to the compact factor.

For every smooth ambient test $f$ of compact support modulo the centre,
every point of the support of $C f$ lies on a component with a lift in
$s$. For each $i\in s$ there exists a compact subset $B$ of its radical
such that every $a$ in the support of $C f$ on this component
admits $u\in B$ and $k$ with $t_i(a,u,k)$ in the support of $f$.
The compact bound may depend on $i$ and $f$.

For every source basis index $e$ one can fix a finite collection of
source orbits with the specified semisimple class of $e$. For an orbital
index the collection is the singleton consisting of that orbit. Whenever
the invariant distribution at $e$ is nonzero on $C f$ for a test as above,
there exist $i\in s$ and a point $a$ of one of these orbits on the
component of $i$ with $t_i(a,u,k)$ in the support of $f$ for some $u,k$.
This conclusion concerns intersection of supports. It leaves the
classification of the ambient orbits meeting the radical translates open.
