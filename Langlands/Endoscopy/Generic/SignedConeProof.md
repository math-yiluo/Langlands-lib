# Selecting the full nilpotent fiber through the signed shift

The theorem `signedCone` proves `SignedConeStatement` at every universe level
of the acting group $H$. Write $N = \{v \in T : i(v) \text{ nilpotent}\}$. Under
the hypotheses of the statement (the embeddings $\iota$ and $i$, the image of
$\iota$ equal to the twist-fixed group, the range of $i$ equal to the signed skew
space, equivariance, $i(z)$ the opposite unit shift, finitely many $H$-orbits in
$N$, and a quotient orbital integral at every point of $N$), it produces a
continuous invariant map $\chi : T \to F^b$ with $\chi^{-1}(\chi(0)) = N$, a
character germ $\Gamma$ with finite regular index set $O$ and a regular index
$r_0$, such that `SignedGermData ν i z Γ r₀` and `Γ.InvariantFiber χ` hold.

## The invariant map

The lemma `SignedCone.invariants` applies `nilpotentFiber` to the group of all
invertible matrices acting by conjugation on the whole matrix space. This gives
a continuous conjugation-invariant map $c$ whose fiber through $c(0)$ is the set
of nilpotent matrices. Put $\chi = c \circ i$. It is continuous because $i$ is,
it is $H$-invariant because $i(j \cdot v) = \iota(j)\,i(v)\,\iota(j)^{-1}$, and
since $i(0) = 0$ its fiber through $\chi(0)$ is $N$. In particular $N$ is
$H$-stable and closed.

## The regular orbits

The shift lies in $N$, because the opposite unit shift of size $n+1$ has
vanishing $(n+1)$-st power by `signedShift`. By `signedRank`, the commutator
rank `signedOrbitDimension i v` is at most its value at $z$ for every $v$.

The lemma `SignedCone.topOrbits` takes the orbits of the points of $N$ at which
the rank equals the rank at $z$. These form a subset of the finite set of
orbits in $N$, so they form a finite type $O$. It chooses a representative
$x_a$ in each, taking $x_{r_0} = z$ on the orbit $r_0$ of $z$. The
representatives lie in $N$, have the rank of $z$ and lie in distinct orbits,
and every point of $N$ outside their orbits has strictly smaller rank.

## The lower terms and the germ data

By `signedOrbitModulus`, every point $v$ of $N$ satisfies `OrbitModulus` with
exponent `signedOrbitDimension i v`. Together with the assumed quotient orbital
integrals, `germOrbits` (applied with the one-point index type `Unit`) produces
a character germ $\Gamma$ with regular dimension equal to the rank at $z$, the
given quotient orbital integral at $z$ as its regular term at $r_0$, and lower
representatives $y_j$ of dimension `signedOrbitDimension i (y j)`. It also
gives the orbit cover $N = \bigcup_a H x_a \cup \bigcup_j H y_j$ and quotient
orbital integrals for all regular and lower terms. The cover places every
$y_j$ in $N$. The representatives, their ranks and their quotient orbital
integrals now give `SignedGermData ν i z Γ r₀`, and `signedGermOrbits` turns this
into the square homogeneity of all regular and lower terms.

## The finite cone

It remains to verify `CharacterGerm.FiniteCone` for $N$. The set $N$ is closed
as the preimage of a point under the continuous map $\chi$. Since $T$ is finite
dimensional over $F$, it is locally compact, second countable and totally
disconnected. Take the finite set $s$ of all regular and lower representatives.
For each point of $s$ choose its term in $\Gamma$; `QuotientOrbital.descend`
shows that the support of that distribution is the closure of the orbit and
that it is invariant under $H$. So each chosen distribution is supported on
the orbit closure and its support contains the orbit, and the orbit cover gives
$N = \bigcup_{v \in s} H v$. With the continuity and invariance of $\chi$ and the
two homogeneity laws, this is `Γ.InvariantFiber χ`.
