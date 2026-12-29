# Copying a class of a torus at full places

Arthur, *A stable trace formula III*, §7, p. 100, chooses a number of
places divisible by the order of a local invariant and uses the
vanishing of the resulting obstruction. `TorusTwistCopiesStatement`
gives the precise version for a torus, including the converse and
a bound independent of the local class.

Let $T$ be a torus over a number field $F$, split over a Galois
extension $E/F$. A finite place is full if it has a unique prolongation
to $E$. Let $u$ be full and $x\in H^1(F_u,T)$. Let $S$ be any finite
set of full places. These groups use locally constant cocycles.

For $v\in S$, `SameTorusValues` compares $x$ and a class $c_v$ using
the normalized local pairing `finiteTwistPairing` of `TorusTwistExact`.
For every globally fixed point $\kappa$ of the dual torus it requires
$$
\langle x,[\kappa]_u\rangle_u=\langle c_v,[\kappa]_v\rangle_v .
$$
The local components use the standard embeddings. Thus the comparison
makes sense without any choice of isomorphisms of the completions.

The order of $x$ divides $[E:F]$. There is a unique family of classes
$c_v$ at all finite places with the following properties.

* It satisfies the displayed comparison on $S$ and is trivial off $S$.
* If $u\in S$, then $c_u=x$.
* A single locally constant global torus cocycle realizes this family
  and the trivial classes at all real places if and only if the order
  of $x$ divides $|S|$.

In particular a multiple of the splitting degree works for every
$x$. At full places the comparison on components identifies the local
cohomology groups with the character group of the same global component
group. Hence the pairing obstruction to realization is a power of one
character. Uniqueness here concerns the family of local classes. There
is no claim of uniqueness of a global class or of transport under a
specified field isomorphism.
