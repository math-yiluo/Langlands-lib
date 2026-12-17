# Matching points on the overlap

For a patch $B=(P,Q,e)$ on a square $K=U\times_S D$, `Rel B p q` says that the
two points lift to one point on the restriction of $P$ to $K$, projecting to
$p$ and, after $e$, to $q$. Precomposition and simultaneous translation by $G$
preserve this relation by the point calculations in `TorsorExcisionPoints`.

A pair of base maps to $U$ and $D$ determines a map to $K$. Its projection to
$D$ alone determines it whenever it exists, since $U\to S$ is monic. Lifting to
the two pullbacks and using $e$ or its inverse gives the following operations.

- `rightPt` assigns to $p$ and a lift $b$ to $D$ the unique related $q$ over $b$.
- `leftPt` assigns to $q$ and a lift $a$ to $U$ the related $p$. For a given $q$
  any two related points of $P$ agree.

The uniqueness statements also imply naturality. A further operation `extendPt`
carries a point $q$ over one lift to $D$ to a point over another lift $c$.
`Matches` requires the new point to lie over $c$, to equal $q$ when the two
lifts agree, and to be related to `leftPt` for every lift to $U$.
On the covering sieve of `split_mem` at least one of the latter two conditions
determines the point. They agree when both apply, by uniqueness of `rightPt`.
The conditions persist on refinements of each such test (`matches_comp`),
so `extend_exists` glues the unique local values in the represented sheaf of
the total space of $Q$. The resulting point commutes with pullback by uniqueness,
recovers $q$ at its original lift, and matches the prescribed point over $U$.
