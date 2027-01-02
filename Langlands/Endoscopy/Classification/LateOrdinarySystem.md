# Ordinary determinants and generic constituents at the same places

Arthur, *The Endoscopic Classification of Representations*, proof of
Proposition 7.2.1, pp. 398–399, chooses the determinants together with the
localizations of the simple generic factors. `LateOrdinarySystemStatement`
combines the local real choice in `LateRealRowsStatement`, the finite choices
in `LateAuxiliaryStatement` and the degree-one construction in
`LateLineSystemStatement`. It assumes compactness of the additive adelic
quotient of the totally real field $K$ and uses an extension $E/K$ of degree
at most two for the choice of auxiliary primes.

Given the distinguished finite place $u$, the excluded set, positive ranks
and first parent, there is one schedule `P` of large primes. It retains the
`UnitaryAt` property of the auxiliary construction. For ordinary parents,
choose types, line signs, plane numberings and bounds at the real places,
and continuous characters of square one at $u$. Symplectic ranks must be
even with trivial character at $u$. The numberings are injective at each
real place. These choices may all be made after the schedule is fixed.

`Late.OrdinarySystem` supplies one Hecke character of square one per parent,
trivial for symplectic parents and nontrivial for orthogonal rank two.
It realizes the given character at $u$ and controls the determinants of the
auxiliary families in `OrdinaryAt`. Away from $u$ and the schedule it is
trivial above two and tame everywhere, with at most one ramified parent at
each such place. At every real place it agrees with the determinant of the
chosen `RealRows`, after composition with `realAbAt`. This map transports
$zj^b\mapsto (-1)^b|z|^2$ from the real Weil group to the completion via
`realChart`.

For the degree-one parents the characters are pairwise distinct and
`OrdinaryLines` realizes them by fixed cuspidal classes with the prescribed
central characters and finite local actions. At a real place their formal
sums are singletons with Arthur length one. The determinant condition on a
rank-one real label is equivalent to equality with the label of the
singleton. The construction makes no assertion of a higher-degree cuspidal
lift or packet comparison.
