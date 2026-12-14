# Prime-local action on the dual Frobenius quotient

Let $B$ be an abelian scheme over a field $k$ of prime characteristic $p$.
`towerLie_primeLocal` extends the compatibility of `towerLie` with integral
endomorphisms to endomorphisms localized away from $p$. It uses any scalar
map from the prime-local integers to global functions on the spectrum.

By `AbelianScheme.Tate.exists_coprime_nsmul_eq`, a multiple by some $n$
coprime to $p$ is integral. Both differentials are additive, including the
one formed by evaluating the localized tower morphism at its first positive
level. Multiplying the desired Lie sheaf square by $n$ therefore reduces it
to the square for an integral endomorphism, which follows from
`torsionMap_ι`. The image of $n$ in global functions is a unit, so the
square holds before multiplication. The result follows from `towerLie_map`.

Now suppose $k$ is perfect and the contravariant Dieudonné realization has
`CompatibleWithCotangent`. For the module $M$ of the kernel tower,
`tangentLie` composes `towerLie` with the dual of the given natural
isomorphism from $M/FM$ to the tower cotangent space.
`tangentLieAction` transports an order action by this equivalence.
`tangentLieAction_apply` uses naturality to show that evaluating the action
on the class of $v$ gives evaluation of the original functional on the class
of the Dieudonné pullback of $v$. Finally `tangentLieAction_det` identifies
determinants of all finite weighted sums with those on the Lie space by
linearity of conjugation and `LinearMap.det_conj`.
