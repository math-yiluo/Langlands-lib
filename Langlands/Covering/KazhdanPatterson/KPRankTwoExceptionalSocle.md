# The exceptional representation in the two genuine inductions

`IsRankTwoExceptionalSocle hn P Q L` records that $L$ is the irreducible head
of the genuine induction for $P$ and the irreducible socle of that for $Q$,
with normalized Borel Jacquet module isomorphic to the torus representation
for $Q$. The head and socle include uniqueness of the kernel and image,
respectively. The predicate itself places no condition on the parameters.

The existence results specialize `kpExceptionalImage` to the untwisted
rank-two cover. They use the ordered character pair `rankTwoParameter`.
Write $\nu$ for the residue-normalized absolute value of the field.

* For $(\eta\nu^{1/2},\eta\nu^{-1/2})$, the only simple root power
  character is the quotient of the two characters, hence $\nu$.
  `rankTwo_exceptional_head` takes any lift of the reversing permutation,
  chooses an intertwining Haar measure from an additive Haar measure on the
  field, and applies the exceptional image theorem. The second torus datum
  is the Weyl twist of the first by the chosen lift.
* Given instead $(\eta\nu^{-1/2},\eta\nu^{1/2})$,
  `rankTwo_exceptional_socle` first reverses the order. The formula for
  coordinate power characters under Weyl twist shows that this exchanges
  the two characters. Applying the first result with the inverse lift
  gives the required socle. The composition law for Weyl twists and the
  identity twist recover the original datum exactly.

These results identify a genuine constituent and its Jacquet module. They
do not assert a character identity with an ordinary representation.
