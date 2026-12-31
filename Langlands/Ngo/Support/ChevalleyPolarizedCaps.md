# A polarized cap product model for a Chevalley quotient

`ChevalleyPolarizedCapsStatement` combines the cap construction and
quasi-lift argument of Ngô, *Le lemme fondamental pour les algèbres de
Lie*, §§7.4–7.5 (especially pp. 117–118 and 122–124), with the radical
condition of §7.1.4 and the use of lifts in §7.7 (pp. 129–130). It gives
a model at one point with the action map fixed on the base.

Work over an algebraically closed algebraic extension K of a finite field
and with prime ℓ distinct from the prime characteristic. Take S separated
of finite type over K. Let P be a smooth commutative group scheme of
relative dimension d over S, quasi-compact and separated over S, acting
on Y proper over S with affine geometric stabilizers. Take a product
W of P and Y over S with its two projections. The total space W over K
is assumed separated of finite type.

The projection and action squares are cartesian. There is a geometric
action automorphism b on the pullback to P of the compact image A of
the unit on Y. For this same b, consider any K-point of S with image x
where the group fibre is geometrically connected, and any geometric
Chevalley quotient π of that fibre onto an abelian variety B of dimension
e. Assume the following data and conditions.

* The fibre of Y has an ample line bundle. For every ample bundle on B
  some trivialization of the twist gives a nonzero e-th cup power of the
  first Chern class.
* The K-point factors through the spectrum of a strictly Henselian local
  ring with topologically Noetherian spectrum. Evaluation at x is identified
  with pullback followed by closed-point evaluation, compatibly with tensor
  products. Closed-point evaluation in turn is identified with pullback to
  K followed by field evaluation. An isomorphism comparing the degree −1
  stalk with degree −1 on the point is also supplied.
* Let H be the relative homology complex for P over S. A pairing ω on its
  ordinary degree −1 sheaf satisfies `HasTraceRadical` for π and these
  comparisons. This is equality of the radical at x with the kernel of the
  push to first homology of B.

Then first homology V of B is finite dimensional of rank 2e. Some
surjective map from the degree −1 stalk of H at x onto V with kernel the
radical of ω gives `HasCapProductModel` for `actionIntegral` of b. Thus
the total stalk of A is a retract of a tensor product with a free exterior
module. The idempotent commutes with the generators, and each v in V has
a lift whose cap operator acts after inclusion by the exterior generator
of v. The projection may involve a change of coordinates on V. This
statement concerns the connected parameter fibre used for the Tate
pairing and does not assert a specialization result.
