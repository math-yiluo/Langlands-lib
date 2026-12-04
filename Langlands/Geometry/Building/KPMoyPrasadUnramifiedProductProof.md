# The specified product comparison over the maximal unramified field

`Langlands.Geometry.Building.unramifiedMoyPrasadProductExistence_of` proves
`UnramifiedMoyPrasadProductExistenceStatement.{u}` from the ordered-factor,
restriction assembly, Lie grading and root comparison premises. The map
has domain the depth-\(r\) group and codomain the multiplicative form of
the additive Lie quotient at depths \(r,s\).

The weakly induced torus comparison is an equivalence on its depth
quotients. The proof composes it with the quotient projection at depth
\(r\), transports the domain to the torus image in the ambient group,
and maps the target to the quotient of the images of the torus
lattices. The last map is bijective by injectivity of the differential
of the centralizer inclusion. Thus the torus-image homomorphism
is surjective and its kernel is the depth-\(s\) torus image. Each
root-block comparison supplies the corresponding two properties and
is characterized by the root comparison predicate.

The Lie grading includes the Lie pieces into the ambient lattices
at both depths. After composing with the induced quotient maps, the
piece homomorphisms satisfy the restriction assembly premise. This
gives the ambient homomorphism and its representative squares with
the original torus and root-block comparisons.

A representative at depth \(r\) in the Lie quotient is a sum of
piece representatives. Choosing a preimage in each factor gives
an ordered product that maps to this sum. If an ordered product
maps to zero, its sum belongs to the depth-\(s\) lattice. Decomposing
the sum at depth \(s\) and using independence of the weight components
puts each piece representative in its depth-\(s\) lattice. The piece
kernels and the ordered-factor premise then put the product at depth
\(s\). The inclusion of the depth-\(s\) group in the kernel is part
of restriction assembly. Any two specified ambient homomorphisms
agree on the torus and root blocks, so ordered factorization makes
them equal.

This is the product argument under alternative (1) in Kaletha–Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), proof of Theorem 13.5.1,
printed p. 475, PDF p. 506. The factor and torus inputs correspond to
Propositions 7.3.12(5) and B.6.9. The root comparison is used through
`UnramifiedMoyPrasadRootComparisonStatement`. The registered book is
`kaletha-prasad-2023-bruhat-tits-new-approach` (SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`).
