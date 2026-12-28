# Principal Hecke transfer

For the discrete comparisons in Arthur, *The Endoscopic Classification of
Representations*, §1.5, pp. 45–46, Theorem 1.5.2 and (1.5.3)–(1.5.5), and
Mok, arXiv:1206.0882v5, pp. 34–35, Theorem 2.5.2 and (2.5.1)–(2.5.8),
one needs a comparison on the prescribed Hecke algebra. This derived
statement concerns its ordinary principal summand. It gives the self
matching used in `HeckeDiagram.Principal` and also specifies what it does
to unramified classes. The self matching here concerns the group on which
one computes the spectrum. It imposes no trivialization on the embedding
character in a transfer to a general linear group.

Fix a Hecke stage over a number field. Assume that outside its initial set
the twist matrix and central character value in the unramified dual data
are both one, and that the L-group contains an element over Frobenius.
Assume `HeckeStage.Spherical` and an `ExpandsAt` decomposition for one
form at this stage. The decomposition supplies closure of each admissible
level under finite spherical multipliers.

`PrincipalMatchingStatement` asserts existence of a Hecke matching from
the stage to itself. Its orbital map is stable evaluation and its bad set
is the initial set. Pullback takes each double coset to that double coset
with coefficient one. The local relation is equality on Frobenius classes
and transfer is the identity on enlarged global classes. The matching
satisfies `Lifts` and `AtLevel` at every admissible level.

The underlying construction is the principal datum as in
`Endoscopy.Global.Principal`, applied here to the unramified Weil quotient.
Use the entire L-group, the identity element and trivial cocycle. The
chosen lift of Frobenius gives a section by integer powers. Equality of
stable orbital evaluations is preserved by spherical convolution, which
accounts for the level condition even if the matching tests are different.
This statement imposes no stability condition on the entire discrete trace.
