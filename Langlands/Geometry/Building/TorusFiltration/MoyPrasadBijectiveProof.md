# Bijectivity of the integer-shift torus Moy–Prasad homomorphism

`minimalCongruentMoyPrasadBijective` proves
`MinimalCongruentMoyPrasadBijectiveStatement` in every universe `u`. For the
constructed smooth models of a torus over the maximal unramified extension
of a nonarchimedean local field, it proves that `minimalCongruentMoyPrasad`
is bijective for \(1\le r\le s\le r+\lfloor r\rfloor\). The proposition
quantifies over the Lie-lattice formula `h𝔩` and the congruence–Lie
functoriality `hF` used in the construction of the map.

## Proof

Put \(n=\lfloor r\rfloor\), \(r_0=r-n\), and \(s_0=s-n\). Since
\(r_0\le s_0\), the inclusion of integral points extends the generic
identity to a morphism from the model at \(s_0\) to the model at \(r_0\)
by Corollary 2.10.10. The integers of the maximal unramified extension
are Henselian. The congruence identities of the torus filtration identify
the level-\(n\) point groups of these models with \(T(K)_s\) and
\(T(K)_r\), respectively. At level \(2n\) the model at \(r_0\) has
point group \(T(K)_{r+n}\), contained in \(T(K)_s\).

Using `h𝔩`, the proof identifies the two level-\(n\) Lie lattices
with the depth-\(s\) and depth-\(r\) lattices. The level-\(2n\) lattice
of the model at \(r_0\) lies in the depth-\(s\) lattice. The two
level-\(n\) identities induce a linear equivalence from the Lie quotient
of the two-model comparison to the torus Lie quotient. Evaluating on
Lie representatives shows that the two-model projection followed by this
equivalence agrees with `minimalCongruentMoyPrasadLieMap`. On point
representatives the induced map is therefore `minimalCongruentMoyPrasad`.

The surjectivity and kernel clauses of `truncatedCongruenceLieProperties`
now apply with numerator levels \(n,2n\) and denominator level \(n\).
Surjectivity passes through the point identification and the Lie quotient
equivalence. The kernel on the numerator point group is \(T(K)_s\), so a
point class mapping to the identity already represents the identity class.
The argument uses the weak inequality \(r\le s\), including \(r=s\).

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), registered as
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
The bijectivity argument is in Proposition B.10.16 (printed p. 694,
PDF p. 725). It uses Corollary 2.10.10 (printed p. 124), the congruence
property of Proposition B.10.10 (printed p. 690), Lemma A.5.13(4)
(printed pp. 636–637), and Proposition A.5.19(3) (printed pp. 642–643).
