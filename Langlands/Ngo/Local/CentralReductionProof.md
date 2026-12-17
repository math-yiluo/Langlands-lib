# Lifting components by constant sections

`Langlands.Ngo.Local.centralReduction` proves
[`CentralReductionStatement`](CentralReduction.md). If \(b^*z\) is
surjective on connected components, the constant sections from \(Z(K)\)
meet every reduction component of \(a^*J\). The argument allows any
commutative ring \(R\) with a map to \(K\).

In Ngô, *Le lemme fondamental pour les algèbres de Lie*, Corollary 2.3.2
(p. 32) supplies the component surjectivity for the centre of the group
mapping to a regular centralizer. The proof of Proposition 3.9.7 (p. 53)
uses it to compare images. Here this surjectivity is a hypothesis, and
the lemma explains how to obtain representatives on the arc.
The source is `ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.

Write \(s:\operatorname{Spec} K\to\operatorname{Spec} R\) for the
chosen specialization. The composite \(as\) equals \(b\). Embed the
rational component quotient of \(s^*a^*J\) into the connected components
of its underlying scheme by `rationalComponentEmbedding`. Compare
these components with those of \(b^*J\) using `pullbackComparison`.
The inverse isomorphism gives a left inverse on components.

For a given component class, take a preimage under the assumed
surjection on components of \(b^*z\). The source \(b^*p^*Z\) is locally
of finite type over the algebraically closed field \(K\).
`pointComponent_surjective_of_isAlgClosed` supplies a rational point
in the preimage component. Since \(pb\) is the identity, `extend_section`
shows that this point is obtained by pulling a \(K\)-point of \(Z\)
first to \(C\) and then back along \(b\). It constructs that point by
projection and checks the two projections of the pullback.

Finally `compare_section` checks the same projections for the comparison
between successive and direct pullback of a section of \(J\).
Naturality of `baseChangeSectionHom` with respect to \(z\) now
identifies the reduction of the constant section with the chosen image
point under this comparison. Apply `injective_components` to the
comparison isomorphism and then use injectivity of the rational
component embedding to recover the required class.
