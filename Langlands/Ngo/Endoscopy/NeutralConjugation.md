# Conjugation preserves the neutral centralizer

These lemmas derive the normality needed for the component quotient in
[`Components`](Components.md) from representability and functoriality of identity
components. Write $Z$ for the centralizer of $\kappa$ in the extended dual group.
The map $i$ identifies the dual endoscopic group $\widehat H$ with the neutral
component of the ordinary centralizer in $\widehat G$.

`dualConjugation_inl` evaluates the group scheme automorphism from
[`Conjugation`](Conjugation.md) on a complex point $x$ of $\widehat G$.
For $z=(g,a)$ the result is $g\,a(x)g^{-1}$. Its image in the first factor of
the extension is therefore $z(x,1)z^{-1}$. In particular, for $z\in Z$ the
automorphism fixes the section corresponding to $\kappa$.

`IsDualNeutralEmbedding.exists_restriction` takes a representing map
$j:C\to\widehat G$ from the hypothesis on $i$. By
`isRepresentedBy_pointCentralizer_comp_iso`, postcomposing $j$ with the
automorphism for $z$ gives a second representation of the same subgroup functor.
`SubgroupFunctor.IsRepresentedBy.identityComponentIso` compares the two identity
components. Conjugating this isomorphism by the supplied identification of
$\widehat H$ with $C^\circ$ gives an automorphism $E$ of $\widehat H$ satisfying
$i\circ E=\operatorname{Ad}(z)\circ i$. Evaluating on sections proves
`IsDualNeutralEmbedding.normal` for the image inside $Z$.

`mono_hom` follows from the factorization through two closed immersions and an
isomorphism. `on_torus` evaluates the prescribed torus square on complex points.
