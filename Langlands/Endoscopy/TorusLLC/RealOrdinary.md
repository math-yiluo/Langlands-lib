# Recovering a parameter from a character of a real torus

Let \(T\) be a real torus with geometric cocharacter lattice \(Y\), and let
\(\sigma\) act by complex conjugation. The aim is to lift a continuous
character \(\chi\) of \(T(\mathbb R)\) to a cocycle on the real Weil group.
The two identities `realCorrespondence_norm` and `realCorrespondence_sign`
determine which values of a lift are needed.

`realNormPullback` pulls \(\chi\) back along the norm. Transposing its
cocharacter evaluations gives `realNormParameter`, the continuous
homomorphism \(b:\mathbb C^\times\to\widehat T\) given by

\[
  b(u)(\nu)=\chi\bigl(N(\nu(u))\bigr).
\]

Here `realComplexUnits` identifies units of the chosen algebraic closure
with complex units. Continuity follows coordinate by coordinate from
`cocycleOfFamily`. The norm is unchanged under conjugation, so evaluation
on \(\sigma\nu\) gives \(b(\bar u)(\sigma\nu)=b(u)(\nu)\).
Involutivity gives `realNormParameter_star`.

On the fixed lattice the character \(\nu\mapsto\chi(\nu(-1))\) extends to
a character \(d\) of \(Y\) by `exists_complex_character_extension`.
Evaluating the norm of \(\nu(-1)\) amounts to evaluating the fixed
cocharacter \(\nu+\sigma\nu\) at \(-1\). Thus
\(b(-1)=d\,\sigma(d)\) by `realNormParameter_neg_one`. This is exactly the
relation at \(j^2\) needed for `realCocycle` to extend \(b\) with value
\(d\) at \(j\).

The resulting cocycle recovers \(\chi\) on norms by `split_character_ext`
over the algebraic closure and on signs by the choice of \(d\).
`real_character_ext` gives equality on all real points, proving
`realCorrespondence_surjective`. The construction only needs existence of
the extension \(d\). Combining surjectivity with `realCorrespondence_eq_iff`
and `realCorrespondence_unitary_iff` from `RealDescent` gives
`realCorrespondence_ordinary`, the `Cover.IsOrdinaryTorusLLC` property.
