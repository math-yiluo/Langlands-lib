# Uniqueness and group laws for the lift

`sectionScaling` proves `SectionScalingStatement`, the general lifting
result motivated by Ngô §2.2.3, p. 31. Write $J$ for the stabilizer of
$\epsilon$ and $f_x$ for evaluation of the comparison in the ambient
group. Given $j$ over $c$ and a point $h$ of the commuting group,
`SectionScalingEvaluation` constructs $hj$ over $hc$ with ambient group
element $f_{h^{-1}\epsilon(hc)}(j)$. The description of points in
`SectionScalingPoints` shows that these data suffice to specify $hj$.
The argument does not require the section to be equivariant.

For the identity element, evaluation at the section returns the original
group element. To compare two successive translations with their product,
first compare their parameters. For their images in the ambient group
use `eval_translate` to move the inner translation across evaluation.
The resulting argument of evaluation agrees with the argument for the
product by the inverse product formula. The pointwise action is natural
and these identities give a scheme action by `schemeActionOfPointLaws`.

On a single fibre the inclusion in the ambient group is an injective
homomorphism, since it is evaluation at the section and the parameter
is fixed. Composing the translation with this inclusion gives evaluation
at the inverse translate of the section. Thus translation preserves the
group law. Compatibility with the whole comparison follows from
`eval_translate` at \(y=hx\).

For any lift with these properties, evaluation at the section over \(hc\)
forces the image in the ambient group of the translate of \(j\) over \(c\)
to be \(f_{h^{-1}\epsilon(hc)}(j)\). Together with its parameter this
determines the translate. Taking the two universal projections proves
equality of actions.
