# Hecke operators at a common refinement of small CM levels

Let \(F\) be a level-trivial presheaf of coefficient modules with a
commuting action on the small CM levels. Under `TowerFixedVectorComparison`,
the existing `towerFixedLegEquiv` is the underlying linear equivalence of
`towerFixedLegIso`. Using this equivalence at the source and output levels,
`levelHeckeOperator` transports the tower operator \([K g L]\) to the level
modules, where \(K,L\) are the ordinary compact open levels of \(U,V\).

For \(q\) in \(K/(K\cap g L g^{-1})\), the tower acts by \(q_{\rm out} g\)
through the opposite transporter \(\operatorname{op}((q_{\rm out}g)^{-1})\).
`doubleCosetTranslateLevel` is its conjugate of \(V\), and
`doubleCosetTransporter` is the arrow to \(V\) from a refinement of that
conjugate. The coset type is finite by compact openness, so
`exists_doubleCosetRefinement` takes a common bound for these conjugates
in the ordered small levels and intersects it with \(U\).

`levelHeckeOperator_pullback` gives the operator after pullback to any
such common refinement \(W\). Applying the injective colimit leg at \(W\),
each transporter pullback becomes the action of its corresponding
ordinary element by `towerAction_representation_ι_apply` and
`map_restrictedHom_ι`. The sum is the image of the level Hecke operator
by `heckeOperator_apply_out`. Conversely,
`eq_levelHeckeOperator_of_pullback` characterizes the transported
operator by this equality. The pullback \(F(U)\to F(W)\) is injective
because it composes with the leg at \(W\) to give the injective leg at \(U\).

`levelHeckeOperator_natural` applies the common-refinement identity
on each side of a natural transformation of the underlying presheaves.
Naturality commutes with the inclusion pullback and each term of the
transporter sum, and injectivity at the output gives the result.
`towerFixedVectorComparison_of_iso` transports the fixed-vector
comparison itself along a natural isomorphism by the induced colimit
isomorphism, which preserves the level legs and the translation action.
