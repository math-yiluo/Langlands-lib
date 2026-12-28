# Maximal torus dimensions in a reductive integral model

Let \(M\) be a reductive integral model over the valuation ring of a
nonarchimedean local field \(F\). Take any maximal torus \(T\) of the
generic group and any maximal torus \(U\) of the special fibre. Then
`IntegralModel.maximalTorus_lieDimension_eq` proves
\[
                 \dim_F\operatorname{Lie}(T)
              =  \dim_{k_F}\operatorname{Lie}(U).
\]
The theorem uses affine representatives of the two tori. The embeddings
can be chosen independently. In particular, it requires no integral
extension of the embedding of \(T\).

## Comparison over fields

`geometricSplitRank` is the split rank over an algebraic closure, with
values in the extended natural numbers. For a connected reductive group
over a field, `IsMaximalTorus.geometricSplitRank_eq` identifies it with
the Lie dimension of a maximal torus, viewed in the same codomain.
Indeed, `maximalTorusBaseChange` preserves maximality over the algebraic
closure and tori split there. Apply
`splitRank_eq_torusDimension_of_split_maximalTorus` and use
`SubgroupProductOrbit.lie_dimension_baseChange` to return to the ground
field. Thus two maximal tori of one connected reductive group have the
same Lie dimension by `IsMaximalTorus.lieDimension_eq`.

## Comparison across fibres

Suppose \(D\) is a split fibrewise maximal torus in a reductive group
scheme over \(S\), with a chosen isomorphism to the split torus indexed
by a finite type \(I\). Suppose also that a connected reductive group
over \(k\) becomes isomorphic over an extension \(K\) to the fibre at
a point \(\operatorname{Spec}K\to S\).
`IsFibrewiseMaximalTorus.lieDimension_eq_card` proves that a maximal torus
of the group over \(k\) has Lie dimension \(\# I\). After scalar extension
and transport along the isomorphism it is maximal in the same group as
the fibre of \(D\), by `IsFibrewiseMaximalTorus.fieldPoint` for the latter.
The field comparison and `splitTorus.finrank_lieKernel` give the formula.

Apply this argument over the integers \(A\) of the inertia fixed field.
They are Henselian with algebraically closed residue field, so
`strictHenselianSplitMaximalTorus` gives one such \(D\) for the reductive
base change of \(M\) to \(A\). On the generic fibre use the inverse of
the base-changed model's generic isomorphism. On the special fibre use
`IntegralModel.specialFibreBaseChangeIso`, which compares the two orders
of reduction and coefficient extension. Both dimensions are therefore
the cardinality of the same \(I\).
