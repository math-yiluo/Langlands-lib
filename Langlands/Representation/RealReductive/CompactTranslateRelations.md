# Compact translate relations and central equations

`compactRelationSpace` is the subspace of smooth functions annihilated by
an ideal of the enveloping centre and satisfying fixed relations expressing
every compact bitranslation in terms of a finite list of bitranslations.
For inner type and a cofinite ideal, `finiteDimensional_compactRelationSpace`
proves finite dimensionality given a minimal parabolic pair. Indeed,
`smoothCentralBitranslation` extends the equations to the whole compact
translate space. The relations then allow `chamberFunctionFiniteness` to
apply. This uses the finite-dimensionality argument of Langlands, *On the
classification of irreducible representations of real algebraic groups*
(1973), Lemma 4.8, in its formulation for common compact and central data.

`exists_finiteDimensional_compactRelationSpace` applies the result to a
smooth, centre-finite, compact-bifinite function \(F\). A basis selected
from its compact translates gives the relations, and the annihilator of
its compact translate space gives the cofinite ideal. Every linear operator
on smooth functions commuting with compact bitranslations carries the
relations to its image of \(F\). If it also preserves the homogeneous central
equations of \(F\), this image belongs to the same finite-dimensional space.
The conclusion takes the space inside the space of all scalar functions,
so that one can use the topology of pointwise convergence.
