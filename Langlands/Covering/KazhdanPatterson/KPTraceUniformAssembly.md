# Uniform choices for a family of auxiliary tensors

`KPTraceCoverData.uniformAssembly` proves `UniformAssemblyStatement` for a
totally complex field. Fix a restricted tensor realization with the actual
central restrictions and local central Haar measures. Assume that the
linear central character is trivial on the positive split factor and occurs
on a cuspidal realization. Outside a finite set $S_0$, assume that the
degree is a unit, the cuspidal realization has local integral fixed vectors
and the covering character satisfies `OutsideCentre`.

Choose a subset of $S_0$ by a predicate $Q$ and fix an `IntegralPair` at
each of its places. It must contain two distinct places $v_0,v_1$.
Then there are positive linear and covering scales on $S_0$ and positive
covering scales at infinity with the following property.

* Keep the prescribed tests at $Q$ and choose any `Matches` pair at
each remaining place of $S_0$. At some $k\in S_0$, require regular
semisimplicity of the $n$th powers on the nonzero set of the linear test
and of the projections on the nonzero set of the covering test.
* For any complex general linear Haar measure, radius parameters and
successor index, one obtains tensors $F,U$ with the indicated
`HasArchPowerFactors` and with precisely the scaled `selectedLinear`
and `selectedCover` factors on $S_0$.
* Write $T$ for $U$ with `archScale` applied using the chosen infinite
scales. Then $F,T$ satisfy `kpTraceTensorFactors` and `MatchedTensor`
with selected set $S_0$ together with all infinite places. They satisfy
`AuxiliaryConditions` for every family of local covering Haar measures.
The matching assertion includes a tame tail outside the selected set.

The proof combines finite rescaling, complex central averaging and the
auxiliary tensor construction. At a place of $Q$ use `realizedScales` for
the given integral pair, and elsewhere use its uniform matching clause.
`archMatchedFactors` chooses the infinite scales. Extend the two scaled
tail units by the radial powers and apply `RealizesTensor.tameOutside`.
Finite replacement commutes with `archScale`, so `auxiliaryAssembly`
applies with $v_0$ for removal, $v_1$ for cuspidality and $k$ for regularity.
One choice of local Haar measures gives `MatchedTensor`, from which
`TameOutside.assemble` and the realized central averages give the tensor
conditions. The auxiliary argument works for every such choice of measures.
