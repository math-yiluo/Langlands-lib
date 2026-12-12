# Semilocal Whittaker factorization from three inputs

`kpThetaSemilocalWhittakerFactorization_of_inputs` derives
`KPThetaSemilocalWhittakerFactorizationStatement` from
`KPThetaFiniteComponentStatement`, `KPExceptionalResidueStatement` and
`KPThetaSemilocalWhittakerRankOneStatement`. The named properties version of the
theorem works with the rational splitting supplied as a parameter. The reduction
formalizes the tensor evaluation and the extraction of the Whittaker functional
in the proof of Theorem II.2.5 (b) of Kazhdan and Patterson,
*Metaplectic forms*, §II.2, p. 126.

## Tensor decomposition

Put \(Y=\bigotimes_{v\in S} V(R_v)\) and let \(W\) be the span of the residue
sections. The multiplicity space \(M\) is the space of linear maps
\(m\colon Y\to W\) that intertwine each local action with right translation
in the adelic cover. The map \(\Phi(y\otimes m)=m(y)\) is
`TensorIsotypy.jointEval`.

The finite-component hypothesis gives isotypy of \(W\) at each place of \(S\).
The representations of the realizations are irreducible and have scalar
self-intertwiners. Right translation by different places commutes, so the
finite tensor evaluation theorems make \(\Phi\) injective with range \(W\).
Equivariance follows from the defining intertwining relation on pure tensors
and additivity.

## Whittaker functional and scalar

The rank-one input gives a form \(L_0\) such that, for each \(m\) and each \(e\)
with trivial coordinates at \(S\), the coefficient \(W_\psi(m(y))(e)\) is
a scalar multiple of \(L_0(y)\) for every \(y\). By the residue hypothesis,
the values of \(m\) are continuous and rationally left invariant. Hence the
Whittaker transformation lemma applies at every \(v\in S\).

If some such coefficient is nonzero, its scalar is nonzero. Fix the
corresponding \(m\) and \(e\), apply the transformation lemma to the
coefficient, and cancel the scalar. The result is the Whittaker relation
for \(L_0\) at each \(v\in S\) with the nontrivial component of \(\psi\) at \(v\).
If all the coefficients vanish, the zero form satisfies those relations and
gives the factorization with scalar zero. In either case the scalar function
is defined by choice on the elements \(e\) with trivial coordinates at \(S\)
and by zero elsewhere.
