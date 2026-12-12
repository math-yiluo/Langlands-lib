# Semilocal Whittaker factorization from finite components and rank one

`KPThetaSemilocalWhittakerFromComponents` is the implication
\[
 \texttt{KPThetaFiniteComponentStatement}\ \longrightarrow
 \texttt{KPThetaSemilocalWhittakerRankOneStatement}\ \longrightarrow
 \texttt{KPThetaSemilocalWhittakerFactorizationStatement}.
\]
All three propositions have the same universe parameter. The theorem `kpThetaSemilocalWhittakerFromComponents` proves this implication. The finite-place input gives isotypy under each local action. The rank-one input gives a common linear form on the tensor product at the selected places, with a scalar that may depend on the equivariant map and the argument away from those places.

## Origin and scope

The separation of the two groups of places comes from the proof of Theorem II.2.5(b) in Kazhdan and Patterson, *Metaplectic forms*, §II.2, p. 126. The reduction here adapts the tensor argument of `KPThetaSemilocalWhittakerFactorizationReduction` to the transformation theorem `borelWhittakerCoefficient_lift_mul`. It applies to the full section space in the factorization statement. It needs no separate assertion of existence or regularity of exceptional residues. The statement already supplies a continuation and a residue satisfying the specified limiting relation in each application. Neither representation-theoretic input is proved here.

## Proof

For each place in the finite set, the given realization is irreducible with scalar endomorphisms by `KPThetaSemilocalWhittakerTransformation`. Take the multiplicity space to be the joint intertwiners into the residue span. By `FiniteTensorIsotypy`, evaluation from the tensor product with this multiplicity space is injective and has range precisely the span. This uses commutation of the actions and the assumed isotypy. Equivariance follows first on simple tensors, then by tensor induction.

The completed L-functions are meromorphic and the continuation domain is dense, so `neBot_nhdsWithin_kpExceptionalResidueDomain` gives a nontrivial filter. Apply `kpExceptionalResidueRationalInvariance` to the canonical flat family. Span induction then gives rational invariance for every function in the image of evaluation. At a selected place the local lifted unipotent commutes with an argument trivial there. The lift and character comparison from `KPThetaSemilocalWhittakerTransformation`, together with commutation of the coefficient with right translation and `borelWhittakerCoefficient_lift_mul`, gives the required local transformation law on every joint intertwiner.

If a coefficient is nonzero, its scalar multiple relation from rank one has nonzero scalar. Cancelling that scalar in the transformation law shows that the common form is a Whittaker functional at each selected place. If all the relevant coefficients vanish, take the zero form and zero scalars. Choosing the scalars on the allowed arguments and extending by zero elsewhere gives the function in the conclusion.
