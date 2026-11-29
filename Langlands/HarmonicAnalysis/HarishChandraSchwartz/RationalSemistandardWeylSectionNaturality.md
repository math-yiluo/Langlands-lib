# Inducing naturality of intrinsic Weyl fibers

`CoefficientFiber.fiberEquiv_natural` specializes the pointwise naturality of translated normalized fibers to translation by the identity. The quotient compactness on each side comes from the actual compact factorizations. The dynamic and intrinsic parabolic and radical subgroups agree inside the ambient group.

The source and target fiber identifications at the unit character use this naturality with their respective parabolic presentations. The target inducing equivalence is the pullback along the inverse Levi conjugation used to define the target representatives. The two inducing identifications at the unit character have the same coefficient transport whenever their endpoints agree, by the Schur argument on the inducing representation.

The actual comparison is natural for the induced equivalence on the source and the inverse equivalence on the conjugate target. A common unitary twist gives constant transport in each compact chart. The chart on the target is read at the conjugate parameter. The theorem `actualComparison_inducing_transport` uses coefficient agreement, injectivity on a dense subset and weak continuity to give the transport identity at every parameter.

The proof of `actualFamily_natural` applies that identity at the unit character, passes through the intrinsic fiber identifications and cancels the inverse transport on the target. The canonical comparison witnesses from `actualFamily_certified` identify these values with the given actual comparison family.

The compact chart and comparison used here are those of Waldspurger, *La formule de Plancherel pour les groupes p-adiques* (2003), IV.1 and V.3. The naturality assertion is derived from the corresponding actual normalized coefficient identities.
