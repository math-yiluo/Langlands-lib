# Discrete series on the Harris norm-one slice

`HarrisSimilitudeDiscreteSeriesStatement` compares the discrete-series predicates of
`RealReductive.Tempered` and `Shimura.PEL.HarrisKottwitzRealTests`. Let `P` be a Harris
representation on which the positive central scalars act through a character, and let `μ`
be a measure on the Harris norm-one group. The statement says that `P` is discrete series
for `μ` if and only if `harrisHilbertRepresentation D C P` is discrete series for the
pushforward of `μ` along `normOneZeroGroupEquiv`.

Both predicates ask for unitarity on the norm-one group and square integrability of
coefficients of compact-finite vectors. The character premise allows
`finitePart_harrisSimilitude_eq` to identify the two finite parts. The norm-one
equivalence matches the restrictions of the action and transports the coefficient
condition with its measure. This is the exponent-two comparison of the structures in
S1.9 and D7.1 of `notes/representation/real-reductive-groups-design.md`.
