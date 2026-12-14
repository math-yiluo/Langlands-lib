# Recovering the inducing tuple from standard covering tests

`IsKPTameTupleSeries.standardParameter` identifies the parameter of an irreducible admissible genuine principal series with one-dimensional integral fixed space. Assume the tame normalized splitting, the Hilbert pairing in either orientation, the diagonal cocycle formula, and a topological field identification $E\simeq F$ as in `KPTameStandardValues`. If the series satisfies `IsKPTameTupleSeries` for $z$, then for each Haar measure and uniformizer its `kpCoverStandardParameter` is `Eigenvalues.ofTuple z`.

The auxiliary linear central character `kpTupleCentralCharacter` is the unramified character transported from $E$ that sends a uniformizer to the product of the tuple entries. An integral scalar has order zero, so this character is trivial on integral scalars. The field identification preserves the residue cardinality. Consequently `IsKPTameTupleSeries.standardValues` followed by `kpLinearStandardValue_eq` computes every standard covering test scalar as the corresponding standard Hecke scalar of the tuple. The conclusion follows from `kpCoverStandardParameter_spec` and `eq_of_standardHeckeScalar_eq`.

This is a calculation with the spherical line. A comparison of distribution characters on regular elements requires a separate argument.
