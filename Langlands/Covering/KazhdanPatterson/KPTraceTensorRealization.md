# Simultaneous adelic realization of compatible central averages

`KPTraceCoverData.RealizesTensor` collects the conclusions of the central
character restriction and tensor factorization formulas for a fixed choice
of Haar measures and normalization constants. The linear test lives on
the determinant norm one group and the covering test on the quotient by
the lifted positive split centre. The predicate retains the descent of the
covering character, both finite restriction formulas, continuity and compact
support of both tests, the inverse coefficient character law, and the
factorization of the two full central averages.

`exists_realizesTensor` first uses `tensorTopology` and
`exists_kpTraceAdelicTensor` to choose the local central Haar measures and
two nonzero constants. These choices precede the choice of characters. For
any compatible pair with linear character trivial on the positive split
factor, `exists_kpTrace_quotient_character` supplies the descended covering
character with its twisted finite restrictions. The ordinary restrictions
follow from `kpTrace_linear_restriction`. Applying the simultaneous tensor
formula to these characters proves factorization for every admissible pair
of families.
