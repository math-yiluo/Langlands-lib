# Proof of finite simple quotient tests for nilpotence

`Langlands.finiteSimpleQuotientNilpotence` uses the descending chain
condition on submodules to choose finitely many maximal submodules whose
intersection lies in every maximal submodule. If the image of `f` lies in
each selected submodule, it therefore lies in every maximal submodule.

By the codisjointness part of the Fitting decomposition, the kernel and
image of a sufficiently high positive power of `f` sum to `M`. The image
of this power is contained in the image of `f`. If the kernel were proper,
the ascending chain condition would give a maximal submodule containing
it. That maximal submodule would also contain the image of the power and
hence their sum `M`. Thus the power has kernel `M` and is zero.
