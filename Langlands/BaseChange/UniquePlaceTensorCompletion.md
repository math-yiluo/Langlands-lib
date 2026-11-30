# Elliptic nonvanishing at a base place with a unique upper place

Module `Langlands.BaseChange.UniquePlaceTensorCompletion`, namespace `Langlands.BaseChange`.
It proves one theorem, `exists_sigmaEllipticSupported_twistedDistribution_ne_zero_uniquePlace`.

## Statement

Let `E/F` be an extension of number fields, `v` a finite place of `F`, and `w` a place of
`E` above `v` such that every place of `E` above `v` equals `w`. Let `σ` be an `F`-algebra
automorphism of `E` with `IsCyclicAlgebra σ l`, and `0 < n`. The completion `F_v` is a
nonarchimedean local field, and `F_v ⊗_F E` is a topological ring with the module topology
over `F_v`; `GL_n(F_v ⊗_F E)` is Hausdorff, locally compact and totally disconnected with
its Borel measurable structure.

Let `τ` be an irreducible supercuspidal complex representation of `GL_n(E_w)`, and let `P` be
`τ` composed with the homomorphism `GL_n(F_v ⊗_F E) → GL_n(E_w)` induced by the
`w`-coordinate of `finiteTensorMap v`. Assume that `P` is admissible and that
`TwistedSupercuspidalEllipticNonvanishingStatement` holds. Then for every
`SigmaIntertwiner` `A` of `P` for the automorphism `id ⊗ σ` of `F_v ⊗_F E` and every Haar
measure `μ` on `GL_n(F_v ⊗_F E)` there is a Schwartz–Bruhat function `φ` on
`GL_n(F_v ⊗_F E)`, supported in the `(id ⊗ σ)`-elliptic set, with
`twistedDistribution μ P _ A φ ≠ 0`.

## Proof

The module `Langlands.Global.AdelicFunctoriality.UniquePlaceTensor` supplies the
isomorphism `uniquePlaceTensorEquiv` of `F_v ⊗_F E` with `E_w`, which is the `w`-coordinate
of `finiteTensorMap v`, is a homeomorphism for the module topology, and carries `id ⊗ σ` to
the extension of `σ` to `E_w`. That extension has the same order `l` and makes `E_w` a
cyclic algebra over `F_v`. The theorem
`exists_sigmaEllipticSupported_twistedDistribution_ne_zero_of_ringEquiv` of
`Langlands.BaseChange.TwistedEllipticNonvanishingTransport` transports the nonvanishing
statement for the field `E_w` along this isomorphism. The matrix homomorphism it uses is the
one defining `P`, which is checked entry by entry.
