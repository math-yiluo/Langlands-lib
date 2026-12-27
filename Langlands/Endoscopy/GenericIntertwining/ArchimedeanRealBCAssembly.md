# Real tempered Levi parameters for split symplectic and odd orthogonal groups

The construction combines the individual tempered parameters of AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical
groups*, §2.5, in the dual Levi used in §1.7. The input is an irreducible
unitary tempered Hilbert representation of the full standard Levi.

## Residual factor

In positive residual rank, `RealLevi.bcImage` takes the full standard
Weil homomorphism `StandardParameter.toGL` of a real tempered section and
writes its dimension using `ClassicalAdjoint.size`. Since the group is
split, its matrix at every Weil element is the standard inclusion of
the dual component of the section. `bcInclusion_mem` uses the form
condition on that component and the determinant identity from
`SplitBC.dualStatement`. `bcImage_conjugate` transports equivalence of
sections to simultaneous conjugacy by a member of the dual group, using
`StandardParameter.equiv_bc_iff`.

`IsBCResidual` requires the presentation `IsBCParameter` with this very
standard image. At rank zero it requires the trivial homomorphism, in
dimension one for an original symplectic group and dimension zero for
an original odd orthogonal group. In either case
`IsBCResidual.properties` gives continuity, compact closure and membership
in the dual group. The positive rank existence argument uses only the
first clause of `Real.TemperedParameter.ExistenceStatement` with Haar
measure on the zero group of the residual factor.

## The whole inducing representation

`RealLevi.IsBCLeviParameter` relates the inducing representation to a
`ClassicalAdjoint.Parameter` by an `IsHilbertBlockModel`. It requires
irreducible unitary tempered factors, `IsRealMatrixParameter` for each
labelled GL factor and `IsBCResidual` for the residual factor. The
parameter must agree pointwise with their image under `bcDualMatrix`.
The diagram action is trivial and the auxiliary character is one.

`exists_isBCLeviParameter` obtains the model and the bounded GL lists
from `bcReal_exists_temperedBlocks`, using
`ArchimedeanGLFactor.TemperedGLParameterStatement`. It realizes the lists
by `exists_realMatrixParameter`, takes the residual image as above, and
applies `bcAssembly`. `IsBCLeviParameter.bounded` follows for any such
representative from `IsRealMatrixParameter.tempered`, residual boundedness
and `compactClosure_blocks`. Existence is conditional on the GL and
residual correspondence statements. The factorization of the given
representation is obtained in the proof.
