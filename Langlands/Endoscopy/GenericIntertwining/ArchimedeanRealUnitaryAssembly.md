# Real unitary Levi parameters on Hilbert inducing data

The product description of tempered inducing data in AGIKMS, *Local
intertwining relations and co-tempered A-packets of classical groups*,
§§1.7 and 2.5, specializes here to complex GL factors and a residual
unitary group. The two choices of `SplitBC.Family` index the even and odd
ambient dimensions in `unitaryStandard`.

`RealLevi.IsUnitaryLeviParameter` requires a Hilbert tensor realization
of the given Levi action with irreducible unitary tempered factors. On
each GL factor `ComplexClassical.IsGLCharacterParameter` identifies the
ordered character list via the infinitesimal equivalence in the complex GL
correspondence. The residual section must satisfy `IsUnitaryParameter`.
The resulting `realUnitaryAssembly` uses `unitaryAssembly` with the
diagonal parameters of those lists. In particular, a complex Weil element
and its conjugate supply the two GL coordinates, and the value at the
other component representative uses evaluation at minus one.

`exists_isUnitaryLeviParameter` assumes `TemperedGLParameterStatement`
and `TemperedParameter.ExistenceStatement`. It obtains the Hilbert factors
and bounded lists from `unitary_exists_temperedBlocks`, orders the lists
with `exists_glCharacterParameter`, and applies the unitary clause of
residual existence with Haar measure on the zero group. Each list gives
unitary characters. Compact closure of the GL images follows from
`isCompact_closure_glParameter`, and `unitaryAssembly_bounded` gives
boundedness of the assembled cocycle.

For **fixed Hilbert factors**, `realUnitaryAssembly_conjugate` assumes
`TemperedParameter.IndependenceStatement` for the residual group. The GL
comparison follows from `IsComplexHilbertParameter.perm` by induction on
the list permutation, matching positions even for repeated characters.
The resulting permutation matrices conjugate the diagonal parameters.
Projecting the residual section intertwining equation to its left
coordinate gives twisted conjugation. `unitaryAssembly_conjugate` embeds
these changes of basis into one dual Levi conjugator, using each GL basis
change in both coordinates. This independence assertion concerns the
parameter representatives for the chosen factors.
