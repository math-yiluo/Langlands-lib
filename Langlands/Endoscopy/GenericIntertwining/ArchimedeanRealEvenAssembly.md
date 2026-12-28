# Parameters of real even special orthogonal Levis

The Levi product and its parameter in AGIKMS, *Local intertwining relations
and co-tempered A-packets of classical groups*, §§1.7 and 2.5, motivate the
following construction. It uses the flags of `EvenOrthogonal.Cuts m` in
dimension \(2(m+1)\). Their residual space has dimension
\(2(m-\mathrm{last}+1)\), so the residual group includes the plane case.
The discriminant label `η` is true in the nonsplit case, whereas the flag
has split label `!η`.

`RealLevi.evenInclusion` puts the connected dual group in the anti-diagonal
basis of `EvenCoordinates.mat`. The nonidentity component acts by the
middle reflection by `EvenCoordinates.epsilon_conj`. Composing with the
discriminant gives the action `evenComponent (!η) component w`. Thus
`evenImage` is [`EvenCoordinates.left`](../Real/TemperedParameter/EvenCocycle.md)
with codomain `EvenGL m`. This connected coordinate is a cocycle for
the action. Its continuity, boundedness and membership in the
dual group follow from `evenCocycle`.

`realEvenAssembly` applies `evenAssembly` to the GL Weil representations
and this cocycle. `evenImage_related` transports the intertwining equation
for `StandardClassical.Related` through the matrix inclusion. Consequently
`realEvenAssembly_related` gives a single twisted conjugation by a dual
Levi element after applying the prescribed component to the first
parameter. The conjugator is `evenDualMatrix` of the GL basis changes
and the connected residual conjugator. The middle reflection commutes
with insertion of the GL blocks by `evenAction_matrix`.

`IsEvenLeviParameter` requires a Hilbert tensor realization of the given
Levi action, irreducible unitary tempered factors, `IsRealMatrixParameter`
on each GL factor and `IsEvenParameter` on the residual group. The
parameter must equal the resulting assembly. Its boundedness follows
from `IsRealMatrixParameter.tempered` and `evenAssembly_bounded`.

`exists_isEvenLeviParameter` assumes the GL comparison
`TemperedGLParameterStatement` and the residual existence theorem
`TemperedParameter.ExistenceStatement` as hypotheses. It obtains the
Hilbert model from `specialReal_exists_temperedBlocks`, realizes each
bounded GL list by `exists_realMatrixParameter` and applies the even
orthogonal clause of residual existence with Haar measure on the zero
group. The component comparison assumes a relation between residual
sections. It makes no assertion about which sections occur on restriction
of a full orthogonal representation.
