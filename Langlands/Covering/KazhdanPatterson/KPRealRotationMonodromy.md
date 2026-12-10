# Full turns in the real-place quadratic cover

`KPRealRotationMonodromyStatement` concerns an adjacent block at a real place
of a number field in the quadratic adelic cover. It assumes the
Hilbert-symbol formula for the local Steinberg defects. If an additive
rotation lift projects at angle \(\pi\) to the adjacent block rotation,
its value at \(2\pi\) is the central element corresponding to \(-1\)
under `realPlaceRootsEquiv`. The lemma `realRotationMonodromy_coefficient`
shows that an injective coefficient character into \(\mathbb C^\times\)
sends this central element to the complex scalar \(-1\).

The proof uses the adelic coroot multiplication law in `KPAdelicCorootDefect`.
The block rotation at \(\pi\) is diagonal with entries \(-1\) at the
two adjacent coordinates and \(1\) elsewhere. It is the projection of
the canonical coroot lift of the idèle equal to \(-1\) at the chosen real
place and \(1\) elsewhere. Two lifts with this projection have the
same square because the kernel is central of exponent two. By
`kpAdelicCorootLift_mul`, the square of the coroot lift is the idelic
Hilbert pairing of that idèle with itself, embedded in the cover. All
local factors away from the real place equal \(1\).
`realPlaceRootsEquiv_placeSteinbergSymbol` reduces the remaining factor
to the real quadratic Hilbert symbol of \((-1,-1)\), which is \(-1\).

The coefficient-character calculation uses the nontriviality and order
two of that root of unity. Its complex image squares to \(1\), and
injectivity selects the root \(-1\).
