# Finite-length stalks on completed local spectra

`Defect.completed_germ` compares the stalk of a sheaf of modules with
global sections of its pullback to the spectrum of the completed local
ring. The base is locally Noetherian and the stalk at the chosen point must
have finite length. The result is an equivalence of underlying sets that
carries germs of global sections to the corresponding pulled-back sections.
It is used for the direct image of a normalization quotient.

The powers of the maximal ideal acting on a finite-length module stabilize
by the Artinian condition. Hence every Cauchy sequence has a limit given
by its term at the stabilization index. The Noetherian condition gives
finite generation and adic separatedness. The tensor product description
of completion now shows that extension by the completed ring via the map
sending a vector to its tensor with 1 is bijective.

On a local spectrum every neighbourhood of the closed point is the whole
space. Thus global sections and the stalk there agree by the germ map.
The proof identifies this latter stalk of the pullback using
`StalkPullback.pullbackStalkTensorEquiv`. Compatibility on individual
sections follows from the identity between the units of the two composite
adjunctions that give this comparison. The closed point's stalk ring is
identified with the completed ring via `stalkClosedPointIso`.
