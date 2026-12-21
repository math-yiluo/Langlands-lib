# The tempered tail and the odd generator

`StarCentralFieldStatement` is the packet identification needed when using
AGIKMS, *Local intertwining relations and co-tempered A-packets of classical
groups*, Definition 6.4.1 and Corollary 6.5.2 on a co-tempered presentation.
It is a consequence of the indicated local models.

Fix inducing data with Deligne length one and the catalog's first tensor
factor as the GL Langlands parameter. Fix also the tempered occurrence in
the standard module of the inducing representation. For odd Arthur length
assume `StarCentralModel`. This specifies the tempered parameter for the
central induction, agreement of the parity signs and a block with the
character of the first factor, trivial on Arthur's special linear group.
The standard parabolic models for the central segment have the specified
ambient group, and each of these inductions splits into a finite family of
occurrences in that tempered packet. No multiplicity assumption is imposed.

Then every tempered representation allowed by `HNTTempered` agrees with
an actual packet occurrence admitting `StarTempered` coordinates. These
include its parameter over the common field. At odd length and good type
they mark a generator of the central block with the prescribed dimension
and character. At odd length and the other type the generator is absent.
