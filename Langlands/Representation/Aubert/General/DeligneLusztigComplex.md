# The signed induction–Jacquet complex and its terminal quotient

`Langlands.Aubert.General.Complex.cochainFunctor` gives Mathlib's
`CochainComplex` on the smooth objects and intertwiners of
[Complex](Complex.md) and [Naturality](Naturality.md). Its input is the
same family of semidirect decompositions indexed by sets of removed roots,
with parabolics antitone and unipotent radicals monotone, closed and
unimodular. This construction also works before specialization to a
reductive group.

The model is the display on p. 1 and footnote 1 of Bernstein,
Bezrukavnikov and Kazhdan, *Deligne-Lusztig duality and wonderful
compactification*, `bbk-1701-07329-deligne-lusztig-duality`, PDF SHA-256
`b4d7e169c2116d536827229d92c72e10d16697edf3477358bef10b32267562c6`.
The display uses normalized induction and Jacquet functors. On degree
$q$, the input of `CochainComplex.of` is exactly `degreeFunctor q`.
`cochain_d` identifies the differential with `differentialNat q`.
For each target set $s$ of size $q+1$, the term from $s\setminus\{a\}$
uses the transition of `Complex` with coefficient
$(-1)^{|\{b\in s\mid b<a\}|}$, the convention of
[SignedCutComplex](../SignedCutComplex.md). The source leaves the choice
of signs implicit. The identities `differential_square` and naturality of
`differentialNat` give the complex and its action on all smooth maps.

`cochain_incoming` includes the zero map into degree zero. The equality
between the concrete incoming range and `boundary` lets
`isZero_cochain_homology` turn equality of the outgoing kernel with that
boundary into categorical vanishing. The proof reflects exactness through
the faithful forgetful functor to complex modules.

`opcyclesIsoTerminal` compares two cokernels of this incoming map. One is
Mathlib's opcycles object. The other is the representation on the actual
quotient by `boundary`. Its projection is surjective and its kernel is
the incoming image by `incomingDifferentialNat_exact`, giving the second
cokernel property. `p_opcyclesIsoTerminal` identifies their projections.
On any full subcategory where the next term vanishes, `cohomologyIsoTerminal`
composes the canonical cohomology-to-opcycles isomorphism with this
comparison. Naturality follows by cancelling the epimorphic projection
and using naturality of `terminalProjectionNat`.
