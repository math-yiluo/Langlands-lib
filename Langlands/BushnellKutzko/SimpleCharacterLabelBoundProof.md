# The principal-order label bound for simple characters

The theorem `simpleCharacterLabelBound` proves
`SimpleCharacterLabelBoundStatement`. Its proof applies
`simpleCharacterLabelBoundReduction` to four theorems of the Library:
`simpleCharacterClassCover`, `simpleStratumLabel`,
`simpleCharacterConjugation`, and `simpleCharacterInvariants`.

Using the class cover, the reduction chooses for each simple character pair a
simple stratum whose assigned pair is conjugate to it by a unit of the order.
The label of that stratum defines the label of the pair. The stratum label
theorem and the conjugacy clause of the class cover put pairs of equal label
in a single order-unit conjugacy class.

An order unit preserves the indexed chain. Conjugation therefore transports
the chosen stratum to one at the same chain and levels whose character set
contains the original pair, preserving its ramification index and residue
degree. The common-character invariant theorem identifies these with the field
invariants of every stratum at those levels carrying the pair. This transfers
both stratum label identities to the character label, including the
ramification product formula for a principal order.

C. J. Bushnell and P. C. Kutzko, *Simple types in GL(N): computing conjugacy
classes* (1994), Corollary (2.5), printed p. 120 (PDF p. 133), Theorem (2.3),
printed p. 119, and Proposition (1.14), printed p. 116. Literature ID
`bushnell-kutzko-1994-simple-types-conjugacy-classes`, SHA-256
`fd2077476192d9db15188feea9ff73774fe96296a2a31412d612f2081581efaa`.

C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact open
subgroups* (1993), Proposition (3.5.1), printed p. 117 (PDF p. 129). Literature ID
`bushnell-kutzko-1993-admissible-dual-gln`, SHA-256
`811693b94c03fcbc2cfe33955bc5a00b0fc0b5645ca343f8cc1a3c6511de9c73`.
