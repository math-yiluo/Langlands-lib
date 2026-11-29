# Unique transfer of simple characters in one endomorphism algebra

`simpleCharacterTransfer` proves `SimpleCharacterTransferStatement`, the
existence and uniqueness assertion of Bushnell and Kutzko, *The admissible dual
of GL(N) via compact open subgroups* (1993),
`bushnell-kutzko-1993-admissible-dual-gln`, SHA-256
`811693b94c03fcbc2cfe33955bc5a00b0fc0b5645ca343f8cc1a3c6511de9c73`,
(3.6.1), printed p. 127 (PDF p. 139). The two simple strata have the same
element of the same endomorphism algebra and may have different hereditary
orders. At equal normalized depths, each simple character on the first group
has a unique simple character on the second group with the same values on
their entire intersection. The proposition quantifies over every pair of
defining-sequence choices, with independent field and vector-space universes.

The proof applies `simpleCharacterTransferReduction`.
`pureStratumSimpleApproximation` supplies the simple approximation and
ramification divisibility used to construct a common critical approximation.
`simpleStratumGroupProperties` supplies the subgroup carriers, the product
with the relative units, and the normalizer inclusions.
`simpleCharacterRestrictionTheorem` provides the critical-approximation twist
of (3.3.18), printed p. 112 (PDF p. 124). `simpleCharacterChoice` supplies
defining-sequence independence.

In the terminal case the reduction matches the relative determinant
characters and the trace character on the deeper subgroup. In the nonterminal
case it transfers the high characters for a common approximating element by
induction on the difference between the initial level and the finite critical
cutoff. The trace twists give the corresponding restrictions for the original
element. Matching the relative determinant characters and factoring the
intersection give existence and uniqueness on the second group. Independence
of the defining sequence carries the agreement to the specified choices. This
implements the transfer induction in (3.6.1), printed pp. 127–136 (PDF
pp. 139–148), and uses the intersection decomposition of (3.6.10) at the
identity, whose proof is on printed pp. 140–141 (PDF pp. 152–153).
