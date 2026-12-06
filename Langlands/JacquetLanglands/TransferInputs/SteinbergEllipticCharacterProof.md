# The Steinberg character on regular elliptic elements

`steinbergEllipticCharacter` proves `SteinbergEllipticCharacterStatement`
with both universe parameters free. The representation it produces is the
special head of the centered segment of length `n` on the trivial character
of `GL₁`, that is, the Steinberg representation; its character is `(-1)^(n-1)`
at every regular elliptic element.

## Reduction to p-adic data

A nonarchimedean local field `F` of characteristic zero determines, through
`LocalFieldData.ofInstances`, a prime `p` (the characteristic of its residue
field), the field data `toPadicField p` on the same carrier and the topological
data `toPadicTopologicalData p` with the supplied topology and valuation.
`padicSteinbergAubertWitness` first constructs the representation on the
p-adic data in rank `n·1`, and `Nat.mul_one` rewrites `n·1` to `n`.
The witness includes the elliptic character and the Aubert identity for
the same representation.

## The construction

Let `ρ` be the cuspidal datum of the trivial representation of `GL₁(F)`. It is
supercuspidal since `GL₁` has no proper standard parabolic subgroup, and it is
unitary by `glSquareIntegrableUnitarity`. Let `Δ = tadicCenteredSegment ρ n hn 0`,
the segment of length `n` whose exponents are centred at `0`.

* **Socle.** By `segmentRankOneZelevinskyCharacter` the irreducible socle
  `Aubert.segmentSocleObject Δ` acts by the scalar character
  `|det|^s · (|·|^{-s} ∘ det)` with `s = (n-1)/2`. These two factors cancel, so
  the socle is the trivial one-dimensional representation, and its character
  is `1` at every point (`hasCharacterValue_one_of_trivial_action`, via the
  trace of the identity of `ℂ`).
* **Head.** By `tadicSpehDatum_isDiscreteSeries` the head
  `St = tadicSegmentHead ρ hn` is irreducible and square-integrable modulo the
  centre.
* **Aubert exchange.** `Aubert.alternatingOperator_segmentSocleClass` and
  `Aubert.segmentSpecialClass_of_object` identify the image of the socle class
  under the unadjusted Aubert operator with `(-1)^(degree Δ - length Δ)` times
  the class of `St`. Here the degree `n·1` equals the length `n`, so the sign
  is `+1`.
* **Character values.** `localValue_alternatingOperator` (module
  `AubertEllipticCharacter`) multiplies a local character value at a regular
  elliptic point by `(-1)^(n-1)`. Through the exact Grothendieck-group
  distribution character `Character.exactK0DistributionCharacter` and
  `Character.exactK0DistributionCharacter_ofRepresentation`, the value `1` of
  the socle becomes the value `(-1)^(n-1)` of `St` for every Haar measure.
* **Carrier universe.** `St` lives in `Type (max uF uV)`. The theorem
  `padicIrreducibleSmoothSmallRealization` gives an equivalent irreducible
  representation in `Type uV`. Square-integrability is transported by
  `isSquareIntegrable_iff_of_equiv` and the character values by
  `hasCharacterValue_iff_of_equivariant`.

## Sources

Deligne–Kazhdan–Vignéras, *Représentations des algèbres centrales simples
p-adiques* (1984), §B.1.h, printed p. 82, fixes the sign `(-1)^(n-1)` of the
Jacquet–Langlands character relation between `GL_n` and a division algebra.
They observe that the trivial representation of the division algebra
corresponds to the Steinberg representation. The trivial character is `1`, so
this sign is the value of the Steinberg character on the regular elliptic set.
Badulescu, *Correspondance de Jacquet-Langlands pour les corps locaux de
caractéristique non nulle* (2002, arXiv:math/0201117), states the value
directly in the proof of Proposition 5.8: the character of the Steinberg
representation of `GL_n` equals `(-1)^(n-1)` on the regular elliptic elements.

Waldspurger, *Sur les intégrales orbitales tordues pour les groupes
linéaires : un lemme fondamental*, V 9 (printed p. 874), uses the
alternating parabolic-induction formula for the Steinberg class.

The Lean modules derive the value as follows. The unadjusted alternating
induction–Jacquet sum `Aubert.alternatingOperator` (Aubert 1995, Définition
1.5) is applied to the class of the trivial representation. On the regular
elliptic set, every term induced from a proper standard parabolic has
character zero by `properParabolicCharacterVanishing`, the character vanishing
of Henniart–Lemaire (2011), II.4.8, printed p. 91. The module
`AubertEllipticCharacter` applies it to each irreducible Levi constituent.
Only the whole-group term remains, and it carries the sign `(-1)^(n-1)`.

The proof uses no Jacquet–Langlands existence or correspondence statement.
