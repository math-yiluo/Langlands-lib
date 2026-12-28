# The SL₂ obstruction from the general obstruction and the determinant test

The theorem `Langlands.Stabilization.Elliptic.SL2.obstructionStatement` proves
[`ObstructionStatement`](Obstruction.md) under the sole hypothesis
`GlobalTorusTateNakayamaStatement`. It applies `obstructionStatement_of_inputs`
to the following four results.

* [`globalObstruction`](../GlobalObstructionProof.md) proves
  [`GlobalObstructionStatement`](../GlobalObstruction.md), the general
  obstruction and κ-inversion of Kottwitz (1986), §§6.2–6.6 and (9.6.4),
  under the same duality hypothesis.
* [`realization`](RealizationProof.md) proves
  [`RealizationStatement`](Realization.md), giving quasi-splitness and simple
  connectedness of `group F`, existence of torus models and invertibility of
  the preimage projection for every model.
* [`normOne_kottwitzGroup`](DualProof.md) proves
  [`DualStatement`](Dual.md), which gives ellipticity and shows that the
  Kottwitz group of a norm-one torus has order two.
* [`determinant`](DeterminantProof.md) proves
  [`DeterminantStatement`](Determinant.md). In universe `0` it gives the determinant
  labels, injectivity of localization, a class of negative sign and the
  two-term average.

Let $F$ be a number field, $d$ a nonsquare and $z=a+b\eta$ of norm one with
$b\neq0$. Fix a torus model $m$ and labels $L$, and let $r$ be
`m.datum z`.

## The datum

`TorusModel.datum_isRegularElliptic` checks the eight conditions of
`RegularDatum.IsRegularElliptic`. Quasi-splitness and simple connectedness
of `group F` are the first two parts of `RealizationStatement`. The field
`m.cover` of the model is an `IsSimplyConnectedDerivedCover` of the two
identities, and its fields give connected reductivity and that the identity
exhibits the derived subgroup. The centralizer condition is the field
`m.centralizer`. Ellipticity is the first part of `DualStatement` for
`m.choice`, whose torus is the norm-one torus itself (`Iso.refl`), with the
invertibility of `m.choice.scToTorus` from `RealizationStatement`. For every
Galois element `TorusModel.datum_isDiscrepancy_one` gives `1` as a witness
for the discrepancy. The inner twisting is the identity on points and the
image of `1` in the group is `1`.

`TorusModel.datum_geometricClass` identifies `r.geometricClass` with
`geometric z`. The reference point is `extendSection` of `m.point z`, and
by the field `m.matrix` its matrix coordinates are those of `embed d z`. Thus
the two points agree after applying the inverse of the coordinates.

`TorusModel.card_kottwitzGroup` takes `Nat.card (kottwitzGroup r.a) = 2`
from `DualStatement`. Applying `Nat.card_eq_two_iff'` at the identity
then gives existence and uniqueness of the nonidentity element.

## Characters of a group of order two

Fix a group $K$ of order two and $\kappa\neq1$ in $K$.

* Every point is $1$ or $\kappa$ (`eq_one_or_eq_of_card_eq_two`).
* A character $\chi:K\to\mathbb C^\times$ is trivial if and only if
  $\chi(\kappa)=1$ (`character_eq_one_iff_of_card_eq_two`).
* Since $\kappa^2=1$, we have $\chi(\kappa)=\pm1$
  (`character_sign_of_card_eq_two`).
* Any two nontrivial characters are equal (`character_eq_of_card_eq_two`).

`sign_of_average` reads off from $(1+s)/2=\mathbf 1_S(x)$ that $s=1$ for
$x\in S$ and $s=-1$ otherwise. Using these facts,
`character_value_eq_of_average` gives $\chi(\kappa)=s$ whenever
$\chi=1$ exactly when $x\in S$.

## The obstruction graph

The map `relabel` is a cast along the equality of geometric classes, and
`relabel_mem_range_iff` and `localize_injective_of_eq` transport the image
of localization and its injectivity along it, by substitution.

For each adelic class $A$ in the fibre of `r.geometricClass`,
`GlobalObstructionStatement` gives a unique character $\chi$ with
`r.HasObstruction A χ`. This character is trivial if and only if $A$ lies
in the image of localization. The equivalence `relabel h` preserves
membership in this image for every equality `h : r.geometricClass = geometric z`.

* Since localization is injective (`DeterminantStatement`), membership in
  its image is the existence of a unique rational lift
  (`mem_range_iff_existsUnique`).
* The two-term average of `DeterminantStatement` at `relabel h A` equals
  the indicator of the image of localization at `geometric z`. Therefore
  `character_value_eq_of_average` identifies $\chi(\kappa)$ with the
  quadratic Artin sign `sign d (L.adelic (relabel h A))` for every
  $\kappa\neq1$.

Every character occurs. For the trivial character take the localization of
the rational class of `m.point z`. Its obstruction is trivial because the
class lies in the image of localization. For a nontrivial character take the
class of sign $-1$ supplied by `DeterminantStatement`, transported back along
`relabel`. If its obstruction were trivial, the class would lie in the image
of localization and the two-term average would give the sign $1$. Its
obstruction is therefore nontrivial, and equals the given character by
uniqueness of the nontrivial character of a group of order two.

## Sources

* Labesse and Langlands, *L-indistinguishability for SL(2)*,
  `labesse-langlands-1979-l-indistinguishability-sl2`,
  `fa8caeff1c665eda645902d9c60c682347b141700a73d5f033c5fd0bb956745c`,
  §5, pp. 755–756, (5.7)–(5.8) and the following character average.
* Kottwitz, *Stable trace formula: elliptic singular terms*,
  `kottwitz-1986-elliptic-singular-terms`,
  `149834aeeb299d6c591b89fbe0cb26e6b188a2a0cd04fcebfca8a8d925e0a538`,
  §§6.1–6.6, pp. 381–383, and §9.6, pp. 394–395, (9.6.4).
