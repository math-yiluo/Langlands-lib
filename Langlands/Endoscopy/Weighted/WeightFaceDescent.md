# Descent of the weight of a face to the faces of the centralizer

Waldspurger, *Endoscopie et changement de caractéristique : intégrales
orbitales pondérées*, Ann. Inst. Fourier 59 (2009), no. 5, §6.9, proof of
Proposition 6.9, p. 1807, first decomposes the weight
\(v^G_M(\tilde\psi(g')\nu_F x)\) as a sum over the faces \(Q\) of the weight
\(c^Q_M(g')\) of the \((Q, M)\)-family deduced from the centralizer, times a
splitting function. This sum is
`CentralizerChambers.offsetFaceSum` of the module `WeightFaceFactorSum`. He
then applies the descent formula 6.8(12) (p. 1804, after Arthur,
Proposition 7.1) to the weight of each face:
\[
c^Q_M(g') = \sum_{S' \in \mathcal F^{Q'}(M')} d^Q_{M'}(M, S')\,
v^{S'}_{M'}(g').
\]
Here the \(S'\) are parabolic subsets of the centralizer and the weights
\(v^{S'}_{M'}(g')\) are weights of the centralizer. This module states that
step. The weight of a face is `CentralizerChambers.restrictedWeight` (module
`WeightFaceRestriction`). The weights \(v^{S'}_{M'}\) are the face weights
`Facet.Inherited.Parabolic.faceWeight` of rational parabolics of an inherited
realization. They are read in Euclidean coordinates through
`Facet.Inherited.Parabolic.FaceChambers` (module `FacetFaceChambers`).

## Notation

- `C : CentralizerChambers B₁ B₁' ψ i₁ i₁' R' R₀ b a₀` is the chamber datum.
  The ambient roots `R'` lie on `b = 𝔞_M`, and `C.restrictedHeight g'` are
  the restricted centralizer heights at `g'`.
- `(RH, aH)` is a root set of the centralizer with Levi space `aH ⊇ b`. The
  heights `Hc : Finset E → aH` lie under the restricted heights
  (`HeightsUnder R' RH b aH (C.restrictedHeight g') Hc`).
- `Q = posSet R' q` with `q ∈ b` is a face of `(R', b)`, and `posSet RH q` is
  the corresponding face of `(RH, aH)`. `z` is the central space of the Levi
  roots of `Q`, and `ξ` is a transverse offset for the Levi roots of
  `posSet RH q`.
- The sum runs over the Levi spaces `L` of `(leviRoots RH (posSet RH q), aH)`.
  For each one, `dDescent b z aH L` is the descent coefficient and
  `descentSection (leviRoots RH (posSet RH q)) b z ξ L` is the face it
  selects.

## Definition

`Facet.descentFaceWeight R₁ b z a J g` is the sum over the Levi spaces `L` of
`(R₁, a)` of `dDescent b z a L * (J L hd).faceWeight g`, where the term is
`0` when the coefficient vanishes. The rational parabolics `J L hd :
Y.Parabolic (Tl L) (ql L)` are needed only for the `L` with `hd :
dDescent b z a L ≠ 0`. This is the right side of the descent formula, with
the weights of the faces read on rational parabolics.

## Theorem

`Facet.restrictedWeight_eq_sum_faceWeight` assumes:

- `R'` and `RH` are root sets with Levi spaces `b` and `aH`, and `b ≤ aH`;
- `HeightsUnder R' RH b aH (C.restrictedHeight g') Hc`;
- the negatives of `C.restrictedHeight g'` and of `Hc` are positive
  orthogonal sets;
- `q ∈ b`, the central space of the Levi roots of `posSet R' q` lies in that
  of `posSet RH q`, and `ξ` is a transverse offset;
- for every `L` with nonzero descent coefficient, a rational parabolic `J L`
  and a datum `X L : (J L).FaceChambers (leviRoots RH (posSet RH q)) aH S_L`,
  where `S_L` is the descent section;
- for every chamber `c` of `J L`,
  `Hc (posSet RH q ∪ (X L).chamber c) = (X L).coord (H_c(g))`, where `H_c(g)`
  is the height at `g` of the chamber of `c`.

It concludes that
`C.restrictedWeight g' (posSet R' q) = descentFaceWeight (leviRoots RH (posSet RH q)) b z aH J g`.

## Proof

The proof proceeds in four steps.

1. `HeightsUnder.descent_on_face` (module `WeightFaceRestriction`) rewrites
   the restricted weight of the face as `descentWeight` (module
   `CentralizerDescent`) at `posSet RH q`.
2. `descentWeight` is a sum over the same Levi spaces `L`, so the two sums
   are compared term by term. Terms with vanishing coefficient are zero on
   both sides.
3. For a nonzero coefficient, `faceSpace_descentSection` shows that the
   descent section is a face of `(leviRoots RH (posSet RH q), aH)`. Its
   hypothesis `z ≤ b` is `centralSpace_le_of_isLeviSpace`.
4. `FaceChambers.faceWeight_eq_twistedWeight`, with `weightHull` for
   `WeightHullStatement`, identifies the face weight of `J L` with the twisted
   weight in the descent sum. The positivity it needs is
   `isPositiveOrthogonalSet_face`.

## Scope

- The datum `C`, the root set `(RH, aH)`, the heights `Hc`, the offset `ξ`,
  the parabolics `J L` and the face data `X L` are inputs. The module does
  not construct them from a leading toral element.
- The points `g'` (for `C`) and `g` (for the parabolics `J L`) are
  independent in the statement. They are linked only through `Hc`.
- The module does not combine this with the face sum of `WeightFaceFactorSum`
  into a double sum over faces and Levi spaces.
