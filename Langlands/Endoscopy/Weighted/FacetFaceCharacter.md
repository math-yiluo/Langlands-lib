# The function χ of a face over the common flat

Waldspurger, *Endoscopie et changement de caractéristique : intégrales
orbitales pondérées*, Ann. Inst. Fourier 59 (2009), no. 5, §6.9, proof of
Proposition 6.9, p. 1809, evaluates the factor of a face \(Q\) of the ambient
arrangement through the function
\[
\chi_Q(H') = \sum_{H \in \mathfrak a_L} u^G_Q(H - \psi(H')_L)\,
\bar\mu_{Q,n,v}(H),
\]
where \(Q = LU\) is the parabolic of \(G\) attached to the face, \(H'\) is a
height of the corresponding parabolic \(Q'\) of the centralizer, transported
to \(L\), \(u^G_Q\) is the splitting function of the face, and
\(\bar\mu_{Q,n,v}(H) = \int_{G_{d,v}} 1_{H,Q}(n_F x)\,dx\) is the function
defined after Corollary 4.6 (pp. 1782–1783). Corollary 4.6 gives one function
\(\bar\mu\) for every field with corresponding data, so \(\chi_Q\) is the same
over two local fields once the argument of \(u^G_Q\) is read in coordinates
common to both fields.

The module `FacetHeightCharacter` defines the average
`Facet.Inherited.Parabolic.massCharacter J U n w` of a function `w` on the
common flat `t.flat e T` against the normalized law `J.mass U n` of the height
of the parabolic of `J`, and proves it is the same over two fields under
`HeightLawStatement` (`massCharacter_eq_of_heightLaw`). This module applies
that average to the splitting function of a face, and connects it with the
function \(\chi_Q\) of a face pair, `CentralizerChambers.FacePair.offsetCharacter`
(module `WeightFaceOffset`). As in `FacetHeightCharacter`, the weights are
normalized by \(\operatorname{mes}(K)^{-1}\); the factor
\(\operatorname{mes}(K)\) is kept in
`FacePair.offsetFactor_eq_offsetCharacter` (module `WeightFaceFactor`).

## Notation

- `J : Y.Parabolic T q` is a rational parabolic \(Q = LU\) of the ambient
  group `Y.C.G` of an inherited realization, with Levi roots `T` and roots
  `q`; `U : Y.At Z` is a position and `n` a rational point of `Y.C.G`.
- `R' : Finset E` and `b : Submodule ℝ E` are the roots and the space of the
  ambient arrangement, and `Q : Finset E` is a face of it.
  `splittingFunction R' b Q : b → ℂ` is \(u^G_Q\) (module `HeightSplitting`).
- `κ : t.flat e T → b` gives, for each point `H` of the common flat, the
  coordinates in `b` of the face height difference \(H - \psi(H')_L\).

## Definition

`Facet.Inherited.Parabolic.faceCharacter J U n R' b Q κ` is
`J.massCharacter U n (fun H => splittingFunction R' b Q (κ H))`, that is
\(\sum^{f}_{H} \texttt{J.mass U n H} \cdot u^G_Q(\kappa(H))\), the sum being
`finsum` over `t.flat e T`. It is the function \(\chi_Q\) on the common flat,
for a fixed height \(H'\) whose effect is recorded in `κ`.

## Theorems

- `Facet.Inherited.Parabolic.faceCharacter_eq_of_heightLaw`. Under
  `HeightLawStatement` and the hypotheses of `massCharacter_eq_of_heightLaw`
  (`WaldspurgerGood N (ringChar k)`, `Module.finrank ℤ D.X ≤ N`,
  `t.Invariant e`, the positions of `v₀`, `v` and `v'`, finiteness of
  `t.grade v d`, points `n` and `n'` that carry the bounds of `v` to those of
  `v'`, with the same valuation height `b₀ ∈ t.flat e R`), for a parabolic
  `J' : Y'.Parabolic T q` and position `U' : Y'.At Z` over a second local field
  `F'`,
  `J.faceCharacter U n R' b Q κ = J'.faceCharacter U' n' R' b Q κ`
  for every `R'`, `b`, `Q` and `κ`. The proof is
  `massCharacter_eq_of_heightLaw` applied to `H ↦ splittingFunction R' b Q (κ H)`.
- `Facet.offsetCharacter_eq_faceCharacter`. Let `C` be a
  `CentralizerChambers` datum with roots `R'` and space `b`, `Dq : C.FacePair Q`
  the parabolic pair of a face `Q`, `K` a subgroup of `G₁(F)`, `l₀` a point of
  the Levi `M₁`, `y` a point of `G₁(F)` and `H'` a height of the Levi `Dq.L'`
  of `Q'`. Assume:
  - `ev : t.flat e T ≃ (rationalCharacters Dq.L →+ ℝ)` identifies the common
    flat with the heights of the Levi `Dq.L` of `Q`;
  - `hm`: for every `H`, the normalized measure
    `Dq.pair.Q.heightMass K (rationalPoints.map i₁ l₀⁻¹ * y) (ev H)` (module
    `FacetHeightMass`) of the set of \(x \in K\) with height `ev H` at
    \(l_0^{-1} y x\) is `J.mass U n H`;
  - `hκ`: for every `H`, the difference `ev H - H'.comp (characterRestrict
    Dq.pair.levi)` is the restriction to `Dq.L` of a height `Hm` of `M₁` with
    `C.coord Hm = κ H`.

  Then `Dq.offsetCharacter C K l₀ y H' = J.faceCharacter U n R' b Q κ`. The
  proof unfolds `offsetCharacter`, `ParabolicPair.heightCharacter`,
  `faceCharacter` and `massCharacter`, reindexes the `finsum` along `ev`
  (`finsum_comp_equiv`), and evaluates the face splitting function at each
  restricted height by `faceSplitting_comp` (module `FaceHeightDifference`),
  whose hypothesis is the field `coord` of the face pair.

## Use

For a face \(Q\), `offsetCharacter_eq_faceCharacter` rewrites the function
\(\chi_Q\) of the face pair as `faceCharacter` on the common flat, and
`faceCharacter_eq_of_heightLaw` compares `faceCharacter` over the two fields.
The function \(\chi_Q\) is thus the same over two fields whenever the two
face pairs give the same coordinates `κ` of the face height difference and
their height laws are the laws `J.mass U n` and `J'.mass U' n'`.

## Scope

- `HeightLawStatement` is a hypothesis; this module does not prove it.
- The identification `ev`, the comparison of laws `hm` and the coordinates
  `κ` with `hκ` are inputs. The module does not construct them, and does not
  show that the coordinates `C.coord` of the face height difference are the
  same function on the common flat over the two fields.
