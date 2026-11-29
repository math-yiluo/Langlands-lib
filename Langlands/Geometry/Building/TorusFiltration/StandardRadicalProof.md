# Proof of the standard zero-plus radical description

`Langlands.Geometry.Building.standardTorusZeroPlusRadical` proves
`StandardTorusZeroPlusRadicalStatement` at its universe parameter `u`.
This is Kaletha–Prasad Proposition B.9.1 over the maximal unramified
field.

Let `F` be a nonarchimedean local field and `T` a torus over
`inertiaFixedField F`, with `hT : IsTorus T.toGrp`. Let
`M = connectedNeronModel F T hT` be its connected Néron model. The
statement asks for a group scheme `U` over the residue field of
`fixedFieldIntegers F` and a morphism `i : U ⟶ M.specialFibre` with
`IsUnipotentRadical i`. For this `i`, the integral sections of `M`
whose reduction lies in the range of `rationalPoints.map i`, mapped
into `T(K)` by `M.integralPointMap`, must form exactly the set
`M.integralPoints ∩ ⋃ r > 0, localTorusFiltration F T hT r`.

The proof applies `exists_standardZeroPlus_radicalPreimage F T hT`
from `Langlands.Geometry.Building.TorusFiltration.ZeroPlusRadicalComparison`.
That theorem gives a represented radical `i : U ⟶ M.specialFibre` with
`IsUnipotentRadical i`. It also gives the required equality with its
two sides exchanged. The proof keeps `U`, `i` and the radical
witness and uses the symmetry of that equality. That theorem has a
further conclusion: each section in the preimage maps into the image
of a shallow induced torus at some depth `0 < r < 1`. The statement
does not need it, so the proof drops it.

The proof of `exists_standardZeroPlus_radicalPreimage` works as
follows. Its Markdown page and Lean file give the details.

* The special fibre is commutative. The residue points of the radical
  are exactly the residue points killed by a power of the residue
  characteristic `p`. This uses `solvableTorusQuotient`, the
  greatest-subgroup property of `IsUnipotentRadical`, and
  `exists_hasUniformPowerExponent_of_isUnipotent`. The radical
  itself comes from `unipotentRadicalExistence`.
* A section of the connected Néron model lies in the strictly positive
  standard union exactly when its reduction is `p`-primary. The proof
  of this uses the bounded induced norm cover. Each section splits
  into a principal part from a shallow induced image and a part killed
  by an exponent prime to `p`.

The source is Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*
(2023), registered as `kaletha-prasad-2023-bruhat-tits-new-approach`,
SHA-256 `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
Proposition B.9.1 and its proof are on printed pp. 684–685 / PDF
pp. 715–716. The standard filtration is Definition B.5.1, and the
strict-depth union convention is Definition B.5.2 (printed p. 667 /
PDF p. 698). The source first settles the induced torus
`R_{L/K} 𝔾_m` and then embeds `T` in the induced torus `R_{L/K}(T_L)`.
The Lean route instead identifies the radical points with the
`p`-primary residue points. It reaches `T` from an induced torus
through the norm cover, not through that embedding.
