# Independence of the lattices `𝔤_{x,r}` from the chosen model: proof

Lean module: `Langlands.Geometry.Building.KPMoyPrasadLieIndependenceProof`.

## Result

`moyPrasadLieIndependence : MoyPrasadLieIndependenceStatement.{u}` proves the statement
`MoyPrasadLieIndependenceStatement` of `KPMoyPrasadLieLatticeStatements` (Kaletha–Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), Corollary 2.10.11, for the lattices
`𝔤_{x,r} = Lie(𝒢_{x,r})` of §13.3.1). Let `F` be a nonarchimedean local field, `G` an affine
group over `F`, `P : ParahoricBuildingData G` with the apartment axioms, and let
`𝒢_{x,r} = P.moyPrasadModel hG hP h x r` be the model chosen in `KPMoyPrasadLieLattices`. Every
smooth model `M` of `G` over `𝒪[F]` whose integral points over the integers of the maximal
unramified extension `K = inertiaFixedField F` equal those of `𝒢_{x,r}` has
`M.lieLattice = P.moyPrasadLie hG hP h x r`.

## Proof

`P.moyPrasadLie hG hP h x r` is by definition the Lie lattice of `𝒢_{x,r}`, and `𝒢_{x,r}` is
smooth (`ParahoricBuildingData.moyPrasadModel_isSmooth`). The Library lemma
`IntegralModel.lieLattice_eq_of_unramified` (module `KPMoyPrasadLieLattices`) says that two
smooth models of `G` over `𝒪[F]` with the same integral points over the integers of `K` have the
same Lie lattice; it applies to `M` and `𝒢_{x,r}` with the hypothesis on the integral points.
That lemma is KP Corollary 2.10.11 for Lie lattices: by KP Corollary 2.10.10
(`unramifiedSmoothHomExtension`) the identity of `G` extends to homomorphisms of models in both
directions, and a homomorphism of models extending the identity carries the Lie lattice of its
source into that of its target.

## Source

- Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
  `kaletha-prasad-2023-bruhat-tits-new-approach`, Corollaries 2.10.10–2.10.11 (p. 124) and
  §13.3.1 (p. 470).
