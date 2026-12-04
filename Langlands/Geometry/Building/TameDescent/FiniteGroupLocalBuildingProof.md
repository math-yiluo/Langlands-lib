# The finite-group fixed-point theorem over a local field: proof

`Langlands.Geometry.Building.finiteGroupLocalBuilding` proves
`Langlands.Geometry.Building.FiniteGroupLocalBuildingStatement.{u}` without
premises, at an arbitrary universe `u`. The statement and its relation to the
source are explained in `FiniteGroupBuilding.md`. In brief, let `𝔅` be a
valid KP building assignment whose building data satisfy unramified descent.
Let \(k\) be a nonarchimedean local field and \(H\) a connected reductive
group over \(k\). Let a finite group \(\Theta\), of order prime to the residue
characteristic, act on \(H\) by \(\theta\), and let \(c : C \to H\) represent
the fixed points \(H^\Theta\). Let \(G\) be a connected reductive group with an
open immersion \(j : G \to C\), such that after base change to
\(K = k^{\mathrm{ur}}\) every split central torus of \(G_K\) stays central in
\(H_K\). Then for every action \(\rho\) of \(\Theta\) on the reduced building
\(B(H)\) by building isomorphisms equivariant along \(\theta(t)\), there is a
map \(\iota : B(G) \to B(H)\) that satisfies
`KPBuildingAssignment.IsFixedPointEmbedding`. Thus \(\iota\) is injective and
equivariant along \(G(k) \to H(k)\). Its image is the set of
\(\Theta\)-fixed points. On each translated apartment it is affine, with
linear part induced by the map of chart tori on real cocharacters.

The statement takes the reductivity of \(G\) and the condition on split
central tori as hypotheses. It does not prove that the identity component of
\(H^\Theta\) is reductive.

## The proof

The theorem is the single term

```
finiteGroupLocalBuildingReduction finiteGroupBuilding thetaUnramifiedDescent
  fixedPointApartmentDescent
```

It applies `finiteGroupLocalBuildingReduction :
FiniteGroupLocalBuildingReductionStatement.{u}` (module
`TameDescent.FiniteGroupLocalBuildingReduction`) to three proved premises.

1. `finiteGroupBuilding : FiniteGroupBuildingStatement.{u}` (module
   `TameDescent.FiniteGroupBuildingProof`) is the fixed-point theorem over
   \(K\). It provides an injective equivariant map with image the fixed
   points and affine apartment charts. It also states uniqueness among such
   maps.
2. `thetaUnramifiedDescent : ThetaUnramifiedDescentStatement.{u}` (module
   `TameDescent.ThetaUnramifiedDescentProof`) extends the action \(\rho\) to an
   action of \(\Theta\) on the building of \(H_K\) by chart isomorphisms
   along the base change of \(\theta\). The extended action commutes with
   the Galois action of unramified descent, and the descent embedding
   intertwines it with \(\rho\).
3. `fixedPointApartmentDescent : FixedPointApartmentDescentStatement.{u}`
   (module `TameDescent.FixedPointApartmentDescent`) passes from the
   apartment formula of a lift to \(K\) to the apartment formula over \(k\).
   It gives an affine map from each translated apartment of \(G\) into a
   translated apartment of \(H\). The target chart torus contains the image
   of the source chart torus, and the linear part is the induced map on real
   cocharacters modulo root annihilators.

Within the reduction, the unramified descent data of \(G\) and \(H\) supply
building data over \(K\) with Galois actions and descent embeddings. Base
change preserves the fixed-point representation and the open immersion. The
second premise extends the action of \(\Theta\), and the first gives the map
\(\iota_K\) between the upper buildings. Conjugating \(\iota_K\) by a Galois
automorphism yields another map with the defining properties, so the
uniqueness of `MaximalUnramified.IsFixedPointEmbedding.eq_of_affineCharts`
makes \(\iota_K\) Galois equivariant. It therefore restricts to the
Galois-fixed loci, which the descent embeddings identify with \(B(G)\) and
\(B(H)\). This restriction is injective, and `exists_fixedLocusLift` shows
that its image is the \(\Theta\)-fixed locus of \(B(H)\). Naturality of scalar
extension on rational points makes it equivariant along \(G(k) \to H(k)\).
The third premise supplies the apartment clause.

## Sources

The fixed-locus restriction and the descent of the apartment formula follow
Gopal Prasad and Jiu-Kang Yu, *On finite group actions on reductive groups and
buildings*, Invent. Math. 147 (2002), Theorem 1.9 and §1.9.3, printed
pp. 555–557 (`prasad-yu-2002-finite-group-actions`). The theorem over the
maximal unramified extension is Kaletha–Prasad, *Bruhat–Tits Theory: A New
Approach* (2023), Theorem 12.7.1
(`kaletha-prasad-2023-bruhat-tits-new-approach`). The unramified descent
clauses are its Axiom 4.1.27. Both are read with the authors' *Corrections
and additions*, version of 1 November 2024 (`kaletha-prasad-2024-corrections`).
The Markdown pages of the modules above give detailed citations for each step.
