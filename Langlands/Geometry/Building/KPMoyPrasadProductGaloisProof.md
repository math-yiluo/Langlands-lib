# Coefficient equivariance of the product comparison

The theorem `unramifiedMoyPrasadProductGalois` proves
`UnramifiedMoyPrasadProductGaloisStatement` (module
`KPMoyPrasadProductEquivariance`). This is the compatibility of the specified
product Moy–Prasad comparison at a lifted apartment point with the action of
`Aut(K/F)` on coefficients, where `K` is the maximal unramified extension of
the nonarchimedean local field `F`. Let `L` be a lift of an apartment of an
unramified comparison torus whose upstairs centralizer torus (the centralizer
over `K` of the lifted split torus) is weakly induced (`hWeak`), and `x` a
point of the apartment. Let `φ` be the specified product comparison at the
lifted point `L.e x` and depths `0 < r ≤ s ≤ 2r`
(`IsMoyPrasadProductHom`, which depends on `hWeak` through its torus
factor), and `σ ∈ Aut(K/F)`. If `φ` sends `g` to
the class of `X`, then `σ g` and `σ X` are again depth-`r` representatives,
and `φ` sends `σ g` to the class of `σ X`.

## Proof

The base-changed group over `K` is smooth, because the building data of the
lift record that it is connected reductive. The theorem is then
`moyPrasadGalois_of_weaklyInducedGalois` (module
`KPMoyPrasadGaloisRootFormula`) applied to
`minimalCongruentMoyPrasadOfWeaklyInduced_galois`, which proves
`WeaklyInducedMoyPrasadGaloisStatement` (module
`TorusFiltration/WeaklyInducedMoyPrasadGalois`), the coefficient
equivariance of the comparisons for weakly induced tori.

That assembly treats the two kinds of generators of the minimal congruent
Moy–Prasad subgroup separately:

- on the centralizer torus, Galois conjugation commutes with the weakly
  induced torus comparison (`galois_torus_representatives`, module
  `KPMoyPrasadGaloisProduct`, whose transport step is
  `minimalCongruentMoyPrasadOfWeaklyInduced_torusConjugate`, module
  `KPMoyPrasadTorusGalois`);
- on a root block, `σ` maps the root filtration of `a` to that of `σ a`, and
  the block vector coordinates of the specified root comparisons are
  compatible with `σ` (`galois_root_representatives`, module
  `KPMoyPrasadGaloisRoots`, with the representative formula
  `exists_rootCoordinates`);

and `moyPrasadGalois_of_representatives` (module `KPMoyPrasadGaloisProduct`)
combines them through the generation of the depth group by the torus and
root blocks.

In the statement, the comparison's type contains instance proofs that Lean
abstracts as auxiliary constants of the statement. They differ from the
instance proofs in the assembly lemma only as proofs, so the final term is
checked at reducible transparency, where proof irrelevance identifies them
without unfolding the definitions in the type.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`,
proof of Theorem 13.5.1(1) (printed pp. 474–476, PDF pp. 505–507): the
comparison over the maximal unramified extension is built from the torus
factor and the root blocks, and its equivariance under the coefficient
action is used to descend it to `F`. (Part (2) of that theorem concerns
`k`-rational automorphisms of `G`, not coefficients.) For multipliable
roots the specified comparison uses the unitary coordinates of (C.4.1)
rather than the printed congruence step; see the source account of
`KPMoyPrasadGaloisRootFormula`.
