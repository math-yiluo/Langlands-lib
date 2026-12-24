# Maximal tori of a smooth affine group on rational points

The module `Langlands.GroupScheme.Absolute.MaximalTorusPointsStatement`
states four propositions about the group `G(k)` of rational points of a
smooth affine group scheme `G` over an algebraically closed field `k`, its
identity component and its maximal tori. They are the facts about
algebraic groups over an algebraically closed field used in J.-P. Serre,
*Galois cohomology*, Springer 1997, III §4.3, proof of Theorem 4 (printed
p. 145; the theorem of Borel–Serre).

## Setting and notation

All four are `Prop`-valued definitions in namespace `Langlands.GroupScheme`,
at a universe `u`, quantified over a field `k : Type u` with `IsAlgClosed k`.

* `G : GroupScheme (Spec (CommRingCat.of k))` with `[Smooth G.X.hom]` and
  `[IsAffineHom G.X.hom]`; `G(k)` is the group
  `Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X`.
* `G⁰(k)` is the subgroup
  `(SubgroupFunctor.range (identityComponentι G)).carrier (Over.mk (𝟙 _))`
  of `G(k)`: the rational points of `G` that factor through the identity
  component.
* A maximal torus is `j : S.toGrp ⟶ G` with
  `S : CommGroupScheme (Spec (CommRingCat.of k))` and `IsMaximalTorus j`; its
  group of rational points `T ⊆ G(k)` is
  `(SubgroupFunctor.range j).carrier (Over.mk (𝟙 _))`, the image of `S(k)`
  under `j`.

## Statements

* `MaximalTorusPointsConjugacyStatement`: for maximal tori `j`, `j'` with
  rational points `T`, `T'`, one has `T ≤ G⁰(k)`, and there is `g ∈ G⁰(k)`
  with `x ∈ T' ↔ g x g⁻¹ ∈ T` for every `x ∈ G(k)`, that is `T' = g⁻¹ T g`.
* `CartanPointsDecompositionStatement` (with `[CharZero k]`): for a maximal
  torus `j` with rational points `T`, there is a subgroup `U` of `G(k)` such
  that
  * every `v ∈ U` lies in `G⁰(k)` and commutes with every `t ∈ T`;
  * every `x ∈ G⁰(k)` commuting with all of `T` is `x = t v` with `t ∈ T`,
    `v ∈ U`;
  * `T ∩ U = 1`;
  * `U` is nilpotent (`Group.IsNilpotent U`);
  * `v ↦ vⁿ` is a bijection of `U` for every natural `n ≠ 0`.
* `TorusWeylPointsFiniteStatement`: for a maximal torus `j` with rational
  points `T`, the quotient of the normalizer `N_{G(k)}(T)` by the
  centralizer `C_{G(k)}(T)` (as `subgroupOf` the normalizer) is finite.
* `TorusRationalPointsDivisibleStatement`: for a commutative group scheme `S`
  over `k` with `IsTorus S.toGrp` and every natural `n ≠ 0`, the map
  `s ↦ sⁿ` of `S(k)` is surjective and the set of `s ∈ S(k)` with `sⁿ = 1` is
  finite.

The module states the propositions and does not prove them.

## Mathematical origin

Source pages are those of James S. Milne, *Algebraic Groups*, Cambridge
University Press 2017 (printed page = PDF page − 16), and of B. Conrad,
*Reductive group schemes* (SGA3 summer school notes, 2014).

* Conjugacy. A maximal torus of `G` is connected, so it lies in `G⁰`, and is
  a maximal torus of the connected group variety `G⁰`. Milne, Theorem 17.10
  (printed p. 354): any two maximal tori in a connected group variety over an
  algebraically closed field are conjugate by an element of `G⁰(k)`. Taking
  rational points gives `T' = g⁻¹ T g`.
* Cartan decomposition. The centralizer `C = C_{G⁰}(S)` of a maximal torus
  `S` is a Cartan subgroup of `G⁰`, smooth, connected and nilpotent (Milne,
  Proposition 17.44, printed pp. 364–365). Over the perfect field `k`,
  `C = C_u × S` (Milne, Corollary 17.39(c), printed p. 364, and
  Corollary 16.48, printed p. 341), with `C_u` a connected unipotent group
  variety. Take `U = C_u(k)`. Since `S` is reduced and `k` algebraically
  closed, `T = S(k)` is dense in `S`, so an element of `G⁰(k)` commuting with
  `T` lies in `C(k) = T × U`. A unipotent group is nilpotent, and in
  characteristic `0`, `v ↦ vⁿ` is bijective on `U` for `n ≠ 0` (Milne,
  Lemma 15.2, printed p. 303). This is the decomposition in Serre's step
  (ii).
* Finiteness of the Weyl group. For a smooth affine group and a torus `S`,
  the quotient `W = N_G(S)/C_G(S)` exists as a separated étale group scheme
  of finite presentation (Conrad, Theorem 2.3.1, p. 67, with
  Proposition 2.1.2, p. 56, and Lemma 2.2.4, pp. 64–65; page numbers of these
  notes are those of the PDF); over the field `k` it is therefore finite, and
  `W(k)` is a finite group. By density of `T` in `S`, the normalizer and
  centralizer of `T` in `G(k)` are the rational points of `N_G(S)` and
  `C_G(S)`, so the quotient on rational points injects into `W(k)`.
* Divisibility. A torus over an algebraically closed field is split (Milne,
  Definition 12.14, printed p. 236), so `S(k) ≅ (kˣ)ʳ`. The group `kˣ` is
  divisible because `k` is algebraically closed, and has at most `n`
  elements with `xⁿ = 1`.

Serre's proof uses these facts in the form in which
`Langlands.Endoscopy.LocalDuality.TorusPointsStructureSplitStatement`
combines them: there `k` is the separable closure `K` of a field of
characteristic `0`, and the group is the base change of an affine group of
finite type, which is smooth by Cartier's theorem.
