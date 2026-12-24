# The split clause of the geometric model from an invariant torus and a rank bound

This module splits the split clause `GeometricSplitStatement` of
`FacetTameDescentModel` (the statement `TameSplitStatement geometricModel`
of `FacetTameDescent`) into two statements, which it states and does not
prove, and proves that the two together give `GeometricSplitStatement`.

## Invariant directions

`Transport.invariantDirections t` is the submodule of integral directions
`ℓ : D.X →ₗ[ℤ] ℤ` with `ℓ (t.weight τ χ) = ℓ χ` for every tame operator `τ`
and every character `χ`. These are exactly the directions that
`Grading.Split` (module `FacetAdapted`) attaches to the cocharacters of a
maximal split torus. When `t.weight` is the action of the tame Galois group
on the characters of the torus of a chart, they are the cocharacters of the
maximal split subtorus of that torus, so their rank
`Module.finrank ℤ t.invariantDirections` is its split rank.

## The two statements

`GeometricInvariantTorusStatement` is chart-free. Let `Γ` be a standard
geometric grading (`GeometricGrading.Standard`) and `L` a residual grading
with `L.Descends Γ`. The statement asks for a split subtorus
`s : S ⟶ identityComponent L.C` over the residue field `k` with
`S ≅ splitTorus k I` and `Nat.card I = Module.finrank ℤ t.invariantDirections`,
such that every cocharacter `ν` of `S` has the weight subspaces of
`Grading.Split` for some invariant direction. This is the clause of
`Grading.Split` with maximality left out. Mathematically, `S` is the subtorus of
the split torus of `Γ.S` whose cocharacters are the invariant directions.
Under the identification `Γ.S.L.weight` of characters, `Γ.θ` acts on the
torus through `t.weight τ` for a tame operator `τ` with trivial Galois part
(`GeometricGrading.InertiaTorus`), so this subtorus lies in the fixed group
`Γ.C`. The twisted Frobenius acts on it through
`t.weight (frobeniusOperator k)` (`GeometricGrading.FrobeniusTorus`), which
fixes its cocharacters. The subtorus therefore descends along `L.Descends Γ`
to a split torus over `k` in the identity component of `L.C`. A cocharacter of
this subtorus with direction `ℓ` acts on the root coordinate of the root `a`
with weight `ℓ (root a)` and trivially on the toral coordinate. This gives the
weight-two and weight-at-least-three subspaces `t.weightTwo` and `t.higher`.

`GeometricSplitRankStatement` keeps all hypotheses of `TameSplitStatement`:
tame root values at the position, a chart normalized by the words and
realizing the transport, and a maximal split torus of the chart group whose
geometric points lie in the torus of the chart. Under these hypotheses it
asserts, for every grading `L` descending a standard geometric grading,
`splitRank (identityComponent L.C) ≤ Module.finrank ℤ t.invariantDirections`.
This is Bruhat–Tits theory. Let `S` be a maximal split torus of the group
over the local field, `A` the apartment of a maximal split torus over the
maximal unramified extension that contains `S`, and `F` a facet of `A`
invariant under the Galois group of that extension. Then the image of the
special fibre of the integral model of `S` in the reductive quotient of the
parahoric group scheme of `F` is a maximal split torus of that quotient
(Bruhat–Tits, *Groupes réductifs sur un corps local II*, Publ. Math. IHÉS 60
(1984), Corollaire 5.1.11, p. 150; Proposition 4.6.4 (i), p. 125, in the
quasi-split case). So
the split rank of the reductive quotient is the split rank of the group over
the local field, the rank of the invariant directions of a chart whose torus
contains `S`. Mathematically the hypothesis on the chart cannot be dropped:
an unramified elliptic torus of `GL₂` has invariant directions of rank one,
while the reductive quotient at the hyperspecial vertex it fixes is `GL₂` over
`k`, of split rank two.

## Proofs

`isMaximalSplitTorus_of_splitRank_le` shows that a split subtorus
`s : S ⟶ G` with `S ≅ splitTorus k I` and `splitRank G ≤ Nat.card I` is a
maximal split torus. Let `f ≫ i' = s` be a factorization through a split
subtorus `i'` with `T' ≅ splitTorus k J`. Transported to the split tori, `f`
becomes `g : splitTorus k I ⟶ splitTorus k J`. Here `g ≫ (e'⁻¹ ≫ i')` is the
closed immersion `e⁻¹ ≫ s`, so `g` is a monomorphism and
`Nat.card I ≤ Nat.card J` (`splitTorus.card_le_card_of_mono`). The closed split
torus `i'` gives `Nat.card J ≤ splitRank G ≤ Nat.card I`
(`IsSplitSubtorus.card_le_splitRank`). So the cardinalities agree, `g` is an
isomorphism (`splitTorus.isIso_of_mono_of_card_eq`), and so is
`f = e ≫ g ≫ e'⁻¹`.

`geometricSplit_of_pieces` proves `GeometricSplitStatement` from the two
statements. The model condition `geometricModel` provides a standard
geometric grading `Γ` with `L.Descends Γ`. The first statement gives the
split subtorus with its weight clause, and the second bounds the split rank
by the cardinality of its index type. The previous lemma makes the subtorus
maximal, which is `Grading.Split L`.
