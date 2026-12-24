# The split rank bound of the geometric model from the residual rank comparison

The module `Langlands.Endoscopy.Weighted.FacetGeometricSplitRank` reduces
`GeometricSplitRankStatement` of `FacetGeometricSplit` to a comparison of split
ranks that does not mention the invariant directions,
`GeometricResidualSplitRankStatement`. It states this comparison and does not
prove it. It proves that a maximal split torus of the chart group inside the
chart torus bounds the split rank of the chart group by the rank of the
invariant directions (`Chart.splitRank_le_finrank_invariantDirections`), and
that the two together give `GeometricSplitRankStatement`
(`geometricSplitRank_of_residual`).

## The residual rank comparison

`GeometricResidualSplitRankStatement` has the one-chart hypotheses of
`GeometricSplitRankStatement` without the hypothesis on a maximal split torus:
a based datum `D`, sets of indices `W` and `R`, a finite field `k` that is the
residue field of a nonarchimedean local field `F` with tame frame and grading, a
chart `C : Chart R P`, words `w : Words W`, a transport `t : Transport R k` and a
toral point `v`, with `WaldspurgerGood N (ringChar k)`,
`Module.finrank ℤ D.X ≤ N`, `C.NormalizedBy w`, `C.Realizes t`,
`t.Position v`, and root values `v (D.datum.root a)` whose denominators are prime
to the residue characteristic. For every standard geometric grading
`Γ : GeometricGrading t v w` and every grading `L : M.Grading` of a residual
group with `L.Descends Γ` it asserts

`splitRank (identityComponent L.C) ≤ splitRank C.G`,

the split rank over `k` of the identity component of the fixed group on the
left and the split rank over `F` of the chart group on the right.

### Mathematical origin

The proposition is a derived intermediate comparison; its use is the
implication `geometricSplitRank_of_residual` proved below. Its expected proof
combines three inputs from Bruhat–Tits theory. This module outlines their use
and leaves the residual comparison unproved.

*The point.* The premise `t.Position v` imposes the fixed apartment equations
of the tame Galois action, on the apartment of the chart torus over a tame
splitting field, only on the values of `v` at the roots (`FacetChart`). These
values determine the image of `v` in the reduced apartment and leave the
coordinates of `v` in the central directions free, so the equations force only
this image to be fixed, not `v` itself. For example, the norm-one torus of a
ramified quadratic extension has no roots, so the equations are empty, while the
nontrivial Galois element acts by negation on its extended apartment, a line;
there every `v` qualifies, and the reduced building is a single point. Since
the Galois action is affine and compatible with the projection to the reduced
apartment, the average of the finite Galois orbit of `v` is a fixed point with
the same image, hence with the same root values. Tame descent of buildings
(Prasad and Yu, *On finite group actions on reductive groups and buildings*,
Invent. Math. 147 (2002), Theorem 1.9, applied to tame inertia over the maximal
unramified extension of `F`, a finite group of order prime to the residue
characteristic), followed by unramified descent, makes this image a point of
the reduced building of `C.G` over `F`. The parahoric group scheme depends only
on this image.

*The group.* Waldspurger (*Endoscopie et changement de caractéristique*) works
with points of his fixed `p`-integral apartment (`V^I_(p)`, `V^d_(p)`): §2.2
forms the possibly disconnected fixed group of `θ` in the split group, §2.6
transfers the twisted rational structure to it, and Lemma 2.7.1 identifies the
largest reductive quotient of the special fibre of his fixer model with that
group. The Lean statement is broader: it tests denominators only on the root
values of `v`, and it quantifies over every standard geometric grading `Γ`
rather than Waldspurger's construction. So the geometric input the comparison
needs is, for each such `Γ`, an identification of the identity component of
`Γ.C` over `k̄` with the reductive quotient of the special fibre of the
parahoric group scheme of `C.G` at the image of `v` over the maximal unramified
extension, intertwining the twisted Frobenius `φ ∘ Frob` with the Frobenius of
the unramified descent. The cited identification does not supply this for an
arbitrary standard `Γ`. Given such an identification, `L.Descends Γ` transports
it to `L.C`: it identifies `L.C` over `k̄` with `Γ.C`, compatibly with the
inclusions into the ambient groups, and the Frobenius of `L.G` with the twisted
Frobenius (`FacetGeometricGrading`). The identity component of `L.C` then
becomes the maximal reductive quotient over `k` of the connected special fibre
of the parahoric group scheme at this point.

*The rank.* Choose a maximal split torus of `C.G` whose apartment contains the
image of `v`; this choice uses the point only and is independent of the chart
torus. By Bruhat and Tits, *Groupes réductifs sur un corps local II*, Publ.
Math. IHÉS 60 (1984), Corollaire 5.1.11, p. 150, its canonical image is a
maximal split torus of the connected special fibre of the parahoric group
scheme. Since `k` is perfect, the unipotent radical of the connected special
fibre is split, and a maximal split torus maps isomorphically onto a maximal
split torus of the reductive quotient. So the split rank of the identity
component of `L.C` equals the split rank of `C.G`; the statement asks for the
inequality only.

Unlike `GeometricSplitRankStatement`, the comparison has no hypothesis on a
maximal split torus inside the chart torus. That hypothesis is used only to
bound `splitRank C.G` above by the rank of the invariant directions, by
`Chart.splitRank_le_finrank_invariantDirections`.

## The invariant directions of a special torus

In the section `SpecialTorus`, `a : T ⟶ C.G` is a maximal split torus over `F`
whose geometric points lie in the embedded chart torus, as in the module
`FacetSplitTorusFactor`, which provides the restriction of the chart characters
`Chart.restrict : D.X →ₗ[ℤ] characterLattice T`.

- `Chart.restrictPairing` is the integral linear map from the cocharacters of `T`
  to `D.X →ₗ[ℤ] ℤ` sending `ν` to `χ ↦ ⟨restrict χ, ν⟩`
  (`restrictPairing_apply`).
- `Chart.restrictPairing_injective`: this map is injective. Let `ν` pair to zero
  with every restricted character. By `latticePairing_baseChange` and
  `Chart.baseChange_restrict`, the base change `ν_K` of `ν` to the separable
  closure `K`, followed by the factorization `Chart.torusFactor` through the
  pinned torus, pairs to zero with every character `C.L.weight χ` of the pinned
  torus. These are all its characters, since `C.L.weight` is an isomorphism, and
  the pinned torus is split, so this cocharacter is zero
  (`IsSplitTorus.cocharacter_eq_zero`). Composing with the chart torus inclusion
  gives `ν_K ≫ (a)_K = 0` (`Chart.torusFactorHom_comp`). The base change of the
  closed immersion `a` is a monomorphism of schemes, so `ν_K = 0`, and base change
  is injective on the cocharacters of the split torus `T`
  (`IsSplitTorus.cocharacterLattice_baseChange_bijective`), so `ν = 0`.

## Proof of the rank bound

`Chart.splitRank_le_finrank_invariantDirections` assumes `C.Realizes t` and a
maximal split torus `s : S ⟶ C.G` with affine structure map whose geometric
points are of the form `C.point a`, the last hypothesis of
`GeometricSplitRankStatement`. It proves
`splitRank C.G ≤ Module.finrank ℤ t.invariantDirections`.

Write `S ≅ splitTorus F I`. Since `C.G` is connected reductive, the split rank of
`C.G` is `Nat.card I` (the rank clause of `maximalSplitTorusConjugacy`). Every
cocharacter `ν` of `S` gives the cocharacter `ν ≫ s` of `C.G` in the chart
apartment with pairing `restrictPairing ν` (`Chart.inApartment_restrict`), and
`Chart.InApartment.weight_transport` makes this pairing invariant under every
`t.weight τ`. So `restrictPairing` takes values in `t.invariantDirections` and
gives an injective integral linear map from the cocharacters of `S` to it. The
cocharacter lattice of `S` is `I → ℤ` (`cocharacterLattice.congr` and
`splitTorus.cocharacterLatticeEquiv`), of rank `Nat.card I`, and
`LinearMap.finrank_le_finrank_of_injective` gives the bound.

## Proof of the reduction

`geometricSplitRank_of_residual` proves `GeometricSplitRankStatement` from
`GeometricResidualSplitRankStatement` at the same universe levels. Under the
hypotheses of `GeometricSplitRankStatement`, the comparison bounds the split
rank of the identity component of `L.C` by the split rank of `C.G`, and
`Chart.splitRank_le_finrank_invariantDirections`, applied to the realization
and to the maximal split torus inside the chart torus, bounds the latter by
`Module.finrank ℤ t.invariantDirections`.
