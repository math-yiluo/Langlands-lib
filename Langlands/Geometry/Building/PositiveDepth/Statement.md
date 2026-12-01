# The positive-depth consumer for parahoric-building data

Module `Langlands.Geometry.Building.PositiveDepth.Statement`, at an arbitrary universe `u`. It
states three propositions and proves none of them.

## Scope

`PositiveDepthConsumerStatement` quantifies over every nonarchimedean local field `F` of either
characteristic, every affine group `G` over `F`, every `P : ParahoricBuildingData G` satisfying
the apartment axioms `P.SatisfiesApartmentAxioms`, and every point `x` of the apartment of `P`.
`P` contains a proof that `G` is connected reductive. Such data exist for every connected
reductive `G`: `valuationApartmentAxiomsExistence` gives valuation-building data satisfying the
apartment axioms, and `ParahoricBuildingData.exists_toValuationBuildingData_eq`
(`RootValuationBuildingConstructionReduction`) extends them to parahoric-building data with the
same valuation-building data, hence the same axioms. No split, quasi-split, tame or residue
characteristic hypothesis is made. All depths are strictly positive; the depth-zero quotient
`P_x/P_{x,0+}` is the subject of `DepthZeroConsumerStatement` and does not appear here.

The objects are those of [`Definitions`](Definitions.md): `P_{x,r}` (`positiveDepthGroup`),
`P_{x,r+}` (`positiveDepthGroupPlus`), `𝔤_{x,r}` (`positiveDepthLie`), `𝔤_{x,r+}`
(`positiveDepthLiePlus`), the abelian groups `𝔤_{x,r}/𝔤_{x,s}` (`positiveDepthLieQuotient`) and
`𝔤_{x,r}/𝔤_{x,r+}` (`positiveDepthGradedLie`), and `L = positiveDepthLieData hZ hU hP`, the
`LieFiltrationData` of KP 13.3.3 with its dual lattices and residue pairing. The lattices are
built from models chosen from the model statements of `KPMoyPrasadModelStatements`, which are
the explicit premises `hG : MoyPrasadModelStatement`, `hZ : CentralizerModelStatement` and
`hU : AffineRootGroupModelStatement`. Characters are complex: additive characters are
`AddChar _ ℂ`, group characters are homomorphisms to `ℂˣ`, and `HarishChandraSchwartz.characterAnnihilator N` is the
group of characters trivial on `N`.

`MoyPrasadAlternative F G r s` is the disjunction of KP's three conditions of §13.5 (printed
p. 474, PDF p. 505) for `0 < r ≤ s`: (1) the maximally split maximal torus of `G_K` is weakly
induced and `s ≤ 2r`; (2) `r = r₀ + n` with `0 ≤ r₀ < 1`, `n` a positive integer, and
`s ≤ r₀ + 2n`; (3) `s ≤ 2r ≤ r + 1`.

## The consumer statement

For all such `F`, `G`, `hG`, `hZ`, `hU`, `P`, `hP` and `x`:

**(a) Finite abelian quotients and (c) character transport.** For `0 < r ≤ s` with
`MoyPrasadAlternative F G r s`, writing `N` for `P_{x,s} ∩ P_{x,r}` as a subgroup of `P_{x,r}`
(`subgroupOf`):

- `N` is normal in `P_{x,r}`, and `P_{x,r}/P_{x,s}` is commutative;
- `P_{x,r}/P_{x,s}` and `𝔤_{x,r}/𝔤_{x,s}` are finite and have the same cardinality;
- there is a surjective homomorphism `φ : P_{x,r} → 𝔤_{x,r}/𝔤_{x,s}` with kernel `N`, as in KP
  Theorem 13.5.1 (1) (printed p. 474), and an isomorphism `e : P_{x,r}/P_{x,s} ≃ 𝔤_{x,r}/𝔤_{x,s}`
  with `e(gN) = φ(g)`;
- there is a group isomorphism `T` from the additive characters of `𝔤_{x,r}/𝔤_{x,s}` onto the
  characters `P_{x,r} → ℂˣ` trivial on `P_{x,s}`, with `T(ψ)(g) = ψ(φ(g))`: `T` is `ψ ↦ ψ ∘ φ`.

**(b) Graded quotients and (d) dual description.** `L` is periodic (`L.IsPeriodic`, the identity
`𝔤_{x,r+1} = 𝔪 𝔤_{x,r}` of KP 13.3.1 for the lattices of `L`), and for every `r > 0`, writing `N`
for `P_{x,r+} ∩ P_{x,r}` in `P_{x,r}`:

- `N` is normal in `P_{x,r}`; there is a surjective homomorphism
  `φ_r : P_{x,r} → 𝔤_{x,r}/𝔤_{x,r+}` with kernel `N`, and an isomorphism
  `P_{x,r}/P_{x,r+} ≃ 𝔤_{x,r}/𝔤_{x,r+}` sending `gN` to `φ_r(g)` (the identification of the opening
  of KP §13.6, printed p. 478, PDF p. 509);
- `𝔤_{x,r}/𝔤_{x,r+}` is a finite-dimensional `𝔣`-vector space: for some `n` there is an additive
  isomorphism `E` with `𝔣ⁿ` such that `E(class of aX) = ā · E(class of X)` for `a ∈ 𝒪` and
  `X ∈ 𝔤_{x,r}`, where `ā` is the residue of `a`;
- `𝔤_{x,r}` is the real-depth lattice `L.lieFiltrationReal x (-(-r))` of `L` (KP 13.3.3 together
  with the real extension of KP 13.3.1), and there is an additive isomorphism
  `κ : 𝔤_{x,r}/𝔤_{x,r+} ≃ L.gradedLie x (-(-r))` sending the class of `X` to the class of the same
  vector `X`. The index is written `-(-r)` because the residue pairing
  `L.gradedLieDualPairing hL x (-r)` pairs `𝔤*_{x,-r}` with `L.gradedLie x (-(-r))`;
- for every nontrivial additive character `ψ : 𝔣 → ℂˣ` (`ψ ≠ 1`) there is a bijection `e` from
  `𝔤*_{x,-r}/𝔤*_{x,(-r)+}` (`L.dualGradedLie x (-r)`) onto the characters of `P_{x,r}` trivial on
  `P_{x,r+}` such that, for `Y ∈ 𝔤*_{x,-r}` (`L.dualLieFiltration x (-r)`) with class
  `L.dualGradedLieProjection x (-r) Y` and `g ∈ P_{x,r}`,
  `e(class of Y)(g) = ψ(⟨Y, κ(φ_r(g))⟩)`, where `⟨ , ⟩ = L.gradedLieDualPairing hL x (-r)` is the
  Library's residue pairing.

The last item is the dual description `Y ↦ (g ↦ ψ⟨Y, φ_r(g)⟩)` of the characters of
`P_{x,r}/P_{x,r+}`. Its injectivity on `𝔤*_{x,-r}/𝔤*_{x,(-r)+}` uses the left continuity of the
filtration at `r`: the kernel of `Y ↦ ⟨Y, ·⟩` on `𝔤*_{x,-r}` is `{Y | Y(𝔤_{x,r}) ⊆ 𝔪}`
(`gradedLieDualPairing_eq_zero_iff_forall`), which is `𝔤*_{x,(-r)+}` when the filtration is
left-continuous at `r` (`ker_gradedLieDualPairing`).

## Left continuity

`MoyPrasadLieLeftContinuityStatement` states that for `P` satisfying the apartment axioms, every
order input `h`, every point `x` and every `r > 0`, there is `s < r` such that
`P.moyPrasadLie hG hP h x u = P.moyPrasadLie hG hP h x r` for all `s < u ≤ r`. Equivalently the
filtration `r ↦ 𝔤_{x,r}` satisfies `𝔤_{x,r} = ⋂_{u<r} 𝔤_{x,u}` and its jumps do not accumulate at
`r` from the left. The replacement of KP §1.6 in the corrections of 1 November 2024
(corrections PDF pp. 21–23) calls a filtration totally discontinuous when
`X_r = {x | φ(x) ≥ r}` for `φ(x) = sup {r | x ∈ X_r}` (Definition 1.6.3, Fact 1.6.5), and
restricts the book to totally discontinuous filtrations with a discrete set of jumps; for such a
filtration this left constancy holds at every `r`. For the constructed lattices it follows from
the construction: the lattices `Lie(𝒢_{x,u})` are determined by the groups `G(K)_{x,u}` of the
chosen apartment lift (`IntegralModel.lieLattice_eq_of_unramified`), which are generated by the
minimal congruent torus terms (KP Definition B.10.8, with closed valuation cutoffs over the
finitely many intermediate fields of a splitting field and congruence subgroups at integral
depths) and finitely many root groups with closed cutoffs.

## The reduction statement

`PositiveDepthConsumerReductionStatement` is the implication

`MinimalCongruentMoyPrasadIsomorphismStatement → MoyPrasadLieSpanStatement →
MoyPrasadLiePeriodicStatement → MoyPrasadLieLeftContinuityStatement →
PositiveDepthConsumerStatement`.

Its premises:

- `MinimalCongruentMoyPrasadIsomorphismStatement` (`KPMinimalCongruentMoyPrasadIsomorphism`):
  KP Theorem 13.5.1 (1) for `P_{x,r}` and `𝔤_{x,r}` under each alternative, the source of `φ`;
- `MoyPrasadLieSpanStatement` (`KPMoyPrasadLieLatticeStatements`): KP 13.3.3,
  `𝔤_{x,r} = L.lieFiltration x r`, which relates `𝔤_{x,r}` to the lattices of `L` used by the
  pairing;
- `MoyPrasadLiePeriodicStatement` (`KPMoyPrasadLieLatticeStatements`): KP 13.3.1,
  `𝔤_{x,r+1} = 𝔪 𝔤_{x,r}` and `L.IsPeriodic`, which make `𝔤_{x,r}/𝔤_{x,r+}` an `𝔣`-vector space
  and give the residue pairing;
- `MoyPrasadLieLeftContinuityStatement` (this module), which identifies `𝔤*_{x,(-r)+}` with the
  kernel of the pairing.

The other inputs of the consumer are Library theorems: the order theorems used in the
definitions, the openness of the minimal congruent centralizer filtration
(`minimalCongruentCentralizerOpen`) with the openness and compactness of the Moy–Prasad groups
(`CentralizerFiltration.isOpen_moyPrasad`, `CentralizerFiltration.isCompact_moyPrasad`), which give
finiteness of `P_{x,r}/P_{x,s}` and discreteness of the jumps of `P_{x,·}`, the lattice property
`moyPrasadLie_isLattice`, and the residue pairing results of `KPLieGradedPairing` and
`KPLieGradedResidue`.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), registered as
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`:

- §13.3.1–13.3.4, printed pp. 470–471 (PDF pp. 501–502): the lattices `𝔤_{x,r}`, their extension
  to real `r` by `𝔤_{x,r+n} = 𝔪ⁿ 𝔤_{x,r}`, `𝔤_{x,r+} = ⋃_{s>r} 𝔤_{x,s}`, the dual lattices
  `𝔤*_{x,r} = {X | X(𝔤_{x,(-r)+}) ⊆ 𝔪}`, and the description of KP 13.3.3;
- §13.5, Theorem 13.5.1 and its conditions (1)–(3), printed pp. 474–476 (PDF pp. 505–507);
- the opening of §13.6, printed p. 478 (PDF p. 509): "Theorem 13.5.1 identifies `P_{x,r}/P_{x,r+}`
  with the `𝔣`-vector space `𝔤_{x,r}/𝔤_{x,r+}`";
- Definition B.10.8, printed p. 690 (PDF p. 721), for the minimal congruent filtration.

Corrections and additions of 1 November 2024 (`kaletha-prasad-2024-corrections`, SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`): PDF pp. 21–23 replace §1.6,
keep `X_{r+} = ⋃_{s>r} X_s` and introduce totally discontinuous filtrations; PDF p. 50 clarifies
Definition B.10.8; the Chapter 13 entries on PDF p. 49 do not concern §13.3 or Theorem 13.5.1.

Item (b) is derived from Theorem 13.5.1 (1): every `r > 0` satisfies condition (3) for
`r < s ≤ 2r` when `r ≤ 1` and condition (2) for `r < s ≤ r₀ + 2n` when `r = r₀ + n > 1`, and the
jumps of both filtrations are discrete, so `P_{x,r+} = P_{x,s}` and `𝔤_{x,r+} = 𝔤_{x,s}` for some
such `s`. Items (c) and (d) are the standard consequences for characters (Moy–Prasad), stated
with the Library's dual lattices and residue pairing.
