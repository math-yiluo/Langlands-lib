# Assembly of the fixed-point Moy–Prasad comparison

`FixedPointMoyPrasadAssemblyStatement` derives
`FixedPointMoyPrasadStatement` from two general inputs: the sign product
for concave Moy–Prasad groups (`DepthMoyPrasadProductStatement`) and smooth
ambient model existence at finite concave depths
(`UnramifiedConcaveModelExistenceStatement`). In Kaletha and Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), these are the sign product of
Proposition 7.3.12(3)–(5) with Lemma 7.3.16 (printed pp. 250–252, PDF
pp. 281–283) and Theorem 8.5.2 (printed p. 311, PDF p. 342). The conclusion
is Proposition 12.8.5, printed pp. 462–463 (PDF pp. 493–494), with the
hypotheses ordered as in the authors' *Corrections and additions* of
1 November 2024 (PDF p. 48).

## The building comparison is not a premise

The published statement quantifies over an embedding `emb` together with
`MaximalUnramified.IsFixedPointEmbedding BG BH c ρ emb`, and over an affine
map `a` of apartments with the apartment identity
`emb (BG.apartmentMap y) = h • BH.apartmentMap (a y)` for every point `y`
of the lower apartment. In Kaletha–Prasad the building comparison of
Theorem 12.7.1(1) and (3) (printed pp. 458–459, PDF pp. 489–490) supplies
this map and its uniqueness. Here the map and its properties are hypotheses
of the statement. The proof uses three fields of the supplied
`IsFixedPointEmbedding`, together with the supplied apartment identity:

- injectivity (`injective`);
- equivariance along `c` (`equivariant`);
- the fixed-image property (`range_eq`: the image of `emb` is the set of
  points fixed by every `ρ(t)`). Since `emb (BG.apartmentMap y)` lies in the
  image, `range_eq` and the apartment identity show that
  `h • BH.apartmentMap (a y)` is fixed by every `ρ(t)`. The stability step
  uses this at `y = x` (`fixedPointMoyPrasadStability`), and the weighted
  root comparison behind the sign spans uses it at every point
  (`fixedPointWeightedRootStability`).

The field `apartments` is not used. Neither the existence nor the
uniqueness clause of `FiniteGroupBuildingStatement` is needed.

## The proof

Write `P = G(K)_{x,f}` (`depthMoyPrasad`), `V = H(K)_{a(x),F_f}` and
`Y = h V h⁻¹`.

1. **Forward inclusion.** `fixedPointMoyPrasadLe` gives `P ≤ c⁻¹(Y)` from
   injectivity and equivariance of `emb`, the torus square, root
   restriction, concavity and the torus hypothesis read as an inequality.
2. **Reverse inclusion.** A generic cocharacter `ν` of the lower maximal
   split torus (`exists_genericCocharacter`) defines the positive and
   negative root factors. `fixedPointMoyPrasadReverseOfSigns` takes the sign
   product and reduces `c⁻¹(Y) ≤ P` to three preimage inclusions:
   - the middle torus term, whose preimage is the prescribed lower torus
     filtration by the torus hypothesis, rewritten through
     `comap_map_conj`;
   - the filtered sign spans for `ν` and for `-ν`, both given by
     `fixedPointConcaveSignSpan`, which holds for an arbitrary cocharacter
     of the lower torus. For `-ν` the negated composite is normalized by
     `Preadditive.neg_comp`.
3. **Stability.** `fixedPointMoyPrasadStability` shows that `Y` is stable
   under `θ(t)` for every `t ∈ Θ`. Its proof first shows that `V` is stable
   under the conjugated automorphism `Int(h)⁻¹ ∘ θ(t) ∘ Int(h)`: this
   automorphism restricts to the automorphism `u t` of the maximal split
   torus of `H`, which fixes the image of `q`, so the depth function
   `b ↦ f(q ≫ b)` is unchanged; and its building comparison fixes the
   apartment point `a(x)`, because `h • BH.apartmentMap (a x)` is fixed by
   `ρ(t)` (the fixed-image property above). It then transports this to
   stability of `Y = h V h⁻¹` under `θ(t)`. With the two inclusions this
   gives `MaximalUnramified.IsFixedPointDescent`.
4. **Models.** When `f` is finite on `Φ ∪ {0}`, `fixedPointConcaveModel`
   applies the model existence input to the pulled-back concave function
   and uses the descent just proved. This gives
   `MaximalUnramified.HasFixedPointModel`.
