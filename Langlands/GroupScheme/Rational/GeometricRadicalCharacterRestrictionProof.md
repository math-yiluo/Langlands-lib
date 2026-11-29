# Proof of full-rank geometric character restriction

`geometricRadicalCharacterRestriction` proves
`GeometricRadicalCharacterRestrictionStatement`. Let \(G\) be a connected
reductive group over a field \(k\) and let \(r:R\to G\) be its solvable radical,
where \(r_{\bar k}\) is still the solvable radical of \(G_{\bar k}\). Write
\(b\) for `toAlgebraicClosure k` and \(\bar r=r_{\bar k}\) for the base change
of \(r\) along \(b\). The statement is the pair of lattice inclusions after the
abelianization formula in Renard, *Représentations des groupes réductifs
p-adiques* (French edition dated 9 July 2026), V.2.2, printed p. 105
(PDF p. 111). The Lean proof follows the route below.

## Rational characters into geometric characters

The algebra map \(k\to\bar k\) is faithfully flat, so the morphism of spectra
is flat and surjective. `GaloisCocharacterDescent.faithful_algebraPullback`
turns this into faithfulness of the pullback functor on schemes over
\(\operatorname{Spec} k\). Given that instance,
`rationalCharacters.baseChange_injective` proves that the base-change map
\(X^*(G)_k\to X^*(G_{\bar k})\) is injective. This is the first clause.

## The geometric radical is a split component

1. `reductiveRadicalCenter` shows that \(R\) is a torus and that \(r\) is
   central.
2. `IsTorus.baseChange` makes \(R_{\bar k}\) a torus. The published theorem
   `torusFiniteGaloisSplitting` (every field torus splits over a finite Galois
   extension), passed to `IsTorus.isSplitTorus_of_finiteGaloisSplitting`, then
   shows that \(R_{\bar k}\) is split, because \(\bar k\) is algebraically
   closed.
3. `IsCentral.baseChange` makes \(\bar r\) central. The closed-subgroup field
   of the solvable radical \(\bar r\) makes \(\bar r\) a closed immersion, so
   \(\bar r\) is a monomorphism. The centrality proof supplies the commutative
   group scheme structure `IsCentral.commGroupScheme` on \(R_{\bar k}\) that
   `IsSplitComponent` needs.
4. So \(\bar r\) is a central split torus. For maximality, let
   \(i':A'\to G_{\bar k}\) be any central split torus and
   \(f:R_{\bar k}\to A'\) a morphism with \(i'\circ f=\bar r\) (in Lean,
   `f ≫ i' = rbar`). A central torus is smooth, connected and
   commutative, so solvable, and its image is normal.
   `ReductiveGeometricSolvableRadical.range_le_of_isSolvableRadical` therefore
   puts the image of \(i'\) inside the image of the radical \(\bar r\). The
   factorization \(\bar r=i'\circ f\) puts the image of \(\bar r\) inside the
   image of \(i'\) (`SubgroupFunctor.range_le_of_factor`). With equal images
   and both maps monomorphisms, `SubgroupFunctor.isIso_factor_of_range_eq`
   makes \(f\) an isomorphism. This proves `IsSplitComponent` for \(\bar r\).

## Restriction to the geometric radical

`IsConnectedReductive.baseChange_toAlgebraicClosure` keeps \(G_{\bar k}\)
connected reductive. The published split-component theorem
`characterRestriction` (`CharacterRestrictionStatement`) over \(\bar k\),
applied to the split component \(\bar r\), shows that the actual restriction
`characterRestrict` \(\bar r\) is injective with finite-index range. These are
the second and third clauses.
