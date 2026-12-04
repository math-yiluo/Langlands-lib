# The canonical composition comparison for normalized level objects

## Composition of normalized pullbacks

Fix a Harris level `U`, composable base maps `c : R ⟶ T` and `b : T ⟶ S`,
compatible structure maps to `Spec F`, and compatible geometric points of
`R`, `T` and `S`, with the finiteness, unit, dual and pair-additivity data that
the normalized pullback functors require. Successive pullback of a normalized
level object `X` over `S` (first along `b`, then along `c`) and direct pullback
along the composite `c ≫ b` use the same compatible orbit after the canonical
comparison of pulled-back abelian schemes. On the aligned pointed
presentations the source orbit is transported along the associativity
equality of the pointing.

`exists_cmLevelGroupoid_compIso` applies the multiplier-one comparison for
actual level data to obtain an isomorphism from the direct pullback of `X` to
the successive pullback in the normalized level groupoid. Its underlying
rational action isomorphism is the inverse of the direct presentation
comparison, then the comparison of the ordinary rational action pullback along
`c ≫ b` with successive ordinary pullback, then the pullback along `c` of the
first presentation comparison, and finally the second presentation comparison.
The private helper `exists_cmLevelIso_of_representatives` builds such an
isomorphism from any rational action isomorphism of the representatives,
multiplier and level-orbit equality.

## Pointed markings

On admissible pointed bases over a field `Ω`, with the pointed normalized
level groupoid at the fixed level `U`, a morphism `f : Y ⟶ X` of pointed bases
has an underlying base map. For an object `x` over `X`:

- `cmPointedPullbackActionIso f x` is the comparison from the ordinary
  rational action pullback of the representative of `x` to the representative
  of the aligned pointed pullback of `x`.
- `cmPointedPullbackAbelianIso f x` is the corresponding comparison of the
  ordinary base change of the abelian scheme with the abelian scheme of the
  aligned representative. The private lemma `pointAb_rationalize` states that
  its rationalization is the underlying rational isomorphism of
  `cmPointedPullbackActionIso f x`.
- For an isomorphism `m` from the pointed pullback of `x` to an object `y`
  over `Y`, `cmPointedRationalMark f m` precomposes the rational action
  isomorphism of `m` with `cmPointedPullbackActionIso f x` and forgets the
  action. The result is an isomorphism from the rationalization of the ordinary
  base change of the abelian scheme of `x` to the rationalization of the
  abelian scheme of `y`.

## Composition of pointed markings

Let `f : Y ⟶ X` and `g : Z ⟶ Y` be morphisms of pointed bases, `d : Z ⟶ X`
with `g ≫ f = d`, and `m` an isomorphism from the pointed pullback of `x`
along `d` to an object `z` over `Z`. `exists_cmPointedMark_comp` gives an
isomorphism `m'` from the successive pullback of `x` (along `f`, then `g`) to
`z`. Its proof takes `m'` to be the inverse of the direct-to-successive
comparison above, followed by `m`. The theorem states the equation

```
rationalBaseChangeIso g (rationalize (cmPointedPullbackAbelianIso f x)) ≪≫ cmPointedRationalMark g m'
  = rationalize (constantReductionIso f g hd B) ≪≫ cmPointedRationalMark d m
```

of rational isomorphisms, where `B` is the abelian scheme of the
representative of `x` and `constantReductionIso f g hd B` is the canonical
isomorphism from the base change of `B` along `g`, after its base change along
`f`, to its base change along `d`. In words: precomposing the underlying
rational marking of `m'` with the base change along `g` of the rationalized
first presentation comparison gives the rationalized successive-to-direct
abelian-scheme comparison followed by the original underlying rational
marking. The proof cancels the rational action comparisons in the
underlying isomorphism of the direct-to-successive comparison and applies the
forgetful functor to rational abelian schemes; the private lemmas
`pointComp_rationalize` and `pointAb_pull_rationalize` identify the forgotten
ordinary composition comparison and the forgotten pullback of the first
presentation comparison.

## Source

The level orbits, polarization multipliers and rational similitude witnesses
are the data of the small-level class functor in Harris and Taylor, *The
Geometry and Cohomology of Some Simple Shimura Varieties*, §III.1, printed
pp. 90–91 (PDF pp. 98–99): pointed quadruples with an invariant `U`-orbit of
action-linear Weil similitude frames, up to isogenies intertwining the action,
carrying the polarization up to a nonzero rational scalar and transporting the
orbit. The composition formulas are derived here by comparing the actual base
changes of these data; the comparison has polarization multiplier `1`.
