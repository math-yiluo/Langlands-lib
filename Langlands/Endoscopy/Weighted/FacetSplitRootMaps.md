# Root maps of a normalized simple-root family in every characteristic

The module `Langlands.Endoscopy.Weighted.FacetSplitRootMaps` turns normalized
parametrizations of the simple roots of a split pinning into Kostant root maps.
It shows that the simple lifts of these root maps move weight spaces of the Lie
algebra by the simple reflections. Nothing here assumes anything about the
characteristic of the field `k`. All declarations are in the namespace
`Langlands.Endoscopy.Weighted.KostantRootMaps`.

Throughout, `p : SplitPinning G` is a split pinning of an affine group scheme
`G` over a field `k`.

## Declarations

- `ofNormalized x : KostantRootMaps p (fun _ => 1)`. Here `x` gives, for every
  simple root `a`, a normalized root parametrization
  `x a : p.NormalizedRootParametrization a`. The positive root map at `a` is
  `(x a).hom` and the negative one is the linked negative partner
  `(x a).linked.negative`. The weight conditions are the torus equivariance of
  both maps. The relation is the linked relation of `x a`. The tangent condition,
  with coefficient `1`, is the derivative condition of the normalized
  parametrization, rewritten with `Facet.gaEpsilon_eq_standardEpsilon`. The
  simp lemmas `ofNormalized_pos` and `ofNormalized_neg` record the two maps.
- `wordPoint r a`. This is the point
  `rootPoint (r.pos a) _ 1 * rootPoint (r.neg a) _ (-1) * rootPoint (r.pos a) _ 1`
  of `G` over the base, for Kostant root maps `r` with any integer coefficients
  `c`. `constantPoint_wordPoint` says that its pullback to a test scheme `Z` is
  the same product of the pulled-back root points.
- `wordPoint_normalizes r a`. The word point normalizes the torus, and acts on it
  through the reflection isomorphism
  `latticeReflectionIso (p.rootDatum.root a) (p.rootDatum.coroot a) _` (an
  `IsNormalizingPoint`). The proof checks equality of group morphisms
  (`Grp.hom_ext`). It uses the conjugation identity of the root word
  `Facet.rootWord_conjugates` at the identity test morphism, rewritten through
  `constantPoint_wordPoint` and `GroupScheme.comp_innerIso_hom`.
- `simpleLift_eq_wordPoint r a`. The simple lift `r.simpleLift a` is the word
  point evaluated on the base point. Both sides unfold to the same product of
  scalar points (`VectorGroup.affinePoint_eq_scalarPoint`).
- `simpleLift_mem_weightSpace r a hX`. If `X` lies in the weight space of a
  character `χ`, then `adjoint G k (r.simpleLift a) X` lies in the weight space
  of `p.rootDatum.reflection a χ`. A normalizing point carries weight spaces to
  weight spaces of the transported character
  (`IsNormalizingPoint.adjoint_mem_weightSpace`). Here the transported character
  is the reflection of `χ`, by `characterAut_latticeReflectionIso` and the
  root-datum property `p.isRootDatum`.
- `simpleWord_mem_weightSpace r f l hX`. Let `l : List β` be a word whose
  letters `f j` are simple roots. Then the product of the simple lifts
  `(l.map fun j => r.simpleLift (f j)).prod` carries the weight space of `χ` to
  the weight space of `(l.map fun j => p.rootDatum.reflection (f j).val).prod χ`.
  The proof is by induction on `l`, from `simpleLift_mem_weightSpace`.

The weight-space statements rest only on the normalizing property of the word
point, so they hold over fields of every characteristic, including
characteristic `2`.
