# Central idempotents and the Hecke algebra decomposition (Renard VI.7.4), proof

Module `Langlands.Representation.CuspidalSupport.BernsteinCentralIdempotentProof`,
namespace `Langlands.CuspidalSupport`. It proves, without hypotheses, the two
statements of the module `BernsteinCentralIdempotentStatements`
([statements](BernsteinCentralIdempotentStatements.md)) and their conjunction:

| Theorem | Proves exactly |
| --- | --- |
| `bernsteinCentralIdempotent` | `BernsteinCentralIdempotentStatement.{uF, uV}` |
| `bernsteinHeckeIdealDecomposition` | `BernsteinHeckeIdealDecompositionStatement.{uF, uV}` |
| `bernsteinCentralIdempotentStatements` | `BernsteinCentralIdempotentStatements.{uF, uV}` |

## What is proved

The theorems keep every quantifier and hypothesis of the statements unchanged:
every nonarchimedean local field `F : Type uF`, every group scheme `G` over
`Spec F` with an affine, locally finite type structure map, every commutative
group scheme `T`, morphism `i : T.toGrp ⟶ G` and cocharacter `ν`, the canonical
topology `pointTopology` on `G(F)` with local compactness and
`NonarchimedeanGroup` as hypotheses, and every standard family
`family : BernsteinStandardFamily i ν`. The field universe `uF` and the carrier
universe `uV` are arbitrary and independent. The theorems use only the axioms
`propext`, `Classical.choice` and `Quot.sound`.

- `bernsteinCentralIdempotent`: for smooth representations with carriers in
  `Type uV`, there are idempotents `e_𝔰` of the centre
  `CatCenter (SmoothRep ℂ G(F))`, indexed by the inertial classes
  `𝔰 : BernsteinInertialClass.{uF, max uF uV} i ν family`, that are the
  identity on every object of the full Bernstein block `M(G)_𝔰`, zero on every
  object of every other block, and satisfy, for every vector `v`, that only
  finitely many `e_𝔰 v` are nonzero and `∑ᶠ 𝔰, e_𝔰 v = v`.
- `bernsteinHeckeIdealDecomposition`: at carriers in `Type (max uF uV)`, for a
  left Haar measure on `G(F)`, smoothness of the left regular representation on
  test functions, and any central family `e` that is the identity on each block
  `M(G)_𝔰` and zero on the other blocks, the images `S 𝔰 = e_𝔰 ∗ H(G)` of the
  Hecke algebra under the action of `e_𝔰` on the lifted left regular
  representation are nonunital subrings and two-sided ideals, `H(G)` is their
  internal direct sum, and each block `M(G)_𝔰` is equivalent to the category of
  nondegenerate `S 𝔰`-modules by an equivalence whose functor is, up to
  natural isomorphism, the Hecke module of a representation with its action
  restricted to `S 𝔰`.
- `bernsteinCentralIdempotentStatements`: the conjunction of the two.

## Proof

Both statements are consequences of the Bernstein decomposition theorem
(Renard VI.7.2), proved in the Library as `bernsteinDecomposition :
BernsteinDecompositionStatement.{uF, uV}` (module
`BernsteinDecompositionProof`) for arbitrary independent universes. The
proof applies two published conditional theorems to it.

- `bernsteinCentralIdempotent` is
  `bernsteinCentralIdempotent_of_decomposition` (module
  `BernsteinCentralProjectorReduction`) applied to
  `bernsteinDecomposition.{uF, uV}`. That reduction takes for `e_𝔰` the
  central projector `SmoothRep.centralProjector` of the decomposition (module
  `Langlands.Representation.Category.DecompositionCentralProjectors`): on
  each object it is the coordinate projection of the chosen coproduct
  presentation onto its `𝔰`-component, and its naturality comes from the
  vanishing of morphisms between distinct blocks (Renard A.IX). The
  finite-sum condition holds because every vector of a coproduct of smooth
  representations comes from a finitely supported vector of the algebraic
  direct sum of its components.
- `bernsteinHeckeIdealDecomposition` is
  `bernsteinHeckeIdealDecomposition_of_decomposition` (module
  `BernsteinHeckeIdealReduction`) applied to
  `bernsteinDecomposition.{uF, max uF uV}`, the decomposition at the carrier
  universe of the lifted regular representation. That reduction identifies the
  given family `e` with the central projectors of the decomposition by their
  uniqueness (`SmoothRep.centralProjector_unique`), takes `S 𝔰` to be the
  central Hecke ideal `Hecke.centralIdeal` of `e_𝔰` (module
  `Langlands.Representation.Hecke.CentralIdempotentIdeal`), and obtains the image description, the two-sided ideal property,
  the internal direct sum (`Hecke.decomposition_centralIdeals_isInternal`) and
  the block equivalence with its comparison isomorphism
  (`Hecke.decompositionIdealEquivalence` and
  `Hecke.decompositionIdealEquivalence_comparison`, built on the equivalence of
  smooth representations with nondegenerate Hecke modules, Renard III.1.4).
- `bernsteinCentralIdempotentStatements` is the anonymous-constructor pair of
  the two theorems.

The two conjuncts use the decomposition theorem at the two carrier universes
`uV` and `max uF uV`; both are instances of the one universe-polymorphic
theorem `bernsteinDecomposition`. The result is the same as applying the
published `bernsteinCentralIdempotentStatements_of_decomposition` to these
two instances.

## Source

David Renard, *Représentations des groupes réductifs p-adiques*, French
version dated 9 July 2026, VI.7.4 "Idempotents centraux", printed
pp.185–186 / PDF pp.191–192. Registered source
`renard-2026-representations-groupes-reductifs-padiques`, SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`. The
inputs are the decomposition theorem VI.7.2 (printed pp.181–184 / PDF
pp.187–190), the decomposition of a category and its centre (A.IX–A.X,
printed pp.268–269 / PDF pp.274–275), and the Hecke algebra and its
nondegenerate modules (III.1.2–III.1.4, printed pp.58–60 / PDF pp.64–66).

Renard deduces VI.7.4 from VI.7.2 in a few lines: the projection onto each
factor of the product decomposition is a central idempotent, and the Hecke
algebra decomposes accordingly. The Lean proof follows that route; the
identification of Renard's `e_𝔰 ∗ H(G) ∗ e_𝔰` with the image `e_𝔰 ∗ H(G)` of
the action on the regular representation is explained under "Formal choices"
on the statements page. The Remark of VI.7.4 and the program sketched after it
are not stated there and are not proved here.
