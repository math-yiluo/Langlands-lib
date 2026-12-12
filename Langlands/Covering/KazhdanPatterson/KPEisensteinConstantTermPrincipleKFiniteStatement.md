# The constant term principle for compact-finite Kazhdan–Patterson sections

## Domain and statement

`KPEisensteinConstantTermPrincipleKFiniteStatement` uses the number field, restricted-product
cover of `GL_r(𝔸_K)`, rational splitting `σ`, coefficient character `ε` and quasicharacter `ω`
with real exponent `l` of [the smooth section statement](KPEisensteinConstantTermPrincipleStatement.md).
Write `S` for the elements of `kpEisensteinSections D c σ hOpen hπ hA hσ ω` whose right
translates by the full preimage of the standard archimedean compact subgroup span a
finite-dimensional complex space. Lean expresses this condition by
`IsInfiniteSubgroupFinite (kpCoverProjection D) (kpArchimedeanCompact K r) f`.

The family `Eis` retains its ambient function type. For **every** `f ∈ S` it agrees in the
dominant chamber for `l + Re ν` with the Eisenstein series of every flat family through `f`.
For every such `f` and every `g`, the function `ν ↦ Eis ν f g` satisfies `IsMeromorphicOn`
with the same set `U`. Outside `S` neither assumption imposes conditions on `Eis`.

Fix `f ∈ S`, a point `ν₀ ∈ ℂʳ` and two scalar functions `a` and `q` analytic there, with
`q` nonzero arbitrarily close to `ν₀`. Write `CT` for the Borel constant term using
`kpNumberFieldUnipotentLiftFamily`. Suppose on a neighbourhood of `ν₀` common to all `g`
there are holomorphic functions `h_g` agreeing with `(a/q) CT(Eis ν f)(g)` on `U` wherever
`q ≠ 0`. The assertion gives a possibly smaller common neighbourhood and a family `H` there.
Each `ν ↦ H ν g` is holomorphic and agrees with `(a/q) Eis ν f g` on `U` wherever `q ≠ 0`.
Every value `H ν`, including at `ν₀`, satisfies `IsKPSmoothMetaplecticForm D σ ε`.

## Two inputs and their origin

The module states two inputs with exactly the same domain `S` in both continuation hypotheses
and the choice of section. They adapt the [smooth section reduction](KPEisensteinConstantTermPrincipleReduction.md).

* `KPEisensteinLocalRegularizationKFiniteStatement` gives, near any point, a holomorphic
  scalar `d` with nonzero germ and a pointwise holomorphic `G` on an open neighbourhood `W`
  agreeing with `d Eis ν f` on `W ∩ U`. Every complex line derivative `lineJet G ν e j`
  on `W` is a smooth metaplectic form. `CT(G)` is pointwise holomorphic there and taking
  `CT` commutes with every such derivative.
* `KPEisensteinConstantTermDetectionKFiniteStatement` considers any open `W`, holomorphic
  scalar `d` and pointwise holomorphic `G` with this agreement and smooth metaplectic jets.
  At a common point and in a common direction, if a finite linear combination of the Borel
  constant terms of the jets vanishes pointwise, the same combination of the jets vanishes
  pointwise. This input requires neither a nonzero germ for `d` nor commutation with `CT`.

The model is the constant term argument for the Eisenstein series of Kazhdan and Patterson,
*Metaplectic forms*, §II.1, pp. 108–111. The regularization and detection formulations
isolate the analytic and cuspidal properties used in that argument. See Mœglin and
Waldspurger, *Spectral Decomposition and Eisenstein Series*, II.1.7 and IV.1.9–11 for the
constant terms and continued families, and I.3.4 for detection by cuspidal components.
The setting of IV.1.1–2 fixes a central character and finitely many full adelic compact types.
The archimedean finiteness imposed here complements the finite level of the sections at finite
places. The inputs still allow all complex line directions, including variation of the central
character, and require the uniform growth in the Library's smooth metaplectic form predicate.
The smooth section reduction discusses the determinant twist and these differences in scope.

## Proof of the implication

`kpEisensteinConstantTermPrincipleKFinite_of_inputs` applies both inputs at the chosen `f ∈ S`.
The proof uses meromorphy at this same section to obtain an open dense `U` and holomorphy on it.
On a small ball around `ν₀`, continuity extends
\[
 a\,\mathrm{CT}(G)(g) = (qd)\,h_g
\]
from the dense subset in `U` with `q ≠ 0`. Here the equality on that subset uses
`borelConstantTerm_const_mul`. The product `qd` has nonzero germ. Commutation of line
jets with `CT` converts detection into the hypothesis of
[`exists_lineJet_division`](../../Analysis/Meromorphic/LineJetDivision.md).
It gives a local holomorphic family `H` with `(qd) H = a G`, whose values are finite
linear combinations of line jets of `G`. Cancel `d` where it is nonzero and use density
and continuity again on `U ∩ {q ≠ 0}` in a smaller ball to obtain the desired agreement.
For positive rank the sum lemma `isKPSmoothMetaplecticForm_sum` gives smooth metaplectic
values. In rank zero the direction is zero, so all positive derivatives vanish and
`isKPSmoothMetaplecticForm_const_mul` suffices. This proves the implication from the two
inputs. The module does not prove either input.
