# Stable fibre matching from association in a matrix model

The module `Langlands.Shimura.Unitary.HarrisClozelAssociatedStableMatching` (namespace
`Langlands.Shimura.HarrisClozel`) shows that two functions associated in the sense of the
Library's `Langlands.Shimura.ClozelPadicPlace.IsAssociated` (module
`Shimura/Unitary/HarrisClozelPadicNonvanishing`) satisfy the stable fibre matching predicate
`IsStableFibreMatching` (module `HarrisClozelAbstractStableMatching`). The first is Clozel's
association of a function on `GL_n(E)` with a function on a unitary group (Clozel 1991, (4.15)(i),
printed p. 125), stated with stable orbital integrals; the second is the form of matching used in
the comparison of the fibres of the twisted norm.

## Setting

`k` and `E` are fields with `E` a `k`-algebra and a topological ring, `n` a natural number, and
`GeneralLinear n E` carries a Borel σ-algebra. `σ : AlgebraInvolution k (Matrix (Fin n) (Fin n) E)`
is an involution of `M_n(E)` over `k`, `θ = σ.inverseUnits.toMonoidHom` is `g ↦ σ(g)⁻¹` on
`GL_n(E)`, and `U = σ.unitary` is the unitary group of `σ`, with `j = σ.unitary.subtype` its
inclusion. The fibre over a `θ`-fixed point `p` is `twistedNormFibre θ p = {y | y θ(y) = p}`; the
stable set of `p` in `U` is `conjugateStableSet j p`, the points of `U` conjugate to `p` in
`GL_n(E)`.

## Definitions

- `fibreUnitaryCentralizerMeasure σ hθ hp hC hy hj hrange hjθ hγ m`: for a `θ`-fixed point `p`
  whose centralizer is commutative (`hC`), a point `y` of the fibre over `p` (`hy`), a point `γ`
  of `U` with `j γ = p` (`hγ`) and a measure `m` on the `θ`-centralizer
  `twistedCentralizer θ y` of `y`, the measure on the centralizer `unitaryCentralizer σ γ` of `γ`
  in `U` that is the image of `m` under `fibreCentralizerConjEquiv` (module
  `HarrisClozelPlaceFibreCentralizers`) with conjugating element `1`. The remaining hypotheses
  are those of `fibreCentralizerConjEquiv`: `θ` is an involution (`hθ`), `p` is `θ`-fixed (`hp`),
  `j` is an embedding (`hj`), every `θ`-fixed point lies in the image of `j` (`hrange`) and `θ`
  fixes that image (`hjθ`).

## Results

- `map_transportOrbitSubgroupMeasure h m F`: for subgroups `H' = H` of a topological group and a
  measure `m` on `H`, the image of `transportOrbitSubgroupMeasure h m` (the Library's, module
  `HarrisClozelSignOrbitalAverage`) under `x ↦ F x` is the image of `m` under `x ↦ F x`.
- `map_fibreUnitaryCentralizerMeasure`: the image of `fibreUnitaryCentralizerMeasure ... m` under
  the inclusion `U_γ → GL_n(E)` is the image of `m` under the inclusion of the `θ`-centralizer of
  `y` in `GL_n(E)`.
- `isStableFibreMatching_of_isAssociated σ hA hreg hy₀ rD rU gU hgU`: let `φ` on `GL_n(E)` and `f`
  on `U` be associated for measures `μG` and `μU` (`hA : IsAssociated σ μG μU φ f`). Let `p` be a
  regular semisimple (`hreg`) `θ`-fixed point of `GL_n(E)` whose centralizer is commutative,
  `y₀` a point of the fibre over `p`, `rD` representatives of the `θ`-conjugacy classes of the
  fibre, `rU` representatives of the `U`-conjugacy classes of the stable set of `p` in `U`, and
  `gU l` elements of `GL_n(E)` with `j (rU.rep l) = (gU l)⁻¹ p (gU l)`. Then
  `IsStableFibreMatching hθ hp hC hj hrange hjθ hy₀ rD rU gU hgU μG μU φ f` holds. The structural
  hypotheses `hθ`, `hp`, `hC`, `hj`, `hrange`, `hjθ` are implicit arguments.

## Proof

`IsStableFibreMatching` asks, for every Haar measure `mC` on the `θ`-centralizer of `y₀` that is
right invariant and all quotient measures compatible with the centralizer measures transported
from `mC`, that the sum of the unitary orbital integrals of `f` over `rU` equal the sum of the
twisted orbital integrals of `φ` over `rD`. The proof reads this as one instance of `hA`:

- `hrange` gives `γ ∈ U` with `j γ = p`; `p` is regular semisimple, and the reference measure on
  `U_γ` is `μγ = fibreUnitaryCentralizerMeasure ... mC`, a right-invariant Haar measure as the
  image of `mC` under a topological group isomorphism (the Library's
  `isMulRightInvariant_map`).
- The unitary stable class `UnitaryStableClass σ μU γ μγ` has the representatives `rU.rep l`,
  conjugate to `γ` by `(gU l)⁻¹`; distinctness and exhaustiveness are those of `rU`. The
  centralizer measure at `rU.rep l` is the image of `mC` under `fibreCentralizerConjEquiv` with
  conjugating element `gU l`; conjugation by `(gU l)⁻¹` carries it to `μγ` in `GL_n(E)`, by
  `fibreCentralizerConjEquiv_apply` and `map_fibreUnitaryCentralizerMeasure`. Its quotient
  measures are the given ones.
- The twisted stable class `TwistedStableClass σ μG γ μγ` has the representatives `rD.rep i`,
  whose twisted norm `δ σ(δ)⁻¹` is `p`. Distinctness is that of `rD`. For exhaustiveness, if the
  twisted norm of `δ` is conjugate to `γ` by `c`, then by the Library's
  `AlgebraInvolution.twistedNorm_twistedConj` the twisted conjugate of `δ` by `c⁻¹` lies in the
  fibre, so it is twisted conjugate to some `rD.rep i` by `x`, and `δ` is the twisted conjugate
  of `rD.rep i` by `x c`. The centralizer measure at `rD.rep i` is `mC` carried along the
  equality of `θ`-centralizers of points of the fibre (the Library's
  `twistedCentralizer_eq_of_mem_twistedNormFibre` and `transportOrbitSubgroupMeasure`); with
  conjugating element `1` it matches `μγ` by `map_transportOrbitSubgroupMeasure` and
  `map_fibreUnitaryCentralizerMeasure`.
- The twisted norm of `y₀` is `p`, conjugate to `γ`, and the second half of `hA` at `γ`, `μγ`,
  these two classes and `y₀` is the required equality.

## Origin

Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales de
GL(n)*, Publ. Math. IHÉS 73 (1991): stable twisted orbital integrals in Section 4.3, (4.14),
and association of functions in Section 4.4, (4.15)(i), printed p. 125. `IsAssociated` is the
Library's formal version of (4.15)(i); this module derives from it the form of matching on one
fibre of the twisted norm with all representatives and conjugating elements, which is how the
comparison of the twisted and unitary trace formulas uses it. The derivation is internal to the
Library and is not stated separately by Clozel.

## Scope

- Only the matrix model: an involution of `M_n(E)` itself, not of a central simple algebra
  identified with `M_n(E)` by a chart.
- Only points `p` whose centralizer in `GL_n(E)` is commutative and which are regular
  semisimple; the measure on `U_γ` used for `hA` is the one built from `mC`.
