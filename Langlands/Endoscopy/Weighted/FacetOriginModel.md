# Integral models of a chart at the origin and reduction at a tame point

The module `Langlands.Endoscopy.Weighted.FacetOriginModel` contains definitions
only. It describes, by its properties, a smooth integral model of a chart at the
origin of its apartment over the integers of the separable closure, whose special
fibre is identified with the split group of a split chart. For a torus point
moving the origin to a point `v` with tame root values, it defines the subgroup of
rational points that become integral after conjugation, and the reduction
homomorphism from this subgroup to the geometric points of the split group. The
module proves no theorem about these objects and does not construct a model.

## Mathematical origin

Waldspurger, *Endoscopie et changement de caractéristique*, §2.3 (PDF p. 19),
works with the Chevalley model `𝒢^e_0` of a split group over the integers of a
tame extension `F^e`, and with an element `t_{F,v}` of the maximal torus over
`F^e` attached to a point `v` of the apartment. The model at `v` is
`𝒢^e_v = Ad(t_{F,v})(𝒢^e_0)`, and the homomorphism `π_v` is the inclusion of the
points at `v` into `𝒢^e_v`, followed by `Ad(t_{F,v}⁻¹)` and the reduction `ρ` of
`𝒢^e_0` to its special fibre. Lemme 2.3.1 computes the image of `π_v`.

This module follows that construction with two changes.

- The base is the ring `sepClosureIntegers F` of integers of the separable
  closure `K = SeparableClosure F`, not a finite tame extension. Its residue
  field is identified with `AlgebraicClosure k` through the residue coordinates
  `TameFrame.extensionIntegersResidue` of a tame frame. All tame extensions sit
  inside `K`, so one model serves every point `v`.
- The model is not constructed. `Chart.OriginModel` records the properties of
  the Chevalley model attached to the chart that the reduction uses: smoothness,
  its Lie lattice, its integral sections, and the reduction of torus points and
  of the adjoint action. The identification of the special fibre is an
  isomorphism of groups of points, because the split group lives over a field
  `k` whose universe differs from the universe of `F`.

The conjugating element is `C.point h` for a torus point `h` whose value on every
root `a` is the chosen power `B.power` of the uniformizer of valuation `v(a)`
(`Chart.Shift`). The split bounds of the chart at `v` ask root coordinates of
valuation at least `d - v(a)` (`rootDepth`), so the adjoint action of `C.point h`
multiplies the coordinate of the root `a` by an element of valuation `v(a)` and
carries the bounds at `v` onto the bounds at the origin. Conjugation by
`C.point h` therefore plays the role of `Ad(t_{F,v}⁻¹)`, in the sign conventions
of the chart's split bounds.

## Definitions

In the namespace `Langlands.Endoscopy.Weighted`, for a tame frame `B`:

- `TameFrame.integerResidue B : sepClosureIntegers F →+* AlgebraicClosure k` is
  the residue map of the local ring `sepClosureIntegers F` followed by
  `B.extensionIntegersResidue`.
- `TameFrame.ReducesTo B c z`, for `c : K` and `z : AlgebraicClosure k`, says
  that `c` lies in `sepClosureIntegers F` and `B.integerResidue` sends it to `z`.
- `TameFrame.ReducesCoords B c z`, for chart coordinates
  `c : ToralPoint D K × (R → K)` and residue coordinates `z : Facet.Residues R k`,
  says that every toral and every root coordinate of `c` reduces to the
  corresponding coordinate of `z`.

In the namespace `Langlands.Endoscopy.Weighted.Facet`:

- `geometricPoint G : rationalPoints G →* GeometricLie.Points K G` views a
  rational point as a point with coefficients in `K`.
- `sectionsEquiv G : GeometricLie.Points K G ≃* rationalPoints (extG G)`, where
  `extG G` is the base change of `G` to `K`, identifies points with coefficients
  in `K` with sections of the base change. It is built from
  `Lie.affineBaseChangeEquiv` and `AffineWeil.sectionsCoeffEquiv`.
- `Chart.OriginModel C S`, for a chart `C : Chart R P` and a split chart
  `S : SplitChart R k`, is a structure with the fields:
  - `model : IntegralModel (sepClosureIntegers F) K (extG C.G)`;
  - `smooth : model.IsSmooth`;
  - `special : rationalPoints model.specialFibre ≃* GeometricLie.Points (AlgebraicClosure k) S.G`;
  - `lattice`: a vector of the Lie algebra of `C.G` over `K` lies in
    `model.lieLattice` if and only if it satisfies `C.splitBound 0 0`, that is,
    all its chart coordinates (`C.expand.symm`) are integral;
  - `mem_integralPoints`: a section `s` of the base change lies in
    `model.integralPoints` if and only if the value `rationalCharacterEval χ s`
    of every character `χ` of the base change is integral and the adjoint
    action of `s` preserves the vectors satisfying `C.splitBound 0 0`;
  - `torus`: for a torus point `h` whose character values
    `Lie.characterValue (C.L.weight χ) h` are integral, there are an integral
    section `s` with `model.integralPointMap s = sectionsEquiv C.G (C.point h)`
    and a torus point `h'` of `S` such that every character value of `h` reduces
    (`TameFrame.ReducesTo`) to the character value of `h'` and
    `special (model.reduction s) = S.point h'`;
  - `adjoint`: for an integral section `s`, a vector `X` whose chart coordinates
    reduce to `z`, and residue coordinates `z'` to which the chart coordinates of
    the adjoint image of `X` under `s` reduce,
    `S.expand z' = adjoint S.G (AlgebraicClosure k) (special (model.reduction s)) (S.expand z)`.
- `Chart.Shift C v h`, for `v : ToralPoint D ℚ` and a torus point `h` of the
  chart over `K`, says that for every root `a` of `R` the denominator of `v(a)`
  is prime to the characteristic of `k` and the value of the root `a` at `h` is
  `B.power` of `v(a)`.

In the namespace `Chart.OriginModel`, for `M : C.OriginModel S`:

- `M.reduce : M.model.integralSections →* GeometricLie.Points (AlgebraicClosure k) S.G`
  is `M.special` after the reduction `M.model.reduction` to the special fibre.
- `conjugate g : rationalPoints C.G →* rationalPoints (extG C.G)`, for
  `g : GeometricLie.Points K C.G`, sends a rational point `x` to the section
  `sectionsEquiv C.G (g * geometricPoint C.G x * g⁻¹)`.
- `M.integral h : Subgroup (rationalPoints C.G)` is the preimage of
  `M.model.integralPoints` under `conjugate (C.point h)`: the rational points
  whose conjugate by `C.point h` is integral for the model.
- `M.pointReduction h : M.integral h →* GeometricLie.Points (AlgebraicClosure k) S.G`
  conjugates by `C.point h`, takes the unique integral section with that
  generic point (`MonoidHom.ofInjective M.model.integralPointMap_injective`), and
  applies `M.reduce`. This is the homomorphism `π_v` of Waldspurger §2.3 when
  `Chart.Shift C v h` holds.
- `M.fixerReduction h hle : C.fixer v →* GeometricLie.Points (AlgebraicClosure k) S.G`,
  for `hle : C.fixer v ≤ M.integral h`, is `M.pointReduction h` restricted to
  the full fixer `C.fixer v` through `Subgroup.inclusion hle`.

## Remarks on the fields

The fields are modelled on the Chevalley model attached to the pinning of the
chart, transported by the element `g` of the chart, in good characteristic. The
field `lattice` reflects the description of the Chevalley lattice by a Chevalley
basis. The field `mem_integralPoints` reflects the Cartan decomposition: an
element whose adjoint action preserves the Chevalley lattice is a central element
times an integral point, and integral character values make the central factor
integral. The module does not prove these properties, and it does not prove that
a chart has an `OriginModel`.
