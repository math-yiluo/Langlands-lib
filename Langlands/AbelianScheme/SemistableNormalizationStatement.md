# Semistable curves over an algebraically closed field are nodal pinchings

`Langlands.AbelianScheme.SemistableNormalizationStatement` says that a
proper semistable curve over an algebraically closed field carries a
`NodalNormalization`: it is obtained from the normalizations of its
irreducible components by glueing, over each ordinary double point, the two
points lying above it. The module states the proposition and does not prove
it.

## Statement

The universe is `u`. For

- an algebraically closed field `k`;
- a scheme `X` with a proper morphism `p : X ⟶ Spec k` such that
  `IsSemistableCurveOverField p`
  (`Langlands/AbelianScheme/SemistableCurve.lean`: `X` is reduced,
  connected and of dimension one, and each point of `X` is a smooth point or
  an ordinary double point),

the type `NodalNormalization p`
(`Langlands/AbelianScheme/NodalNormalization.lean`) is nonempty. A term of
it consists of finitely many smooth proper geometrically connected curves
`C i` over `k` with finite `k`-morphisms `ν i : C i ⟶ X`, and finitely many
nodes, each with two distinct `k`-rational branch points on the `C i` having
the same image in `X`, such that for every open `U` of `X` the sections of
`𝒪_X` over `U` are exactly the families of sections of the `𝒪_{C i}` over the
preimages of `U` that take equal values at the two branch points of each
node lying in `U`.

## Relation to the sources

- Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), registered as
  `bosch-lutkebohmert-raynaud-1990-neron-models` (printed page `p` is PDF
  page `p + 7`), §9.2, Definition 6 and the proof of Example 8 (printed
  pp. 245–247): for a semi-stable curve `X` over an algebraically closed
  field, with irreducible components `X₁, …, X_r`, the normalization
  `π : X̃ = ∐ᵢ X̃ᵢ ⟶ X` has proper smooth connected components `X̃ᵢ`, the
  quotient of unit sheaves `π_* 𝒪_X̃^× / 𝒪_X^×` is concentrated at the
  double points `x₁, …, x_s`, and over each `x_j` lie exactly two points of
  `X̃`. The proposition asserts the existence of such a normalization with
  `C i = X̃ᵢ` and with these branch points.
- The Stacks Project, Chapter *Algebraic Curves* (tag 0BRV), registered as
  `stacks-project-ed88ff78-algebraic-curves`: Definition 16.2 (tag 0C1W)
  defines a node over an algebraically closed field by the completed local
  ring `k[[x, y]]/(xy)`, as `IsOrdinaryDoublePoint` does; Lemma 16.3
  (tag 0C1X) shows that near a node the curve is obtained from a nonsingular
  curve by glueing two points as in Example 15.2 (tag 0C1J). The additive
  exact sequence `0 → 𝒪_X → f_* 𝒪_{X'} → x_* k → 0` of that example (right
  map `h ↦ h(a) - h(b)`) is the local form of the equalizer conditions of
  `NodalNormalization`, which describe the structure sheaf of `X` as the
  functions on the normalization taking equal values at the two points over
  each node. Lemma 19.11 (tag 0CBW) says that over a node with residue field
  `k` lie exactly two `k`-rational points of the normalization.
- Daniel Ferrand, *Conducteur, descente et pincement*, Bull. Soc. Math.
  France 131 (2003), registered as `ferrand-conducteur-descente-pincement-2003`,
  introduction (pp. 554–555, with the definition of a *pincement* on p. 555)
  and Théorème 5.4 (p. 570): the pinching of a scheme along a finite
  morphism, of which `X` is an instance (the normalization pinched along the
  branch points onto the nodes).

The formulation through the structure `NodalNormalization`, with components
and nodes indexed by `Fin numComponents` and `Fin numNodes`, is internal to
the Library.
