# Weissman's L-group over \(F^\times/F^{\times n}\) as a group scheme

The module `Langlands.Covering.BrylinskiDeligne.WeissmanLGroupScheme` turns the L-group of
`Langlands.Covering.BrylinskiDeligne.WeissmanLGroup` into a group scheme without hypotheses. That
module takes proofs of the three axiom statements of the central double twist as arguments. The
Library proves these statements:

- `doubleTwistCoalgebraStatement` in `Langlands.RingTheory.Coalgebra.GroupAlgebraDoubleTwistCoalgebra`;
- `doubleTwistBialgebra` in `Langlands.RingTheory.Coalgebra.GroupAlgebraDoubleTwistBialgebra`;
- `doubleTwistAntipodeStatement` in `Langlands.RingTheory.Coalgebra.GroupAlgebraDoubleTwistAntipode`.

The module passes these theorems to the constructions of `WeissmanLGroup`. It also makes the
evaluation at the identity fibre (`Langlands.RingTheory.Coalgebra.DoubleTwistStructureMaps`) a
homomorphism of bialgebras, and its spectrum a homomorphism of group schemes
\(G^\vee \to {}^L G_E\). All declarations are in the namespace
`Langlands.Covering.BrylinskiDeligne`.

## Conventions

The setting is that of the L-group section of `WeissmanLGroup`. `F : PadicField p` carries the
topology, valuative relation and local-field structure of `F.canonicalTopologicalData`. `G` is a
group scheme over `F.Carrier` with an affine structure map and a split pinning `P`. `Q` is a
Weyl-invariant quadratic form and \(n \neq 0\). `hζ` says that \(F\) contains a primitive
\(n\)-th root of unity. \(k\) is a field in the same universe, `χ : rootsOfUnity n F.Carrier →* kˣ`
a character and `D` a fair bisector of `Q` (`hfair : D.IsFair P`). \(E = F^\times/F^{\times n}\)
carries the chosen instances `unitsModPowFintype` and `unitsModPowDecidableEq` of `WeissmanLGroup`.
The underlying scheme of `dualGroup Q n k` is affine (`isAffine_of_isAffineHom`, a local
instance). \(\mathcal{O}(G^\vee)\) denotes `AffineCoordinates.hopfAlgebra (dualGroup Q n k)`.

## Declarations

- `weissmanLGroupCoordinatesHopfAlgebra` is a global instance: the `HopfAlgebra k` structure on
  `WeissmanLGroupCoordinates F Q n hζ k χ D hfair`. It is `weissmanLGroupHopfAlgebra` applied to
  `doubleTwistCoalgebraStatement`, `doubleTwistBialgebra` and `doubleTwistAntipodeStatement`.
  Its comultiplication, counit and antipode are those of the central double twist
  (`doubleTwistComul`, `doubleTwistCounit`, `doubleTwistAntipode`).
- `weissmanLGroupCoordinateHopf F Q n hζ k χ D hfair` is this commutative Hopf algebra as an
  object of `CommHopfAlgCat (CommRingCat.of k)`.
- `weissmanLGroupScheme F Q n hζ k χ D hfair : GroupScheme (Spec (CommRingCat.of k))` is its
  relative spectrum (`hopfSpec`): Weissman's L-group over \(E\).
- `weissmanLGroupHopf_eq_coordinateHopf` and `weissmanLGroup_eq_weissmanLGroupScheme`: for any
  proofs `h₁`, `h₂`, `h₃` of the three statements, `weissmanLGroupHopf … h₁ h₂ h₃` and
  `weissmanLGroup … h₁ h₂ h₃` are equal to the objects above.
- `weissmanLGroupFibreOne F Q n hζ k χ D hfair` is the bialgebra homomorphism
  `WeissmanLGroupCoordinates F Q n hζ k χ D hfair →ₐc[k]` \(\mathcal{O}(G^\vee)\),
  \(f \mapsto f(1)\). Its underlying algebra homomorphism is `doubleTwistFibreOne`.
  `weissmanLGroupFibreOne_apply` gives its value as `evalFibre … 1 f`.
- `weissmanLGroupFibreOne_surjective`: this homomorphism is surjective.
- `dualGroupToWeissmanLGroup F Q n hζ k χ D hfair : dualGroup Q n k ⟶ weissmanLGroupScheme F Q n hζ k χ D hfair`
  is a homomorphism of group schemes over \(k\). It is the inverse of
  `AffineCoordinates.hopfSpecIso (dualGroup Q n k)` (which identifies the relative spectrum of
  \(\mathcal{O}(G^\vee)\) with \(G^\vee\)) followed by the image under `hopfSpec` of
  `weissmanLGroupFibreOne`, as a morphism of `CommHopfAlgCat` (`CommHopfAlgCat.ofHom`).

## Proofs

- The two equalities hold by `rfl`. The arguments are proofs of propositions, so any two of them
  are definitionally equal.
- In `weissmanLGroupFibreOne`, the counit condition is `doubleTwistCounit_eq_counit_comp_fibreOne`
  read backwards: the counit of the double twist is the counit of \(\mathcal{O}(G^\vee)\) after
  evaluation at \(1\). The comultiplication condition is `map_fibreOne_doubleTwistComul`, applied
  to each element (`LinearMap.ext`). Compatibility with scalars is `map_smul` of the algebra
  homomorphism.
- `weissmanLGroupFibreOne_apply` holds by `rfl`: the underlying function of
  `weissmanLGroupFibreOne` is that of `doubleTwistFibreOne`, whose value at `f` is defined to be
  `evalFibre … 1 f`.
- `weissmanLGroupFibreOne_surjective` is `doubleTwistFibreOne_surjective`.
- The remaining declarations (the local instances, `weissmanLGroupCoordinatesHopfAlgebra`,
  `weissmanLGroupCoordinateHopf`, `weissmanLGroupScheme`, `weissmanLGroupFibreOne` and
  `dualGroupToWeissmanLGroup`) are definitions; the proof obligations inside
  `weissmanLGroupFibreOne` are described in the second bullet.

## Relation to the literature

M. H. Weissman, *Split metaplectic groups and their L-groups*, J. reine angew. Math. 696 (2014),
89–141, registered as `weissman-2014-split-metaplectic-groups`. Weissman writes
\(\mathcal{O}(\Gamma_F) \otimes_{\tau, \chi} \mathcal{O}(\tilde{\mathbf G}^\vee)\) for the double
twist of the coordinate ring of the dual group over the functions on the absolute Galois group
\(\Gamma_F\), with the coalgebra twist \(\tau\) of Construction 3.7 and the algebra twist
\(\chi\) of Construction 3.11; this \(\chi\) is not the character `χ` of \(\mu_n(F)\) in the Lean
declarations. On p. 112:

- Theorem 3.16 states that this double twist is a commutative Hopf algebra over \(\mathbb{Z}\).
- After it, Weissman defines \({}^L\tilde{\mathbf G}^\vee\) as its spectrum, a group scheme over
  \(\mathbb{Z}\), and gives the Hopf algebra homomorphisms
  \(\mathcal{O}(\Gamma_F) \to \mathcal{O}(\Gamma_F) \otimes_{\tau, \chi}
  \mathcal{O}(\tilde{\mathbf G}^\vee) \to \mathcal{O}(\tilde{\mathbf G}^\vee)\),
  \(f \mapsto f \otimes 1\) and \(f \otimes a^\diamond \mapsto \epsilon(f) \cdot a^\diamond\), where
  \(\epsilon(f) = f(1)\) is the counit of \(\mathcal{O}(\Gamma_F)\). They give homomorphisms of
  group schemes \(\tilde{\mathbf G}^\vee \to {}^L\tilde{\mathbf G}^\vee \to \Gamma_F\).
- Proposition 3.17 states that the first of these is a closed embedding that identifies
  \(\tilde{\mathbf G}^\vee\) with the kernel of the second, and that the second is faithfully
  flat. Its proof (pp. 112–113) begins with the surjectivity of
  \(f \otimes a^\diamond \mapsto \epsilon(f) \cdot a^\diamond\).

`weissmanLGroupScheme` is the group scheme of Theorem 3.16 in the variant of `WeissmanLGroup`:

- the finite quotient \(E = F^\times/F^{\times n}\) replaces the Galois group;
- the twists depend only on the central weights \(Y_{Q,n}/Y^{sc}_{Q,n}\);
- the base is a field \(k\) with a character `χ` of \(\mu_n(F)\), not \(\mathbb{Z}\).

`WeissmanLGroup.md` explains these changes. The Hopf axioms are not hypotheses here, because
the Library proves the three statements. In this variant the elements of the coordinate algebra
are the functions \(E \to \mathcal{O}(G^\vee)\). For a function \(f : E \to k\) and
\(a^\diamond \in \mathcal{O}(G^\vee)\), the tensor \(f \otimes a^\diamond\) corresponds to
\(e \mapsto f(e)\, a^\diamond\), and evaluation at the identity fibre sends it to
\(f(1)\, a^\diamond\). So `weissmanLGroupFibreOne` is the second Hopf algebra
homomorphism above, and `dualGroupToWeissmanLGroup` is the homomorphism
\(\tilde{\mathbf G}^\vee \to {}^L\tilde{\mathbf G}^\vee\) of p. 112 in this variant. Its
coordinate map is surjective (`weissmanLGroupFibreOne_surjective`), the fact with which the proof
of Proposition 3.17 begins.

The following are not part of this module:

- the statement that `dualGroupToWeissmanLGroup` is a closed immersion of schemes;
- the kernel description and the faithful flatness of Proposition 3.17;
- the homomorphism from the L-group over \(E\) to \(E\), dual to \(f \mapsto f \otimes 1\);
- the pull-back to the Galois or Weil group;
- the comparison with the Library's L-group in the form of Gan–Gao (`LocalLGroup`).
