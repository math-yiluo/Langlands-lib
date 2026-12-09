# Weissman's L-group over the absolute Galois group of a \(p\)-adic field

The module `Langlands.Covering.BrylinskiDeligne.WeissmanGaloisLGroup` constructs, over a field
\(k\), the L-group of a split metaplectic group in the form of Weissman's Theorem 3.16: the
spectrum of a double twist of \(\mathcal{O}(\Gamma_F)_k \otimes_k \mathcal{O}(G^\vee)\), where
\(\Gamma_F\) is the absolute Galois group of a \(p\)-adic field \(F\). It also constructs the
homomorphisms of group schemes \(G^\vee \to {}^L G \to \Gamma_F\), proves that their composite is
trivial, and maps \({}^L G\) to the finite-quotient model `weissmanLGroupScheme` of
`Langlands.Covering.BrylinskiDeligne.WeissmanLGroupScheme`, compatibly with the two maps from
\(G^\vee\). All declarations are in the namespace `Langlands.Covering.BrylinskiDeligne`.

## Conventions

The setting is that of `WeissmanLGroupScheme`. `F : PadicField p` carries the topology,
valuative relation and local-field structure of `F.canonicalTopologicalData` (private local
instances). `G` is a group scheme over `F.Carrier` with an affine structure map and a split
pinning `P`; `Q` is a Weyl-invariant quadratic form, \(n \neq 0\), and `hζ` says that \(F\)
contains a primitive \(n\)-th root of unity. \(k\) is a field in the same universe as \(F\),
`χ : rootsOfUnity n F.Carrier →* kˣ` a character of \(\mu_n(F)\), and `D` a fair bisector of `Q`
(`hfair : D.IsFair P`). As in `WeissmanLGroupScheme`, the underlying scheme of `dualGroup Q n k`
is affine (a private local instance), and `SplitPinning.isReduced`, `finiteCocharacterLattice`,
`unitsModPowFintype` and `unitsModPowDecidableEq` are local instances.

- \(\Gamma_F\) is `Field.absoluteGaloisGroup F.Carrier` with the Krull topology. It is compact
  and totally disconnected by the instances of `Langlands.Covering.BrylinskiDeligne.GaloisGroupScheme`.
  \(\mathcal{O}(\Gamma_F)_k\) is `LocallyConstant (Field.absoluteGaloisGroup F.Carrier) k`
  with the Hopf algebra instance of `Langlands.RingTheory.HopfAlgebra.LocallyConstant`
  (counit \(f \mapsto f(1)\), comultiplication \([\Delta f](\gamma_1, \gamma_2) =
  f(\gamma_1\gamma_2)\)).
- \(E = F^\times/F^{\times n}\) is `UnitsModPow F.Carrier n`, and
  \(\pi = \) `galoisPowerClass F n` \(: \Gamma_F \to E\) is the continuous homomorphism of
  `Langlands.Covering.BrylinskiDeligne.GaloisPowerClass`; its kernel is open
  (`isOpen_ker_galoisPowerClass F n`).
- \(\mathcal{O}(G^\vee)\) is `AffineCoordinates.hopfAlgebra (dualGroup Q n k)`. Its weights are
  the elements of the central weight group \(M = \) `weissmanCentreLattice Q n`
  \(= Y_{Q,n}/Y^{sc}_{Q,n}\), through the coaction of `dualCentreCoordinateMap Q n k`, which is
  central (`isCentral_dualCentreCoordinateMap Q n k`). "\(x\) has weight \(m\)" means
  `x ∈ weightSubmodule (coaction (dualCentreCoordinateMap Q n k).hom).toLinearMap m`.
- The twisting datum is `weissmanTwistDatum F Q n hζ χ D hfair` on \(E\). With
  \(h = \) `unitsHilbertPairing F n hζ χ`, the composite of the \(n\)-th Hilbert symbol
  \(H\) on \(E\) (values in \(\mu_n(F)\)) with the character `χ`, with \(q = \)
  `weissmanQuadraticClass Q n` and \(C = \) `weissmanBisectorClass Q n D hfair`, its coefficients
  are \(\sigma_m(e_1, e_2) = h(e_1, e_2)^{q(m)}\) and \(\tau_e(m, m') = h(e, e)^{C(m, m')}\)
  (`weissmanTwistDatum_σ`, `weissmanTwistDatum_τ`; exponents are the natural-number
  representatives `.val`). Below, \(h(\gamma_1, \gamma_2)\) for \(\gamma_i \in \Gamma_F\) means
  \(h(\pi\gamma_1, \pi\gamma_2)\).

## Declarations

General facts about group objects:

- `grp_comp_eq_zero_of_isTerminal hT a b`: in the category `Grp C` of group objects of a
  cartesian monoidal category `C`, if the underlying object of `T` is terminal (`hT`), then for
  homomorphisms `a : G ⟶ T` and `b : T ⟶ H` the composite `a ≫ b` is `0`, the trivial
  homomorphism (Mathlib's zero morphism of `Grp C`, whose underlying morphism is
  `toUnit G.X ≫ η[H.X]`).
- `hopfSpecSelfIsTerminal R`: for a commutative ring `R`, the underlying object of
  `(hopfSpec R).obj (op (CommHopfAlgCat.of R R))`, the spectrum of `R` as a Hopf algebra over
  itself, is terminal in `Over (Spec R)`.

The coordinate Hopf algebra and the group scheme:

- `WeissmanGaloisLGroupCoordinates F Q n hζ k χ D hfair` (an abbreviation) is
  `ProfiniteDoubleTwist (dualCentreCoordinateMap Q n k).hom (weissmanTwistDatum F Q n hζ χ D hfair)
  (galoisPowerClass F n) (isOpen_ker_galoisPowerClass F n)` of
  `Langlands.RingTheory.Coalgebra.ProfiniteDoubleTwist`: the locally constant functions
  \(\Gamma_F \to \mathcal{O}(G^\vee)\), with the product twisted by
  \(\gamma \mapsto \tau_{\pi\gamma}\) and the comultiplication twisted by
  \((\gamma_1, \gamma_2) \mapsto \sigma(\pi\gamma_1, \pi\gamma_2)\).
- `weissmanGaloisLGroupCoordinatesHopfAlgebra` is a global instance: the `HopfAlgebra k`
  structure on these functions, `ProfiniteDoubleTwist.hopfAlgebra` for the central map
  `dualCentreCoordinateMap Q n k`.
- `weissmanGaloisLGroupCoordinateHopf F Q n hζ k χ D hfair` (an abbreviation) is this
  commutative Hopf algebra as an object of `CommHopfAlgCat (CommRingCat.of k)`.
- `weissmanGaloisLGroup F Q n hζ k χ D hfair : GroupScheme (Spec (CommRingCat.of k))` is its
  relative spectrum `(hopfSpec (CommRingCat.of k)).obj (op …)`.

The structure maps on pure tensors:

- `weissmanGaloisLGroupTensorEquiv` is the \(k\)-linear isomorphism
  \(\mathcal{O}(\Gamma_F)_k \otimes_k \mathcal{O}(G^\vee) \simeq\)
  `WeissmanGaloisLGroupCoordinates …` (`ProfiniteDoubleTwist.tensorEquiv`).
  `weissmanGaloisLGroupTensorEquiv_tmul`: the image of \(f \otimes x\) is the function
  \(g \mapsto f(g)\, x\).
- `weissmanGaloisAlgebraTwist m m'` is the locally constant function
  \(\gamma \mapsto h(\gamma, \gamma)^{C(m, m')}\) (`weissmanGaloisAlgebraTwist_apply`).
- `weissmanGaloisAntipodeFunction m` is the locally constant function
  \(\kappa_m(\gamma) = \bigl(h(\gamma^{-1}, \gamma)^{q(m)}\, h(\gamma, \gamma)^{C(-m, m)}\bigr)^{-1}\);
  `weissmanGaloisAntipodeFunction_apply` states it with \(h((\pi\gamma)^{-1}, \pi\gamma)\).
- `weissmanGaloisLGroupTensorEquiv_tmul_mul`: for \(x\) of weight \(m\) and \(y\) of weight
  \(m'\), \((f \otimes x)(g \otimes y) = (h(\cdot, \cdot)^{C(m, m')} f g) \otimes xy\), the first
  factor being `weissmanGaloisAlgebraTwist m m' * f * g`.
- `weissmanGaloisLGroupEvalPair` (an abbreviation) is `ProfiniteDoubleTwist.evalPair`: the
  \(k\)-linear map sending \(F_1 \otimes F_2\) to
  \((\gamma_1, \gamma_2) \mapsto F_1(\gamma_1) \otimes F_2(\gamma_2)\) in
  \(\mathcal{O}(G^\vee) \otimes_k \mathcal{O}(G^\vee)\).
  `weissmanGaloisLGroupEvalPair_injective`: it is injective.
- `weissmanGaloisLGroupEvalPair_comul_tensorEquiv_tmul`: for \(x\) of weight \(m\),
  \(\Delta(f \otimes x)\) evaluated at \((\gamma_1, \gamma_2)\) is
  \(h(\gamma_1, \gamma_2)^{q(m)} f(\gamma_1\gamma_2)\, \Delta x\).
- `counit_weissmanGaloisLGroupTensorEquiv_tmul`: \(\varepsilon(f \otimes x) =
  f(1)\, \varepsilon(x)\).
- `antipode_weissmanGaloisLGroupTensorEquiv_tmul`: for \(x\) of weight \(m\),
  \(S(f \otimes x) = (\kappa_m \cdot (f \circ \mathrm{inv})) \otimes S(x)\).

Homomorphisms of Hopf algebras (bialgebra homomorphisms `→ₐc[k]`):

- `weissmanGaloisLGroupFibreOne`: evaluation at the identity, `WeissmanGaloisLGroupCoordinates …`
  \(\to \mathcal{O}(G^\vee)\), \(F \mapsto F(1)\) (`weissmanGaloisLGroupFibreOne_apply`).
  `weissmanGaloisLGroupFibreOne_tensorEquiv_tmul`: it sends \(f \otimes x\) to
  \(\varepsilon(f)\, x\).
- `weissmanGaloisLGroupEvalPair_map_constMap`: for a tensor \(t\) of two locally constant
  functions, the image of \(t\) under the tensor square of \(f \mapsto f \otimes 1\), evaluated at
  \((\gamma_1, \gamma_2)\), is \(t(\gamma_1, \gamma_2)\, (1 \otimes 1)\), where
  \(t(\gamma_1, \gamma_2)\) is `LocallyConstantHopf.tensorProd k t (γ₁, γ₂)`.
- `galoisToWeissmanGaloisLGroupCoordinates`: \(\mathcal{O}(\Gamma_F)_k \to\)
  `WeissmanGaloisLGroupCoordinates …`, \(f \mapsto f \otimes 1\)
  (`galoisToWeissmanGaloisLGroupCoordinates_apply`); its underlying algebra homomorphism is
  `ProfiniteDoubleTwist.constMap`.
- `weissmanLGroupToGaloisCoordinates`: `WeissmanLGroupCoordinates …` \(\to\)
  `WeissmanGaloisLGroupCoordinates …`, pull-back of functions on \(E\) along \(\pi\)
  (`ProfiniteDoubleTwist.pullback`); `weissmanLGroupToGaloisCoordinates_apply`: its value at
  \(y\) and \(g\) is `evalFibre … (galoisPowerClass F n g) y`.

Homomorphisms of group schemes over \(k\) (morphisms of `GroupScheme (Spec (CommRingCat.of k))`):

- `dualGroupToWeissmanGaloisLGroup : dualGroup Q n k ⟶ weissmanGaloisLGroup …`: the inverse of
  `AffineCoordinates.hopfSpecIso (dualGroup Q n k)` followed by the image under `hopfSpec` of
  `weissmanGaloisLGroupFibreOne`.
- `weissmanGaloisLGroupToGalois : weissmanGaloisLGroup … ⟶ galoisGroupScheme F k`: the image
  under `hopfSpec` of `galoisToWeissmanGaloisLGroupCoordinates`.
- `dualGroupToWeissmanGaloisLGroup_comp_weissmanGaloisLGroupToGalois`: the composite
  \(G^\vee \to {}^L G \to \Gamma_F\) is `0`, the trivial homomorphism.
- `weissmanGaloisLGroupToWeissmanLGroup : weissmanGaloisLGroup … ⟶ weissmanLGroupScheme …`: the
  image under `hopfSpec` of `weissmanLGroupToGaloisCoordinates`.
- `dualGroupToWeissmanGaloisLGroup_comp_weissmanGaloisLGroupToWeissmanLGroup`:
  `dualGroupToWeissmanGaloisLGroup ≫ weissmanGaloisLGroupToWeissmanLGroup =
  dualGroupToWeissmanLGroup`.

## Proofs

- `grp_comp_eq_zero_of_isTerminal`: by `Grp.hom_ext` it suffices to compare underlying
  morphisms in `C`. The underlying morphism of `a ≫ b` is `a.hom.hom ≫ b.hom.hom`
  (`Grp.comp_hom_hom`), that of `0` is `toUnit G.X ≫ η[H.X]` (`Grp.zero_hom`, `Mon.zero_hom`).
  Since `T.X` is terminal, `a.hom.hom = toUnit G.X ≫ η[T.X]` (`IsTerminal.hom_ext`), and
  `η[T.X] ≫ b.hom.hom = η[H.X]` because `b` preserves units (`IsMonHom.one_hom`).
- `hopfSpecSelfIsTerminal`: `Over.mk (𝟙 (Spec R))` is terminal (`Over.mkIdTerminal`). The
  structure morphism of the spectrum of `R` over itself is, by definition, `Spec.map` of the
  algebra map of `R` to itself, which is `Spec.map (𝟙 R) = 𝟙 (Spec R)` (`Spec.map_id`); so
  `Over.isoMk (Iso.refl _)` is an isomorphism from `Over.mk (𝟙 (Spec R))`, and
  `IsTerminal.ofIso` transports terminality.
- The Hopf algebra instance is `ProfiniteDoubleTwist.hopfAlgebra` applied to
  `isCentral_dualCentreCoordinateMap Q n k`. Its axioms are proved in
  `ProfiniteDoubleTwist` by reduction to the Library's double twists over finite groups; no
  hypothesis enters beyond the setting.
- The pure-tensor theorems and the injectivity of `weissmanGaloisLGroupEvalPair` are the
  corresponding theorems of `ProfiniteDoubleTwist` (`tensorEquiv_tmul`,
  `tensorEquiv_tmul_mul_tensorEquiv_tmul`, `evalPair_injective`,
  `evalPair_comul_tensorEquiv_tmul`, `counit_tensorEquiv_tmul`, `antipode_tensorEquiv_tmul`)
  for this datum. The coefficients of `weissmanTwistDatum` unfold by `rfl`, which gives
  `weissmanGaloisAlgebraTwist_apply` and the explicit factor in the comultiplication formula.
  `weissmanGaloisAntipodeFunction_apply` rewrites with `ProfiniteDoubleTwist.antipodeFunction_apply`,
  the definition `DoubleTwistDatum.antipodeScalar` (\(\kappa_m(e) =
  (\sigma_m(e^{-1}, e)\, \tau_e(-m, m))^{-1}\)), `weissmanTwistDatum_σ` and `weissmanTwistDatum_τ`.
- `weissmanGaloisLGroupFibreOne`: its algebra homomorphism is `ProfiniteDoubleTwist.fibreOne`.
  The counit condition is `ProfiniteDoubleTwist.counit_eq_counit_comp_fibreOne` read backwards,
  the comultiplication condition is `ProfiniteDoubleTwist.map_fibreOne_comul` applied to each
  element, and compatibility with scalars is `map_smul`. `weissmanGaloisLGroupFibreOne_apply`
  holds by `rfl`; `weissmanGaloisLGroupFibreOne_tensorEquiv_tmul` is
  `weissmanGaloisLGroupTensorEquiv_tmul` at \(g = 1\), since the counit of
  \(\mathcal{O}(\Gamma_F)_k\) is evaluation at \(1\) by definition.
- `weissmanGaloisLGroupEvalPair_map_constMap`: induction on the tensor
  (`TensorProduct.inductionOn`). On \(a \otimes b\) both sides are
  \((a(\gamma_1) \cdot 1) \otimes (b(\gamma_2) \cdot 1) = a(\gamma_1) b(\gamma_2)\,
  (1 \otimes 1)\) (`ProfiniteDoubleTwist.evalPair_tmul`, `ProfiniteDoubleTwist.constMap_apply`,
  `LocallyConstantHopf.tensorProd_tmul`, `TensorProduct.smul_tmul_smul`,
  `Algebra.TensorProduct.one_def`); sums follow by additivity.
- `galoisToWeissmanGaloisLGroupCoordinates`: the counit condition is
  `ProfiniteDoubleTwist.counit_constMap` (\(\varepsilon(f \otimes 1) = f(1)\), the counit of
  \(f\)). For the comultiplication, both sides are compared after `weissmanGaloisLGroupEvalPair`,
  which is injective: at \((\gamma_1, \gamma_2)\) the image of \(\Delta f\) is
  \(f(\gamma_1\gamma_2)\, (1 \otimes 1)\) by `weissmanGaloisLGroupEvalPair_map_constMap` and
  `LocallyConstantHopf.tensorProd_comul_apply`, and so is \(\Delta(f \otimes 1)\) by
  `ProfiniteDoubleTwist.evalPair_comul_constMap`. The `_apply` theorem holds by `rfl`.
- `weissmanLGroupToGaloisCoordinates`: the counit and comultiplication conditions are
  `ProfiniteDoubleTwist.counit_pullback` and `ProfiniteDoubleTwist.comul_pullback` (the latter
  for the chosen instances `unitsModPowFintype` and `unitsModPowDecidableEq`, as in the
  comultiplication `doubleTwistComul` of the finite-quotient model). The `_apply` theorem holds
  by `rfl`.
- The composite \(G^\vee \to {}^L G \to \Gamma_F\): first, as bialgebra homomorphisms
  \(\mathcal{O}(\Gamma_F)_k \to \mathcal{O}(G^\vee)\), evaluation at \(1\) after
  \(f \mapsto f \otimes 1\) equals the unit after the counit (`Bialgebra.unitBialgHom`,
  `Bialgebra.counitBialgHom`), because \(f \otimes 1 \mapsto \varepsilon(f) \cdot 1 =
  \mathrm{algebraMap}(\varepsilon(f))\) (`weissmanGaloisLGroupFibreOne_tensorEquiv_tmul`,
  `Algebra.algebraMap_eq_smul_one`). Functoriality of `hopfSpec` (`Functor.map_comp`, `op_comp`,
  `CommHopfAlgCat.ofHom_comp`) then rewrites the composite as a composite of homomorphisms through
  the spectrum of \(k\) as a Hopf algebra over itself, whose underlying object is terminal
  (`hopfSpecSelfIsTerminal`), and `grp_comp_eq_zero_of_isTerminal` applies. The reassociations
  are applied as terms (`Category.assoc`, `congrArg`) rather than by `rw`, because the goal
  mentions the definition `weissmanGaloisLGroup`, which `rw` does not unfold.
- The compatibility with `dualGroupToWeissmanLGroup`: evaluation at \(1\) after pull-back is
  `weissmanLGroupFibreOne` (`ProfiniteDoubleTwist.fibreOne_pullback`: both are evaluation at the
  identity fibre). Functoriality of `hopfSpec` and `Category.assoc` finish the proof.

## Relation to the literature

M. H. Weissman, *Split metaplectic groups and their L-groups*, J. reine angew. Math. 696 (2014),
89–141, registered as `weissman-2014-split-metaplectic-groups`; page numbers are the printed
ones.

- §3.1.2 (pp. 103–104) defines \(\mathcal{O}(\Gamma_F)\) as the direct limit of the rings of
  functions \(\mathrm{Gal}(L/F) \to \mathbb{Z}\) over the finite Galois extensions \(L/F\), a
  commutative Hopf algebra over \(\mathbb{Z}\) with \(\Gamma_F = \operatorname{Spec}
  \mathcal{O}(\Gamma_F)\), identifies \(\mathcal{O}(\Gamma_F) \otimes \mathcal{O}(\Gamma_F)\)
  with \(\mathcal{O}(\Gamma_F \times \Gamma_F)\) by \([f \otimes g](\gamma_1, \gamma_2) =
  f(\gamma_1) g(\gamma_2)\), and gives \([\Delta f](\gamma_1, \gamma_2) = f(\gamma_1\gamma_2)\).
  It defines \(h(\gamma_1, \gamma_2) = \mathrm{Hilb}_n(\mathrm{rec}(\gamma_1),
  \mathrm{rec}(\gamma_2)) \in \mu_n(F)\) with the reciprocity map \(\mathrm{rec}\) normalized so
  that a geometric Frobenius maps to a uniformizer. The page of `GaloisPowerClass` explains how
  `galoisPowerClass F n` plays the role of \(\mathrm{rec}\) followed by the projection to
  \(F^\times/F^{\times n}\), through which \(h\) factors.
- §3.1.3 (p. 104) describes the naïve L-group \(\Gamma_F \times \tilde{\mathbf G}^\vee\) with
  Hopf algebra \(\mathcal{O}(\Gamma_F) \otimes \mathcal{O}(\tilde{\mathbf G}^\vee)\)
  (componentwise multiplication and comultiplication, unit \(1 \otimes 1\), counit
  \(\epsilon \otimes \epsilon\)), reads its comultiplication in
  \(\mathcal{O}(\Gamma_F \times \Gamma_F) \otimes \mathcal{O}(\tilde{\mathbf G}^\vee) \otimes
  \mathcal{O}(\tilde{\mathbf G}^\vee)\), and announces the double twist
  \(\mathcal{O}({}^L\tilde{\mathbf G}^\vee) = \mathcal{O}(\Gamma_F) \otimes_{\tau, \chi}
  \mathcal{O}(\tilde{\mathbf G}^\vee)\) by a pair of cocycles \((\tau, \chi)\).
  `weissmanGaloisLGroupEvalPair` is this reading of tensors as functions of
  \((\gamma_1, \gamma_2)\), and `weissmanGaloisLGroupEvalPair_comul_tensorEquiv_tmul` is the
  componentwise comultiplication multiplied by the coalgebra twist.
- Construction 3.7 (p. 107) defines the coalgebra twist, a \((1,2)\)-cocycle, by
  \(\tau(1^\diamond_y)(\gamma_1, \gamma_2) = h(\gamma_1, \gamma_2)^{Q(y)}\) for
  \(y \in \tilde Y\), and Construction 3.11 (p. 108) the algebra twist, a symmetric
  \((2,1)\)-cocycle, by \(\chi(1^\diamond_{y_1}, 1^\diamond_{y_2})(\gamma) =
  h(\gamma, \gamma)^{C(y_1, y_2)}\) for \(y_1, y_2 \in \tilde Y\), with the fair bisector \(C\). This \(\chi\) is not the character `χ` of the Lean declarations. The
  module's twists are those of `weissmanTwistDatum` pulled back along \(\pi\): the factor
  \(h(\gamma_1, \gamma_2)^{q(m)}\) of the comultiplication and the factor
  \(h(\gamma, \gamma)^{C(m, m')}\) (`weissmanGaloisAlgebraTwist`) of the product have the form
  of Weissman's \(\tau\) and \(\chi\). The page of `WeissmanTwistData` compares these
  coefficients with Weissman's: they are indexed by the central weights
  \(Y_{Q,n}/Y^{sc}_{Q,n}\), and \(h\) is formed with the character `χ` of \(\mu_n(F)\) with
  values in \(k^\times\) instead of Weissman's signs in \(\mathbb{Z}^\times\).
- Theorem 3.16 (p. 112) states that \(\mathcal{O}(\Gamma_F) \otimes_{\tau, \chi}
  \mathcal{O}(\tilde{\mathbf G}^\vee)\) is a commutative Hopf algebra over \(\mathbb{Z}\).
  After it Weissman defines \({}^L\tilde{\mathbf G}^\vee\) as its spectrum, gives the Hopf
  algebra homomorphisms \(\mathcal{O}(\Gamma_F) \to \mathcal{O}(\Gamma_F) \otimes_{\tau, \chi}
  \mathcal{O}(\tilde{\mathbf G}^\vee) \to \mathcal{O}(\tilde{\mathbf G}^\vee)\),
  \(f \mapsto f \otimes 1\) and \(f \otimes a^\diamond \mapsto \epsilon(f)\, a^\diamond\), and
  the corresponding homomorphisms of group schemes \(\tilde{\mathbf G}^\vee \to
  {}^L\tilde{\mathbf G}^\vee \to \Gamma_F\). `galoisToWeissmanGaloisLGroupCoordinates` and
  `weissmanGaloisLGroupFibreOne` are these Hopf algebra homomorphisms in the present setting
  (`galoisToWeissmanGaloisLGroupCoordinates_apply`,
  `weissmanGaloisLGroupFibreOne_tensorEquiv_tmul`), and `dualGroupToWeissmanGaloisLGroup`,
  `weissmanGaloisLGroupToGalois` the homomorphisms of group schemes.

The construction differs from Weissman's as follows.

- It is over a field \(k\), with the character `χ : rootsOfUnity n F.Carrier →* kˣ`, where
  Weissman's is over \(\mathbb{Z}\). \(\mathcal{O}(\Gamma_F)_k\) consists of the \(k\)-valued
  locally constant functions; mathematically it is \(\mathcal{O}(\Gamma_F) \otimes_{\mathbb Z}
  k\), but the module does not state or prove a comparison with the base change of Weissman's
  group scheme to \(k\).
- \(F\) is a \(p\)-adic field, and the twists depend only on the central weights.
- The Hopf axioms are not verified by Weissman's cocycle computations: they come from the
  reduction in `ProfiniteDoubleTwist` to the finite-quotient double twists, whose axioms the
  Library proves. The antipode formula with \(\kappa_m\) is the explicit central one of
  `GroupAlgebraDoubleTwist`, not a formula quoted from the paper.
- Weissman writes the two homomorphisms as a sequence \(\tilde{\mathbf G}^\vee \to
  {}^L\tilde{\mathbf G}^\vee \to \Gamma_F\); the triviality of the composite, proved here, is
  also implied by the kernel statement of Proposition 3.17.

The module does not prove:

- that `dualGroupToWeissmanGaloisLGroup` is a closed immersion, or that it identifies
  \(G^\vee\) with the kernel of `weissmanGaloisLGroupToGalois` (Proposition 3.17, p. 112);
- that `weissmanGaloisLGroupToGalois` is faithfully flat (Proposition 3.17);
- that for \(n\) odd \({}^L G\) is the naïve L-group \(\Gamma_F \times G^\vee\) (stated on
  p. 104);
- any compatibility of `weissmanGaloisLGroupToWeissmanLGroup` with maps to \(\Gamma_F\) and
  \(E\), or a comparison with the Library's L-group in the form of Gan–Gao (`LocalLGroup`).
