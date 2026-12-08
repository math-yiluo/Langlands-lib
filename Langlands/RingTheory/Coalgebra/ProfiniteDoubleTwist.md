# The central double twist of a Hopf algebra over a profinite group

The module `Langlands.RingTheory.Coalgebra.ProfiniteDoubleTwist` extends the central double
twist of `Langlands.RingTheory.Coalgebra.GroupAlgebraDoubleTwist` from functions on a finite
group \(E\) to locally constant functions on a compact totally disconnected group \(\Gamma\).
The twisting data still live on \(E\) and are pulled back along a homomorphism
\(\pi : \Gamma \to E\) with open kernel. The module defines the commutative algebra, the
comultiplication, counit and antipode, and proves that they form a Hopf algebra when the grading
is central. It also gives the linear isomorphism with
\(\mathrm{LC}(\Gamma, R) \otimes_R H\), the structure maps on pure tensors, and three algebra
homomorphisms: evaluation at the identity, the constant functions, and pull-back from the
double twist over \(E\). All declarations are in the namespace
`Langlands.RingTheory.GroupAlgebraComodule`.

## Conventions

As in `GroupAlgebraDoubleTwist`: \(R\) is a commutative ring, \(M\) an additive commutative
group, \(H\) a commutative \(R\)-Hopf algebra with a bialgebra homomorphism
`r : H →ₐc[R] AddMonoidAlgebra R M`, \(H_m\) is `weightSubmodule (coaction r).toLinearMap m`,
\(x_m\) is the component of weight \(m\) of \(x \in H\), and `IsCentral r` is the centrality
condition of `Langlands.RingTheory.Coalgebra.GroupAlgebraComodule`. \(E\) is a group and
`D : DoubleTwistDatum R M E` consists of the comultiplication twist \(\sigma_m(e_1, e_2)\),
the multiplication twist \(\tau_e(a, b)\) and their compatibility;
\(\kappa_m(e) = (\sigma_m(e^{-1}, e)\,\tau_e(-m, m))^{-1}\) is `D.antipodeScalar m e`.

\(\Gamma\) is a topological group (`[Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]`),
compact and totally disconnected (`[CompactSpace Γ] [TotallyDisconnectedSpace Γ]`) wherever
levels are used. `π : Γ →* E` is a homomorphism and `hπ : IsOpen (π.ker : Set Γ)`.
\(\mathrm{LC}(\Gamma, V)\) is Mathlib's `LocallyConstant Γ V`; for \(V = R\) it carries Mathlib's
pointwise ring structure.

## Declarations

### Pulling back twisting data and single fibres

- `DoubleTwistDatum.comap D f`, for a group homomorphism `f : E' →* E`, is the twisting datum on
  \(E'\) with \(\sigma'_m(a, b) = \sigma_m(f a, f b)\) and \(\tau'_e = \tau_{f e}\) (`@[simps]`);
  `DoubleTwistDatum.comap_antipodeScalar`: its antipode scalar at \(e\) is \(\kappa_m(f e)\).
- For the double twist `DoubleTwist r D` over a group \(E\) with decidable equality (finite
  where sums occur): `evalFibre_comp_ofFibre` (\(\mathrm{ev}_a \circ \iota_e\) is the identity if
  \(e = a\) and \(0\) otherwise); `evalFibre_doubleTwistAntipode`
  (\(S(F)(e) = S_H(\sum_m \kappa_m(e) F(e^{-1})_m)\));
  `map_evalFibre_doubleTwistComul`
  (\((\mathrm{ev}_a \otimes \mathrm{ev}_b)(\Delta F) = \Delta_H(\sum_m \sigma_m(a, b)\, F(ab)_m)\));
  `eq_sum_map_evalFibre` (\(s = \sum_{a, b} (\iota_a \otimes \iota_b)(\mathrm{ev}_a \otimes
  \mathrm{ev}_b)(s)\) for \(s\) in the tensor square) and `tensor_eq_zero_of_map_evalFibre`
  (an element of the tensor square all of whose evaluations \((\mathrm{ev}_a \otimes
  \mathrm{ev}_b)(s)\) vanish is \(0\)).

### Levels

- `isLocallyConstant_of_mul_mem`: a function on \(\Gamma\) that is constant on the cosets
  \(gU\) of an open subgroup \(U\) is locally constant; `isLocallyConstant_of_isOpen_ker`:
  \(\pi\) is locally constant.
- `Level π` is the type of open normal subgroups \(U\) of \(\Gamma\) with \(U \le \ker \pi\);
  `Level.Quotient U` is \(\Gamma/U\), finite (an instance) when \(\Gamma\) is compact, with the
  `Fintype` structure `Level.fintype U` and decidable equality `Level.decidableEq U` chosen by
  choice (abbreviations used as local instances). `levelHom U : Γ/U →* E` is induced by \(\pi\)
  (`levelHom_mk`), and `Level.inf U V` is \(U \cap V\).
- `Level.IsInvariant U f` says that \(f(gu) = f(g)\) for \(u \in U\), with `inf_left`,
  `inf_right`, `apply_out` (value at the chosen representative of a coset),
  `Level.isInvariant_comp_mk` and `Level.isLocallyConstant_comp_mk` for functions on \(\Gamma/U\).
- `exists_level_isInvariant π hπ`: every locally constant function on \(\Gamma\) is invariant
  under some level.
- For an \(R\)-module \(V\): `inflateLevel V U : (Γ/U → V) →ₗ[R] LocallyConstant Γ V`
  (\(\bar f \mapsto \bar f \circ (\Gamma \to \Gamma/U)\)), `restrictLevel V U`
  (\(F \mapsto (q \mapsto F(q^{\mathrm{out}}))\)) and `projLevel U` (their composite), with
  `inflateLevel_apply`, `restrictLevel_apply`, `restrictLevel_inflateLevel`,
  `inflateLevel_restrictLevel` (for \(U\)-invariant \(F\)), `projLevel_of_isInvariant`,
  `projLevel_projLevel_inf_left` and `projLevel_projLevel_inf_right`.
- `exists_level_tensor hπ` and `exists_level_tensor₂ hπ`: every element of
  \(\mathrm{LC}(\Gamma, V) \otimes N\), respectively
  \(\mathrm{LC}(\Gamma, V) \otimes \mathrm{LC}(\Gamma, V')\), is fixed by `projLevel U` in its
  locally constant factors for some level \(U\).

### Locally constant functions and tensor products

- `tensorToLocallyConstant R V : LocallyConstant Γ R ⊗[R] V →ₗ[R] LocallyConstant Γ V` is
  \(f \otimes v \mapsto (\gamma \mapsto f(\gamma)\, v)\) (`tensorToLocallyConstant_tmul`);
  `tensorToLocallyConstant_map_inflateLevel` describes it at a level through
  `TensorProduct.piScalarRight`; `tensorToLocallyConstant_injective hπ` and
  `tensorToLocallyConstant_surjective hπ`.
- `locallyConstantTensorEquiv R Γ V : LocallyConstant Γ R ⊗[R] V ≃ₗ[R] LocallyConstant Γ V`,
  for compact totally disconnected \(\Gamma\) and any \(R\)-module \(V\), is this map as a linear
  isomorphism; `locallyConstantTensorEquiv_tmul` gives its value on \(f \otimes v\).

### The double twist over \(\Gamma\)

- `ProfiniteDoubleTwist r D π hπ` is the type `LocallyConstant Γ H` with the pointwise
  additive group and \(R\)-module structure, a coercion to functions \(\Gamma \to H\),
  `toLocallyConstant` (the identity as a linear isomorphism), `ext`, `add_apply`, `smul_apply`,
  `zero_apply`.
- The instances `CommRing` and `Algebra R` use the fibrewise twisted product
  \[
  (F \star G)(\gamma) = \sum_{a, b} \tau_{\pi\gamma}(a, b)\, F(\gamma)_a\, G(\gamma)_b
  \]
  (`mul_apply`, which writes it as `twistMul (coaction r) τ_{π γ}`) and the constant function
  \(1\) (`one_apply`).
- `evalAt g` is evaluation at \(g\); `evalPair` is the linear map from the tensor square to
  \(\Gamma \to \Gamma \to H \otimes H\), \(F \otimes G \mapsto ((\gamma_1, \gamma_2) \mapsto
  F(\gamma_1) \otimes G(\gamma_2))\) (`evalPair_apply`, `evalPair_tmul`);
  `evalPair_injective`: it is injective.
- `inflate U : DoubleTwist r (D.comap (levelHom U)) →ₐ[R] ProfiniteDoubleTwist r D π hπ` is
  inflation from the double twist over \(\Gamma/U\), an algebra homomorphism (`inflate_apply`,
  `evalAt_comp_inflate`, `evalPair_map_inflate`); `restrict U` is restriction to \(\Gamma/U\),
  with `inflate_restrict` (for \(U\)-invariant \(F\)) and `map_inflate_restrict`;
  `exists_level`: every element is invariant under some level.
- `comul` is the comultiplication. `evalPair_comul` characterizes it:
  \[
  \mathrm{evalPair}(\Delta F)(\gamma_1, \gamma_2)
    = \Delta_H\Bigl(\sum_m \sigma_m(\pi\gamma_1, \pi\gamma_2)\, F(\gamma_1\gamma_2)_m\Bigr).
  \]
  The auxiliary `comulValue F γ₁ γ₂` is the right-hand side and `comulAux` the value before
  linearity is proved (`evalPair_comulAux`, `evalPair_map_inflate_doubleTwistComul`).
  `comul_comp_inflate`: \(\Delta \circ \mathrm{inflate}_U = (\mathrm{inflate}_U \otimes
  \mathrm{inflate}_U) \circ\) `doubleTwistComul`.
- `counit` is \(F \mapsto \varepsilon_H(F(1))\) (`counit_apply`); `counit_comp_inflate`:
  \(\varepsilon \circ \mathrm{inflate}_U = \)`doubleTwistCounit`.
- `antipode` is \(F \mapsto (\gamma \mapsto S_H(\sum_m \kappa_m(\pi\gamma)\,
  F(\gamma^{-1})_m))\) (`antipode_apply`, with the auxiliary `antipodeAux`);
  `antipode_comp_inflate`: \(S \circ \mathrm{inflate}_U = \mathrm{inflate}_U \circ\)
  `doubleTwistAntipode`.
- `isHopfExhaustion` (assuming `[Fact (IsCentral r)]`): the inflations from all levels, with
  the Hopf algebra structures on the double twists over \(\Gamma/U\) given by the Library's
  theorems `doubleTwistCoalgebraStatement`, `doubleTwistBialgebra` and
  `doubleTwistAntipodeStatement`, satisfy `HopfAlgebra.IsHopfExhaustion` of
  `Langlands.RingTheory.HopfAlgebra.Exhaustion` with `comul`, `counit` and `antipode`.
- `hopfAlgebra r D π hπ hr : HopfAlgebra R (ProfiniteDoubleTwist r D π hπ)`, for
  `hr : IsCentral r`, is the resulting Hopf algebra structure (a definition, not an instance);
  `hopfAlgebra_comul`, `hopfAlgebra_counit` and `hopfAlgebra_antipode` identify its maps with
  `comul`, `counit` and `antipode`.

### Pure tensors

- `tensorEquiv r D π hπ : LocallyConstant Γ R ⊗[R] H ≃ₗ[R] ProfiniteDoubleTwist r D π hπ` is
  `locallyConstantTensorEquiv` followed by `toLocallyConstant.symm`; `tensorEquiv_tmul`:
  `tensorEquiv r D π hπ (f ⊗ₜ x) g = f g • x`.
- `twistFunction D π hπ a b` is the locally constant function
  \(\gamma \mapsto \tau_{\pi\gamma}(a, b)\), and `antipodeFunction D π hπ m` is
  \(\gamma \mapsto \kappa_m(\pi\gamma)\) (with `_apply` lemmas).
- For \(f, g \in \mathrm{LC}(\Gamma, R)\), \(x \in H_m\), \(y \in H_{m'}\), writing
  \(f \otimes x\) for `tensorEquiv r D π hπ (f ⊗ₜ x)`:
  - `tensorEquiv_tmul_mul_tensorEquiv_tmul`:
    \((f \otimes x)(g \otimes y) = (\tau(m, m')\, f\, g) \otimes xy\), with
    \(\tau(m, m') = \) `twistFunction D π hπ m m'`;
  - `evalPair_comul_tensorEquiv_tmul`:
    \(\mathrm{evalPair}(\Delta(f \otimes x))(\gamma_1, \gamma_2) =
    \sigma_m(\pi\gamma_1, \pi\gamma_2)\, f(\gamma_1\gamma_2)\, \Delta_H(x)\);
  - `counit_tensorEquiv_tmul`: \(\varepsilon(f \otimes x) = f(1)\, \varepsilon_H(x)\) (for any
    \(x \in H\));
  - `antipode_tensorEquiv_tmul`: \(S(f \otimes x) = (\kappa_m \cdot (f \circ \mathrm{inv}))
    \otimes S_H(x)\), with \(\kappa_m = \)`antipodeFunction D π hπ m` and
    \(f \circ \mathrm{inv}\) written `f.comap ⟨fun g => g⁻¹, continuous_inv⟩`.

### Evaluation at the identity, constants and pull-back

- `fibreOne r D π hπ : ProfiniteDoubleTwist r D π hπ →ₐ[R] H` is \(F \mapsto F(1)\)
  (`fibreOne_apply`); `map_fibreOne_comul`: \((\mathrm{fibreOne} \otimes
  \mathrm{fibreOne})(\Delta F) = \Delta_H(F(1))\); `counit_eq_counit_comp_fibreOne`:
  \(\varepsilon = \varepsilon_H \circ \mathrm{fibreOne}\).
- `constMap r D π hπ : LocallyConstant Γ R →ₐ[R] ProfiniteDoubleTwist r D π hπ` is
  \(f \mapsto f \otimes 1 = (\gamma \mapsto f(\gamma) \cdot 1)\) (`constMap_apply`), an algebra
  homomorphism from the pointwise ring; `evalPair_comul_constMap`:
  \(\mathrm{evalPair}(\Delta(f \otimes 1))(\gamma_1, \gamma_2) = f(\gamma_1\gamma_2)\,
  (1 \otimes 1)\); `counit_constMap`: \(\varepsilon(f \otimes 1) = f(1)\).
- `pullback r D π hπ : DoubleTwist r D →ₐ[R] ProfiniteDoubleTwist r D π hπ` is
  \(F \mapsto F \circ \pi\) (`pullback_apply`: its value at \(g\) is `evalFibre r D (π g) F`);
  `comul_pullback` (for finite \(E\) with decidable equality):
  \(\Delta(F \circ \pi) = (\mathrm{pullback} \otimes \mathrm{pullback})(\)`doubleTwistComul r D F`\()\);
  `counit_pullback`: \(\varepsilon(F \circ \pi) = \)`doubleTwistCounit r D F`;
  `fibreOne_pullback`: \((F \circ \pi)(1) = F(1)\).

## Proofs

- Levels. `exists_level_isInvariant` applies
  `Langlands.ProfiniteCohomology.exists_openNormalSubgroup_pi_of_isLocallyConstant` (in
  `Langlands.Cohomology.Profinite.OpenNormal`) to obtain an open normal subgroup under which
  the function is invariant, and intersects it with \(\ker \pi\). The quotient \(\Gamma/U\) is
  finite because \(U\) is open in the compact group \(\Gamma\)
  (`Subgroup.quotient_finite_of_isOpen`).
- Tensor products. `exists_level_tensor` and `exists_level_tensor₂` go by induction on the
  tensor: a pure tensor is fixed at a level under which its factors are invariant, and a sum at
  the intersection of the two levels, by `projLevel_projLevel_inf_left` and `_right`. For
  injectivity of `tensorToLocallyConstant`, a tensor \(t\) fixed at the level \(U\) is the image
  of a tensor \(s\) over \((\Gamma/U \to R) \otimes V\). On such tensors
  `tensorToLocallyConstant` is the isomorphism
  \((\Gamma/U \to R) \otimes V \simeq (\Gamma/U \to V)\) of Mathlib (`TensorProduct.comm`
  followed by `TensorProduct.piScalarRight`) followed by the injective inflation, so \(t = 0\)
  when its image vanishes. Surjectivity: a locally constant \(F\) is invariant under some level
  and is the image of the preimage of its restriction under that isomorphism. For
  `locallyConstantTensorEquiv` the homomorphism is the trivial one \(\Gamma \to\) `Unit`, whose
  kernel is \(\Gamma\).
- The algebra. The twisted product of two locally constant functions is locally constant
  because it factors through the locally constant map
  \(\gamma \mapsto (\pi\gamma, F(\gamma), G(\gamma))\). The ring axioms are checked at each
  \(\gamma\), where they are the associativity, unit laws, bilinearity and commutativity of
  `twistMul` for the symmetric normalized cocycle \(\tau_{\pi\gamma}\)
  (`twistMul_assoc`, `one_twistMul`, `twistMul_one`, `twistMul_comm` of
  `Langlands.RingTheory.Coalgebra.GroupAlgebraCocycleTwist`).
- `evalPair_injective`. A tensor \(t\) with \(\mathrm{evalPair}(t) = 0\) is fixed at some level
  \(U\) in both factors (`exists_level_tensor₂`), hence is the image under
  \(\mathrm{inflate}_U \otimes \mathrm{inflate}_U\) of its restriction \(s\). All evaluations
  \((\mathrm{ev}_a \otimes \mathrm{ev}_b)(s)\) on \(\Gamma/U\) are values of
  \(\mathrm{evalPair}(t)\), hence \(0\), and `tensor_eq_zero_of_map_evalFibre` gives \(s = 0\).
- The comultiplication of \(F\) is defined as
  \((\mathrm{inflate}_U \otimes \mathrm{inflate}_U)(\)`doubleTwistComul`\((\mathrm{restrict}_U F))\)
  at a level \(U\) chosen by choice under which \(F\) is invariant. By
  `map_evalFibre_doubleTwistComul` and `evalPair_map_inflate` its image under `evalPair` is the
  formula of `evalPair_comul`, which does not mention \(U\). Additivity, \(R\)-linearity and
  `comul_comp_inflate` (at an arbitrary level) follow from this formula and `evalPair_injective`.
  `counit_comp_inflate` holds by definition, and `antipode_comp_inflate` is checked pointwise
  with `evalFibre_doubleTwistAntipode`, `DoubleTwistDatum.comap_antipodeScalar` and
  `levelHom_mk`.
- `isHopfExhaustion`: any two elements are invariant under a common level (the intersection of
  their levels), hence lie in the range of one inflation (`inflate_restrict`); the
  compatibilities are the three `_comp_inflate` lemmas. `hopfAlgebra` is then
  `HopfAlgebra.hopfAlgebraOfExhaustion`, so the Hopf axioms are inherited from the double twists
  over the finite quotients \(\Gamma/U\), whose axioms the Library proves for central \(r\).
- Pure tensors. On \(x \in H_m\), `weightScale` is multiplication by the coefficient at \(m\)
  (`weightScale_of_mem`) and `twistMul` of \(x \in H_m\), \(y \in H_{m'}\) is
  \(\tau(m, m')\, xy\) (`twistMul_of_mem`); the four formulas follow pointwise from `mul_apply`,
  `evalPair_comul`, `counit_apply` and `antipode_apply`.
- `fibreOne` is multiplicative because \(\tau_1 = 1\) and the twisted product with the constant
  cocycle \(1\) is the product of \(H\) (`twistMul_one_cocycle`); `map_fibreOne_comul` is
  `evalPair_comul` at \((1, 1)\) with \(\sigma_m(1, 1) = 1\) and `weightScale_one`. `constMap`
  is multiplicative by the product formula for pure tensors with \(1 \in H_0\) and
  \(\tau_e(0, 0) = 1\); its comultiplication uses \(\sigma_0 = 1\) and \(\Delta_H(1) = 1 \otimes
  1\). `pullback` is multiplicative by definition of the products (both are fibrewise with
  \(\tau_{\pi\gamma}\)); `comul_pullback` follows from `evalPair_injective`, `evalPair_comul`
  and `map_evalFibre_doubleTwistComul` at \((\pi\gamma_1, \pi\gamma_2)\).

## Relation to the literature

M. H. Weissman, *Split metaplectic groups and their L-groups*, J. reine angew. Math. 696 (2014),
89–141, registered as `weissman-2014-split-metaplectic-groups`; page numbers are the printed
ones.

In §3.1.2 (pp. 103–104) Weissman writes \(\Gamma_F = \operatorname{Gal}(\bar F/F) = \varprojlim
\operatorname{Gal}(L/F)\) over the finite Galois extensions \(L/F\), writes
\(\mathcal{O}(\operatorname{Gal}(L/F))\) for the ring of functions \(\operatorname{Gal}(L/F) \to
\mathbb{Z}\) and \(\mathcal{O}(\Gamma_F)\) for their direct limit, a commutative Hopf algebra over
\(\mathbb{Z}\). He identifies \(\mathcal{O}(\Gamma_F) \otimes_{\mathbb Z} \mathcal{O}(\Gamma_F)\)
with \(\mathcal{O}(\Gamma_F \times \Gamma_F)\) by \([f \otimes g](\gamma_1, \gamma_2) =
f(\gamma_1) g(\gamma_2)\), and gives the comultiplication as
\([\Delta f](\gamma_1, \gamma_2) = f(\gamma_1 \gamma_2)\). In §§3.2–3.4 (pp. 105–112) he twists
the Hopf algebra \(\mathcal{O}(\Gamma_F) \otimes \mathcal{O}(\tilde G^\vee)\) by a coalgebra
twist \(\tau\) with values in \(\mathcal{O}(\Gamma_F \times \Gamma_F)\) and an algebra twist
\(\chi\) with values in \(\mathcal{O}(\Gamma_F)\); Theorem 3.16 (p. 112) states that the
double twist \(\mathcal{O}(\Gamma_F) \otimes_{\tau,\chi} \mathcal{O}(\tilde G^\vee)\) is a
commutative Hopf algebra over \(\mathbb{Z}\). The page of `GroupAlgebraDoubleTwist` describes
these constructions and the central, finite-quotient special case treated there.

This module removes the restriction that the functions on the group factor through the finite
quotient \(E\); the twists still do. Its elements are the locally constant functions
\(\Gamma \to H\) on a compact totally disconnected group, which for a profinite \(\Gamma\) such
as \(\Gamma_F\) are the functions factoring through some finite quotient \(\Gamma/U\) by an open
normal subgroup: the direct limit over the finite quotients, as in Weissman's
\(\mathcal{O}(\Gamma_F)\), but over an arbitrary commutative base ring \(R\). The isomorphism
`tensorEquiv` identifies \(\mathrm{LC}(\Gamma, R) \otimes_R H\) with these functions by
\(f \otimes x \mapsto (\gamma \mapsto f(\gamma)\, x)\), and the formula `evalPair_comul`
evaluates comultiplications at pairs \((\gamma_1, \gamma_2)\), which corresponds to Weissman's
identification of \(\mathcal{O}(\Gamma_F) \otimes \mathcal{O}(\Gamma_F)\) with
\(\mathcal{O}(\Gamma_F \times \Gamma_F)\). For \(x\) of weight \(m\),
`evalPair_comul_tensorEquiv_tmul` gives \(\Delta(f \otimes x)(\gamma_1, \gamma_2) =
\sigma_m(\pi\gamma_1, \pi\gamma_2)\, f(\gamma_1\gamma_2)\, \Delta_H(x)\): Weissman's untwisted
comultiplication \(f(\gamma_1\gamma_2)\, \Delta_H(x)\), multiplied by the coalgebra twist, in
the central form described on the page of `GroupAlgebraDoubleTwist`. Likewise the product of
pure tensors is twisted by the function \(\gamma \mapsto \tau_{\pi\gamma}(m, m')\), the central
form of \(\chi\), and the counit is \(f(1)\, \varepsilon_H(x)\), Weissman's
\(\varepsilon \otimes \varepsilon\). After Theorem 3.16 (p. 112) Weissman gives Hopf algebra
homomorphisms \(\mathcal{O}(\Gamma_F) \to \mathcal{O}(\Gamma_F) \otimes_{\tau,\chi}
\mathcal{O}(\tilde G^\vee) \to \mathcal{O}(\tilde G^\vee)\), \(f \mapsto f \otimes 1\) and
\(f \otimes a^\circ \mapsto \varepsilon(f)\, a^\circ\) for \(a^\circ\) in his basis of
\(\mathcal{O}(\tilde G^\vee)\). The algebra homomorphisms `constMap` and `fibreOne` of this
module are these maps in the present setting: `constMap f` is \(f \otimes 1\), and on a pure
tensor \(f \otimes x\) `fibreOne` gives \(f(1)\, x = \varepsilon(f)\, x\). For `fibreOne` the
module proves compatibility with the comultiplications and counits (`map_fibreOne_comul`,
`counit_eq_counit_comp_fibreOne`); for `constMap` it computes the comultiplication and counit
of `constMap f` (`evalPair_comul_constMap`, `counit_constMap`). It does not define a coalgebra
structure on \(\mathrm{LC}(\Gamma, R)\).

The proof of the Hopf axioms is not Weissman's. Instead of verifying cocycle conditions over
\(\Gamma\), the module reduces every axiom to the double twists over the finite quotients
\(\Gamma/U\) through the inflations, whose axioms the Library proves, and the formula for the
antipode is the explicit one of `GroupAlgebraDoubleTwist` with \(\kappa_m(\pi\gamma)\) (derived
for the central case, not quoted from the paper, which gives the antipode through the
convolution-inverse of \(\chi\)). The module makes no claim about Weissman's specific cocycles
of Constructions 3.7, 3.11 and 3.15, and contains no instance of the construction for
\(\Gamma_F\).
