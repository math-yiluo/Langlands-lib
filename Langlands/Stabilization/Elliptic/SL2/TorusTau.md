# The relative Tamagawa factor of a quadratic norm-one torus

The module `Langlands.Stabilization.Elliptic.SL2.TorusTau` computes the factor
`Coefficient.tauOne` of the dual torus for a maximal torus that is isomorphic
to the norm-one torus of a quadratic extension. The main theorem is

```
Langlands.Stabilization.Elliptic.SL2.tauOne_eq_two
  (hd : ¬ IsSquare d) (κ : (schemeTorus d).toGrp ≅ H) (a : Choice F H)
  (ha : IsIso a.inclusion) :
  Coefficient.tauOne (Elliptic.torusAction a) (Elliptic.torusAction_open a) = 2
```

for a number field $F$, a non-square $d\in F$, a group scheme $H$ over $F$
isomorphic to the norm-one torus $T_d$ of $F[\eta]/(\eta^2-d)$
(`Endoscopy.EllipticSL2.schemeTorus d`), and a choice `a` of maximal torus
and derived cover of $H$ whose torus inclusion is an isomorphism. The helper
results are in the namespace `Langlands.Stabilization.Elliptic.SL2.TorusTau`.

## Mathematical content

Write $\Omega$ for the algebraic closure of $F$ and $\Gamma$ for
$\operatorname{Gal}(\Omega/F)$. For a module $M$ of geometric cocharacters
with Galois action $\rho$, the Library defines (module
`Langlands.Stabilization.Coefficient.Centre`)
$$\tau_1(\rho)=\frac{|\pi_0(\widehat T^{\Gamma})|}{|\ker^1(F,\widehat T)|},$$
where $\widehat T^{\Gamma}$ is the group `fixedDual ρ` of Galois-fixed
characters $M\to\mathbb C^\times$, $\pi_0$ its component group `Components ρ`,
and $\ker^1$ the kernel of localization `kerOne ρ` in degree-one continuous
cohomology. For the norm-one torus of a quadratic extension $K/F$, the
cocharacter module is $\mathbb Z$ and $\Gamma$ acts through
$\operatorname{Gal}(K/F)$ by the sign. Then
$\widehat T^{\Gamma}=\{\pm1\}$ has two components, and the localization
kernel is trivial because the action factors through a cyclic group. So
$\tau_1=2$. This is the dual-torus factor that the Library computes for the
norm-one torus inside $\mathrm{SL}_2$ in the module
[`Langlands.Stabilization.Elliptic.SL2.ComparisonProof`](ComparisonProof.md)
(`hasCoefficientFactors_of`); the present module needs no embedding into
$\mathrm{SL}_2$ and no preimage torus, only an isomorphism of the maximal
torus with the norm-one torus.

## Fixed characters of a sign action

Let $\Gamma$ be any group, $M$ an abelian group with a coordinate
$w:M\simeq\mathbb Z$, and $\rho$ a sign action for a subgroup $H$
(`ComparisonProof.IsSign H ρ`: trivial on $H$, by $-1$ outside $H$).

* `zpowCharacter w u` is the character $x\mapsto u^{w(x)}$ for a sign
  $u\in\mathbb Z^\times$, viewed in $\mathbb C^\times$ through `unitsSign`.
  `zpowCharacter_mem`: it is fixed, since $u^{-n}=u^n$.
* `apply_eq_generator_zpow`: a character $\kappa$ satisfies
  $\kappa(x)=\kappa(w^{-1}(1))^{w(x)}$.
* `exists_unitsSign_eq_generator`: if some element acts by $-1$, a fixed
  character has $\kappa(w^{-1}(1))^{-1}=\kappa(w^{-1}(1))$, so this value is
  $\pm1$.
* `signFixed_bijective` and `card_fixedDual_of_isSign`: for $H\neq\Gamma$,
  $u\mapsto$ `zpowCharacter w u` is a bijection from $\mathbb Z^\times$ onto
  the fixed characters, so there are exactly two of them.

## The factor for a quadratic sign action

`tauOne_eq_two_of_isSign`: let $\rho$ be an action of
$\operatorname{Gal}(\Omega/F)$ with open kernel on a module $M$ with a
coordinate $w:M\simeq\mathbb Z$, and suppose $\rho$ is the sign action for the
fixing subgroup $\Gamma_E$ of an intermediate field $E$ of degree two. Then
`tauOne ρ = 2`. The proof:

* $M$ is finitely generated, being isomorphic to $\mathbb Z$.
* The kernel of $\rho$ is $\Gamma_E$ (`IsSign.ker_eq` with $x_0=w^{-1}(1)$,
  `symm_one_ne_neg`).
* $\Gamma_E$ has index two (`SL2CoefficientProof.index_fixingSubgroup`), so it
  is a proper subgroup and there are two fixed characters.
* A finite group of fixed characters is its own component group
  (`ComparisonProof.card_components_of_finite`).
* The quotient by the kernel is cyclic
  (`SL2CoefficientProof.isCyclic_of_ker`), so the localization kernel has one
  element (`SL2CoefficientProof.kerOne_card_eq_one`).

## Tori isomorphic to the norm-one torus

Fix $d$ with `Fact (¬ IsSquare d)`, a commutative group scheme $T$ over $F$
and an isomorphism $e$ from $T$ to
`WeilGm.normOneCommGroupScheme (CommRingCat.of F) (Extension d)`. Write
$X_*(T)$ for the cocharacters of the base change of $T$ to $\Omega$, with the
Galois action `cocharacterLattice.galoisRepresentation F Ω T`.

* `comp_eq_iff_mem_fixingSubgroup`: an element $\sigma\in\Gamma$ fixes an
  embedding $i:F[\eta]/(\eta^2-d)\to\Omega$ exactly when it fixes its image
  field `i.fieldRange` pointwise.
* `finrank_fieldRange`: this image field has degree two over $F$
  (`AlgEquiv.ofInjectiveField` and `finrank_extension`).
* `coordinate d T e i` is the composite of composition with the base change
  of $e$, $X_*(T)\simeq X_*(T_d)$, and the coordinate
  `quadraticCoordinate` of the embedding $i$ on the cocharacters of the
  norm-one torus.
* `coordinate_galois`: composition with the base change of $e$ commutes with
  the Galois actions (`cocharacterLattice.galoisRepresentation_postcompose`),
  and `quadraticCoordinate_action` moves $\sigma$ onto the embedding, so the
  coordinate of $\sigma x$ is the coordinate of $x$ for the embedding
  $\sigma^{-1}\circ i$.
* `isSign_galoisRepresentation`: if $\sigma$ fixes $i$, so does
  $\sigma^{-1}$ (`symm_comp_eq_of_comp_eq`) and the coordinate is preserved.
  Otherwise $\sigma^{-1}\circ i$ is the other of the two embeddings
  (`symm_comp_ne_of_comp_ne`), whose coordinate is the negative
  (`quadraticCoordinate_of_ne`). By `isSign_of_coordinate` the Galois action
  on $X_*(T)$ is the sign action for the fixing subgroup of `i.fieldRange`.
* `tauOne_eq_two_of_iso`: choosing an embedding
  (`nonempty_extension_embeddings`), `tauOne_eq_two_of_isSign` gives
  `tauOne (cocharacterLattice.galoisRepresentation F Ω T) _ = 2`.

The lemmas `finrank_extension`, `nonempty_extension_embeddings`,
`quadraticCoordinate_of_ne`, `symm_comp_eq_of_comp_eq`,
`symm_comp_ne_of_comp_ne` and `unitsSign` are those of the module
[`Langlands.Stabilization.Elliptic.SL2.DualProof`](DualProof.md).

## The main theorem

In `tauOne_eq_two`, the torus inclusion of `a` is an isomorphism, so
`asIso a.inclusion ≪≫ κ.symm` identifies the group schemes underlying the
torus `a.torus` and the norm-one torus, and `CommGroupScheme.isoOfGroupIso`
makes it an isomorphism of commutative group schemes. Since
`Elliptic.torusAction a` is by definition
`cocharacterLattice.galoisRepresentation F Ω a.torus`,
`tauOne_eq_two_of_iso` applied to `a.torus` gives the value $2$. The
hypothesis `hd` supplies the instance `Fact (¬ IsSquare d)`.
