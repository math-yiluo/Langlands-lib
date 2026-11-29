# Tate quotients of abelian varieties with potentially semiabelian reduction

`Langlands.AbelianScheme.StrictHenselianPotentialSemiabelianCoverStatement`
says that every abelian variety over the fraction field of a strictly
Henselian discrete valuation ring receives a homomorphism from an abelian
variety with potentially semiabelian reduction which is surjective on
rational `ℓ`-adic Tate modules. In the sources the covering abelian variety
is a Jacobian: the statement combines the theorem that every abelian variety
over an infinite field is a quotient of a Jacobian with the semistable
reduction theorem for curves. The module states the proposition and does
not prove it.

## Statement

The universe is `u`. The data are:

- a discrete valuation ring `W` that is a `HenselianLocalRing` with
  separably closed residue field (`IsSepClosed (ResidueField W)`), that is,
  a strictly Henselian discrete valuation ring;
- a fraction field `L` of `W` (`IsFractionRing W L`);
- an abelian scheme `A` over `Spec L`, that is, an abelian variety over
  `L`.

The conclusion is that there are an abelian scheme `J` over `Spec L` and a
homomorphism `f : J ⟶ A` of abelian schemes with the two following
properties.

1. For every natural number `ℓ` with `Fact ℓ.Prime` and `IsUnit (ℓ : W)`,
   every algebraically closed field `Ω` in universe `u` and every geometric
   point `s : Spec Ω ⟶ Spec L`, the map
   `Tate.PrimeAdic.rationalMap (Over.mk s) ℓ f`, the `ℚ_ℓ`-linear map
   `V_ℓ(J) → V_ℓ(A)` induced by `f` on the rational `ℓ`-adic Tate modules
   at `s` (from `Langlands/AbelianScheme/Tate/AbelianPrimeAdic.lean`), is
   surjective.
2. There is a field `L'` with an `L`-algebra structure such that `L'` is a
   finite (`Module.Finite L L'`) and separable (`Algebra.IsSeparable L L'`)
   extension of `L`, with the following property. For every discrete
   valuation ring `W'` in universe `u` with algebra structures `W → W'`,
   `W' → L'` and `W → L'` such that `IsLocalHom (algebraMap W W')`,
   `IsFractionRing W' L'`, `IsScalarTower W W' L'` and
   `IsScalarTower W L L'`, there is a Néron model
   `N : NeronModel W' L' ((baseChange (Spec.algebraMap L L')).obj J)` of
   the base change of `J` to `L'` with `N.HasGeometricSemiabelianReduction`.

`NeronModel` is the structure of `Langlands/AbelianScheme/NeronModel.lean`:
a commutative group scheme over `Spec W'` with the Néron property and an
isomorphism of its generic fibre with the given abelian variety.
`NeronModel.HasGeometricSemiabelianReduction`, from
`Langlands/AbelianScheme/PotentialSemistableReductionStatement.lean`, says
that the identity component of the geometric special fibre, over the
algebraic closure of the residue field of `W'`, is an extension of an
abelian variety by a split torus.

## The quantification over `W'`

Property 2 is asked of every discrete valuation ring `W'` with fraction
field `L'` and a local homomorphism `W → W'` compatible with
`W → L → L'`. There is exactly one such ring up to isomorphism, the
integral closure `W₁` of `W` in `L'`:

- Since `L'` is finite separable over `L` and `W` is a Henselian discrete
  valuation ring, `W₁` is a discrete valuation ring with fraction field
  `L'`.
- If `W'` is as above, then `W'` is integrally closed in `L'` and contains
  the image of `W`, so it contains `W₁`. A subring of `L'` containing the
  discrete valuation ring `W₁` is `W₁` or `L'`, and `W'` is not a field, so
  `W' = W₁` as subrings of `L'`.

So the statement asks for a Néron model with semiabelian reduction over the
integral closure of `W` in `L'`, which is the form of the sources below.

## Relation to the sources

The statement combines three results.

- Milne, *Jacobian Varieties* (Arithmetic Geometry, Storrs 1984, Springer
  1986; author revision 2021), §10, Theorem 10.1 (PDF pp. 33-35): for every
  abelian variety `A` over an infinite field `k` there are a Jacobian
  variety `J` and a surjective homomorphism `J → A`. The proof takes for
  `J` the Jacobian of a smooth geometrically connected curve `C` cut out on
  `A` by linear sections (Bertini). The fraction field `L` of a discrete
  valuation ring is infinite, since the powers of a uniformizer are
  pairwise distinct. Remark 10.4(b) observes that the map `T_ℓ J → T_ℓ A`
  induced by `J → A` is surjective for such a curve. In any case a
  surjective homomorphism `J → A` of abelian varieties gives a surjective
  map `V_ℓ(J) → V_ℓ(A)`: by Poincaré reducibility (Milne, *Abelian
  Varieties*, §12, Proposition 12.1) there is an abelian subvariety `B` of
  `J` such that `B → A` is an isogeny, and an isogeny induces an
  isomorphism on rational Tate modules for `ℓ` invertible in `L`.
- Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), §9.2, Theorem 7
  (Semi-stable Reduction Theorem, printed p. 246, PDF p. 253), after
  Deligne and Mumford and Artin and Winters: for a discrete valuation ring
  `R` with fraction field `K` and a proper smooth geometrically connected
  curve `X_K` over `K`, there are a finite separable extension `K'` of `K`
  and a semistable curve `X'` over the integral closure `R'` of `R` in `K'`
  with generic fibre `X_K ⊗_K K'`; `X'` can be chosen regular.
- Bosch, Lütkebohmert and Raynaud, §9.7, Corollary 2 (printed p. 287,
  PDF p. 294): for a proper, flat, normal semistable curve `X` over a
  discrete valuation ring with geometrically irreducible generic fibre, the
  Jacobian of the generic fibre has a Néron model `J` whose identity
  component is `Pic⁰_{X/S}`, and `J` has semiabelian reduction. By §9.2,
  Example 8 (printed p. 246), `Pic⁰` of a semistable curve over a field is
  an extension of an abelian variety by a torus. §9.6, Remark 13 (printed
  p. 273, PDF p. 280) describes this route: apply the semistable reduction
  theorem and obtain a semiabelian Néron model of the Jacobian after
  replacing `R` by its integral closure in a finite extension of `K`.

The translation to the Lean data is as follows.

- The Jacobian of `C` commutes with extension of the base field, so the
  base change of `J` to `L'` is the Jacobian of `C ⊗_L L'`, to which the
  results of Bosch, Lütkebohmert and Raynaud apply over the integral
  closure of `W` in `L'`.
- Over the algebraic closure of the residue field a torus is split, so the
  semiabelian reduction of the Néron model gives
  `HasGeometricSemiabelianReduction`.
- The Lean statement keeps only what the sources give about `J` that is
  used for Tate modules and reduction: the surjectivity of `f` on rational
  `ℓ`-adic Tate modules and potentially semiabelian reduction over a finite
  separable extension. It does not say that `J` is a Jacobian.

The proposition with `J = A` and `f` the identity is a form of
Grothendieck's potential semistable reduction theorem, SGA 7 I, Exposé IX,
Théorème 3.6, which is stated in
`Langlands/AbelianScheme/PotentialSemistableReductionStatement.lean` (the
proposition `PotentialSemistableReductionStatement`, with a finite
extension of discrete valuation rings in place of the integral closure).
In SGA 7 IX, Théorème 3.6 is deduced through the criterion 3.5 from
Corollaire 3.7, the unipotence of echelon two of an open subgroup of
inertia on the Tate module, so it cannot serve to prove 3.7. SGA 7 proves
3.7 through the isomorphism `H¹(A_K̄, ℤ_ℓ) ≅ Hom(T_ℓ(A(K̄)), ℤ_ℓ)` and the
corresponding assertion for the inertia action on `H¹`, which the text
refers to an earlier exposé, where it is proved with resolution of
singularities of excellent schemes of dimension 2. The present proposition
gives another input for 3.7, through curves, their Jacobians and the
semistable reduction theorem for curves.
