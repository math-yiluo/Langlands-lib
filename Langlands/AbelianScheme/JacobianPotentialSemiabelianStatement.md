# Potential semiabelian reduction of Jacobians

`Langlands.AbelianScheme.JacobianPotentialSemiabelianStatement` says that
the Jacobian of a smooth proper geometrically connected curve over the
fraction field of a discrete valuation ring acquires semiabelian reduction
after a finite separable extension of the fraction field. It is the case of
Jacobians of the semiabelian reduction theorem, which the sources deduce
from the semistable reduction theorem for curves. The module states the
proposition and does not prove it.

## Statement

The universe is `u`. The data are:

- a discrete valuation ring `W` (`IsDiscreteValuationRing W`, a domain);
- a fraction field `L` of `W` (`IsFractionRing W L`);
- a scheme `C` with a morphism `c : C ⟶ Spec L` such that
  `IsSmoothProperCurve c`: `C` is a smooth proper geometrically connected
  curve over `L`;
- an abelian scheme `J` over `Spec L` and a morphism
  `F : pullback c c ⟶ J.X.left` from `C ×_L C` to `J` with
  `IsAlbanese c J F`: `F` vanishes on the diagonal and every `L`-morphism
  from `C ×_L C` to an abelian variety vanishing on the diagonal factors
  uniquely through `F` by a homomorphism.

Both predicates are defined in `Langlands/AbelianScheme/CurveAlbanese.lean`.

The conclusion is that there is a field `L'` with an `L`-algebra structure,
finite (`Module.Finite L L'`) and separable (`Algebra.IsSeparable L L'`)
over `L`, with the following property. For every discrete valuation ring
`W'` in universe `u` with algebra structures `W → W'`, `W' → L'` and
`W → L'` such that `IsLocalHom (algebraMap W W')`, `IsFractionRing W' L'`,
`IsScalarTower W W' L'` and `IsScalarTower W L L'`, there is a Néron model

`N : NeronModel W' L' ((baseChange (Spec.algebraMap L L')).obj J)`

of the base change of `J` to `L'` with `N.HasGeometricSemiabelianReduction`.
`NeronModel` is the structure of `Langlands/AbelianScheme/NeronModel.lean`,
and `NeronModel.HasGeometricSemiabelianReduction`, from
`Langlands/AbelianScheme/PotentialSemistableReductionStatement.lean`, says
that the identity component of the geometric special fibre, over the
algebraic closure of the residue field of `W'`, is an extension of an
abelian variety by a split torus.

The data and the conclusion have the form of the second property of
`Langlands.AbelianScheme.StrictHenselianPotentialSemiabelianCoverStatement`,
for a general discrete valuation ring `W`.

## The quantification over `W'`

The rings `W'` of the conclusion are the localizations of the integral
closure `W₁` of `W` in `L'` at its maximal ideals. Since `L'` is finite and
separable over `L`, `W₁` is a Dedekind domain, finite over `W`, with
fraction field `L'`, and its maximal ideals are the primes over the closed
point of `Spec W`. If `W'` is as above, it is integrally closed in `L'` and
contains the image of `W`, so it contains `W₁`; its maximal ideal meets `W₁`
in a maximal ideal `m` (it lies over the maximal ideal of `W` because
`W → W'` is local), and `W'` contains the discrete valuation ring `W₁_m`.
A subring of `L'` containing a discrete valuation ring with fraction field
`L'` is that ring or `L'`, and `W'` is not a field, so `W' = W₁_m`. So the
conclusion asks for semiabelian reduction at every point of `Spec W₁` over
the closed point of `Spec W`, which is the form of the sources.

## Relation to the sources

Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), registered as
`bosch-lutkebohmert-raynaud-1990-neron-models` (printed page `p` is PDF
page `p + 7`):

- §7.4, printed p. 181 (PDF p. 188): a smooth group scheme over a Dedekind
  scheme has semi-abelian reduction at a closed point `s` if the identity
  component of its fibre at `s` is an extension of an abelian variety by an
  affine torus; an abelian variety `A_K` has potential semi-abelian
  reduction at `s` if there is a finite Galois extension of `K` such that
  the Néron model of `A_K` over the normalization of `S` in it has
  semi-abelian reduction at all closed points over `s`. The Lean statement
  does not use this definition: its extension `L'` is only finite and
  separable, as in the curve theorem (§9.2, Theorem 7, below), which is the
  source of the witness.
- §7.4, discussion after Theorem 1, printed pp. 181–182 (PDF pp. 188–189):
  for the Jacobian `J_K = Pic⁰_{C_K/K}` of a smooth and proper curve `C_K`,
  the potential semistable reduction of curves (Artin and Winters) gives,
  after replacing `K` by a finite separable extension, a proper flat model
  `C` with at most ordinary double points in its geometric fibres; the
  relative Picard scheme `Pic⁰_{C/R}` is then the identity component of the
  Néron model of `J_K` and has semi-abelian reduction, "thus `J_K` has
  semi-abelian reduction".
- §9.2, Theorem 7 (Semi-stable Reduction Theorem, printed p. 246,
  PDF p. 253), after Deligne and Mumford and Artin and Winters: for a
  discrete valuation ring `R` with fraction field `K` and a proper, smooth,
  geometrically connected curve `X_K` over `K`, there are a finite separable
  extension `K'` of `K` and a semistable curve `X'` over the integral
  closure `R'` of `R` in `K'` with generic fibre `X_K ⊗_K K'`, and `X'` can
  be chosen regular.
- §9.7, Corollary 2 (printed p. 287, PDF p. 294): for a proper, flat and
  normal semistable curve over a discrete valuation ring with geometrically
  irreducible generic fibre, the Jacobian of the generic fibre has a Néron
  model whose identity component is `Pic⁰` of the curve; in particular it
  has semi-abelian reduction. §9.2, Example 8 (printed p. 246) shows that
  `Pic⁰` of a semistable curve over a field is an extension of an abelian
  variety by a torus.

Taking `K' = L'` from Theorem 7 and localizing the regular semistable model
`X'` over `R' = W₁` at each maximal ideal gives, by Corollary 2, a Néron
model of the Jacobian of `C_{L'}` over each `W'` with semi-abelian
reduction.

The translation to the Lean data:

- The pair `(J, F)` with `IsAlbanese c J F` is the Jacobian of `C`, as
  follows from Milne, *Jacobian varieties* (registered as
  `milne-jacobian-varieties-1986-author-2021`). The universal property
  determines the pair up to unique isomorphism, so it suffices that the
  Jacobian, with a suitable map `F`, has it.
  - If `C` has positive genus: §6 of Milne (PDF p. 19) assumes genus
    `g > 0` throughout, and there Proposition 6.4 and Remark 6.5
    (PDF pp. 20–21) construct the map `F : C × C → J` over the ground
    field, without a rational point, vanishing on the diagonal, and show
    that every map from `C × C` to an abelian variety vanishing on the
    diagonal factors uniquely through `F` by a homomorphism.
  - If `C` has genus zero: its Jacobian is zero (Milne §2, PDF p. 6,
    from the tangent space computation 2.1). The pair `(0, 0)` has the
    universal property. Over an algebraic closure `L̄` of `L` the curve
    becomes the projective line, so `C_{L̄} × C_{L̄}` is a rational
    variety, and every morphism from it to an abelian variety is constant
    (Milne, *Abelian varieties*, registered as
    `milne-abelian-varieties-1986-author-2022`, Corollary 3.9, PDF p. 6;
    equivalently, Corollary 2.5 writes such a morphism as a sum of
    morphisms from the factors and Corollary 3.8 makes each constant). A
    constant morphism vanishing on the diagonal is zero. A morphism over
    `L` that becomes zero over `L̄` is zero, so every diagonal-vanishing
    `L`-morphism `C × C → A` is zero, and it factors uniquely through `0`
    by the zero homomorphism.

  The Jacobian is related to the degree-zero Picard functor as follows.
  Milne's Theorem 1.1 (PDF p. 2) gives a morphism from the presheaf `P⁰_C`
  of degree-zero line bundles on `C × T` modulo pullbacks from `T` to `J`
  that is an isomorphism on every `T` with `C(T)` nonempty, and Remark 1.7
  (PDF p. 4) says that `J` represents the étale sheaf associated with
  `P⁰_C`. That representing scheme is `Pic⁰_{C/L}` of the sources. The
  sheaf commutes with extension of the base field, so the base change of
  `J` to `L'` is the Jacobian of `C_{L'}`.
- Semi-abelian reduction at a point is expressed on the geometric special
  fibre: the identity component of a smooth group scheme over the residue
  field is an extension of an abelian variety by a torus exactly when its
  base change to an algebraic closure is an extension of an abelian variety
  by a torus, which is split there.
- Néron models of the base change of `J` to `L'` over `W'` are the
  `NeronModel W' L' ...` of the Library.

Only the case of Jacobians is stated. The general semiabelian reduction
theorem for abelian varieties is
`Langlands.AbelianScheme.PotentialSemistableReductionStatement`; the
present statement does not depend on it.
