# Semiabelian group models of Jacobians of curves with semistable models

`Langlands.AbelianScheme.SemistableJacobianSemiabelianModelStatement` says
that if a smooth proper geometrically connected curve over the fraction field
of a discrete valuation ring is the generic fibre of a normal semistable
curve, then its Jacobian has a smooth, separated, quasi-compact commutative
group model with semiabelian geometric special fibre. The module states the
proposition and does not prove it.

## Statement

The universe is `u`. The data and hypotheses are those of
`Langlands.AbelianScheme.SemistableJacobianNeronStatement`
(`Langlands/AbelianScheme/SemistableJacobianNeronStatement.lean`):

- a discrete valuation ring `V` (`IsDiscreteValuationRing V`, a domain)
  with fraction field `K` (`IsFractionRing V K`);
- a scheme `X` with `x : X ⟶ Spec V` such that `IsSemistableCurve x`
  (`Langlands/AbelianScheme/SemistableCurve.lean`), with `X` normal
  (`Langlands.AlgebraicGeometry.HasNormalStalks X`);
- a scheme `C` with `c : C ⟶ Spec K` and `i : C ⟶ X` such that
  `IsPullback i c x (Spec.algebraMap V K)`, so that `C` is the generic fibre
  of `X`;
- `IsSmoothProperCurve c`, and an abelian scheme `J` over `Spec K` with
  `F : C ×_K C ⟶ J` such that `IsAlbanese c J F`
  (`Langlands/AbelianScheme/CurveAlbanese.lean`), so that `J` is the
  Jacobian of `C`.

The conclusion is that there is a commutative group scheme
`G : CommGroupScheme (Spec V)` such that

- the structure morphism `G.X.hom` is smooth, separated and quasi-compact;
- `J` is isomorphic, as a commutative group scheme over `Spec K`, to the
  generic fibre of `G` (its base change along
  `NeronModelInfra.specGenericFibreInclusion V K`);
- `G.HasGeometricSemiabelianReduction`
  (`Langlands/AbelianScheme/GroupSchemeSemiabelianReduction.lean`): the
  identity component of the fibre of `G` over the algebraic closure `k̄` of
  the residue field `k` of `V` is an extension of an abelian variety by a
  split torus.

## Relation to the sources

Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), registered as
`bosch-lutkebohmert-raynaud-1990-neron-models` (printed page `p` is PDF page
`p + 7`).

- §9.2, Definition 6 (printed pp. 245–246, PDF pp. 252–253): a semi-stable
  curve of genus `g` over a scheme `S` is a proper flat morphism whose
  geometric fibres are reduced, connected, one-dimensional, have only
  ordinary double points as singularities, and have `dim H¹(X_s̄, 𝒪) = g`.
- §9.4, Theorem 1 (Deligne; printed p. 259, PDF p. 266): for a semi-stable
  curve `X → S` locally of finite presentation, `Pic_{X/S}` is a smooth
  algebraic space over `S`, and its identity component `Pic⁰_{X/S}` is a
  smooth separated `S`-scheme, which is semi-abelian.
- §9.2, Example 8 (printed p. 246, PDF p. 253): for a semi-stable curve `X`
  over a field, `Pic⁰_{X/k}` is canonically an extension of an abelian
  variety (the product of the `Pic⁰` of the normalizations of the
  irreducible components) by a torus.
- §7.4, discussion after Theorem 1 (printed p. 181, PDF p. 188): for a
  semi-stable model `C` over `R` of a smooth proper curve `C_K`,
  `Pic⁰_{C/R}` is a smooth and separated `R`-group scheme with semi-abelian
  reduction and an `R`-model of the Jacobian `J_K = Pic⁰_{C_K/K}`.

The statement follows with `G = Pic⁰_{X/V}`, the identity component of the
relative Picard functor, a commutative group scheme under the tensor product
of line bundles:

- `x` is a semi-stable curve over `Spec V` in the sense of Definition 6:
  `IsSemistableCurve x` gives all conditions except the genus condition
  (ii), which holds because the genus of the geometric fibres is constant
  on `Spec V`, as explained in
  `Langlands/AbelianScheme/SemistableJacobianNeronStatement.md`. Since `x`
  is proper over the noetherian scheme `Spec V`, it is of finite
  presentation.
- Theorem 1 of §9.4 shows that `G` is a smooth separated `V`-scheme.
- `G` is quasi-compact over `Spec V`: its two fibres are the identity
  components of the Picard schemes of the fibres of `x`, which are of finite
  type over the residue fields, so every open cover of `G` has a finite
  subfamily covering the generic fibre and one covering the special fibre,
  and together these cover `G`.
- The Picard functor commutes with base change and `Pic⁰` is formed
  fibrewise, so the generic fibre of `G` is `Pic⁰_{C/K}`, the Jacobian of
  `C`. The pair `(J, F)` with `IsAlbanese c J F` is isomorphic to the
  Jacobian of `C` with Milne's map (J. S. Milne, *Jacobian varieties*,
  registered as `milne-jacobian-varieties-1986-author-2021`, Proposition 6.4
  and Remark 6.5, PDF pp. 20–21, for positive genus; both are zero for genus
  zero), as the Markdown of
  `Langlands.AbelianScheme.JacobianPotentialSemiabelianStatement` explains.
  An isomorphism of abelian varieties respecting the identity is a
  homomorphism, so `J` is isomorphic to the generic fibre of `G` as a
  commutative group scheme.
- The fibre of `G` over `k̄` is `Pic⁰_{X_k̄/k̄}`, which is connected, hence its
  own identity component. The fibre `X_k̄` is a semi-stable curve over `k̄`,
  so by Example 8 it is an extension of an abelian variety by a torus, which
  is split because `k̄` is algebraically closed. The quotient map onto the
  abelian variety is faithfully flat with smooth kernel, hence smooth, and
  its kernel is the torus. This is `G.HasGeometricSemiabelianReduction`.

The normality of `X` is not used in this argument; it is a hypothesis of the
statement so that the hypotheses agree with those of
`Langlands.AbelianScheme.SemistableJacobianNeronStatement` and of BLR §9.7,
Corollary 2 (printed p. 287, PDF p. 294), which also yields the statement:
there `Pic⁰_{X/S}` is identified with the identity component of the Néron
model of the Jacobian, which is smooth, separated and of finite type and has
semi-abelian reduction.
