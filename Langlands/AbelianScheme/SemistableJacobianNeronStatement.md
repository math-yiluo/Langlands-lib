# Néron models of Jacobians of curves with normal semistable models

`Langlands.AbelianScheme.SemistableJacobianNeronStatement` says that if a
smooth proper geometrically connected curve over the fraction field of a
discrete valuation ring is the generic fibre of a normal semistable curve,
then its Jacobian has a Néron model with semiabelian reduction. The module
states the proposition and does not prove it.

## Statement

The universe is `u`. The data are:

- a discrete valuation ring `V` (`IsDiscreteValuationRing V`, a domain)
  with fraction field `K` (`IsFractionRing V K`);
- a scheme `X` with `x : X ⟶ Spec V` such that `IsSemistableCurve x`
  (from `Langlands/AbelianScheme/SemistableCurve.lean`: `x` is proper and
  flat, and its fibres over the geometric points given by algebraic
  closures of the residue fields are reduced, connected, one-dimensional
  curves whose points are smooth or ordinary double points), with `X`
  normal (`Langlands.AlgebraicGeometry.HasNormalStalks X`: every stalk is an
  integrally closed domain);
- a scheme `C` with `c : C ⟶ Spec K` and a morphism `i : C ⟶ X` such that
  the square formed by `i`, `c`, `x` and `Spec.algebraMap V K :
  Spec K ⟶ Spec V` is a pullback (`IsPullback i c x (Spec.algebraMap V K)`),
  so that `C` is the generic fibre of `X`;
- `IsSmoothProperCurve c`: `C` is a smooth proper geometrically connected
  curve over `K`;
- an abelian scheme `J` over `Spec K` and `F : C ×_K C ⟶ J` with
  `IsAlbanese c J F`, so that `J` is the Jacobian of `C`.

`IsSmoothProperCurve` and `IsAlbanese` are defined in
`Langlands/AbelianScheme/CurveAlbanese.lean`.

The conclusion is that there is a Néron model `N : NeronModel V K J` of `J`
(the structure of `Langlands/AbelianScheme/NeronModel.lean`) with
`N.HasGeometricSemiabelianReduction` (from
`Langlands/AbelianScheme/PotentialSemistableReductionStatement.lean`): the
identity component of the fibre of `N` over the algebraic closure of the
residue field of `V` is an extension of an abelian variety by a split
torus (`SplitSemiabelianPresentation`).

## Relation to the sources

Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), registered as
`bosch-lutkebohmert-raynaud-1990-neron-models` (printed page `p` is PDF
page `p + 7`).

- §9.7 (printed p. 286, PDF p. 293) works over `S = Spec R` for a discrete
  valuation ring `R` with fraction field `K` and residue field `k`.
  Corollary 2 (printed p. 287, PDF p. 294): let `X` be a semi-stable curve
  over `S` which is proper, flat and normal, and which has a geometrically
  irreducible generic fibre `X_K`. Then the Jacobian `J_K` of `X_K` has a
  Néron model `J`, and the canonical morphism `Pic⁰_{X/S} → J⁰` is an
  isomorphism. In particular, `J` has semi-abelian reduction.
- §9.2, Example 8 (printed p. 246, PDF p. 253): for a semi-stable curve
  `X` over a field, `Pic⁰_{X/k}` is an extension of an abelian variety by a
  torus.
- §7.4 (printed p. 181, PDF p. 188): a smooth group scheme over `S` has
  semi-abelian reduction if the identity component of its special fibre is
  an extension of an abelian variety by a torus.

The statement follows from Corollary 2:

- `x` is a semi-stable curve of some genus `g` over `Spec V` in the sense
  of BLR §9.2, Definition 6. `IsSemistableCurve x` gives properness,
  flatness and the conditions on the geometric fibres other than the genus
  condition (ii) (see `Langlands/AbelianScheme/SemistableCurve.md`). The
  genus `dim H¹(X_s̄, 𝒪)` is the same at both points `s` of `Spec V`:
  - `x` is proper and flat over the noetherian scheme `Spec V`, so the
    Euler characteristic `s ↦ χ(𝒪_{X_s})` of the fibres over the residue
    fields is locally constant (D. Mumford, *Abelian Varieties*, registered
    as `mumford-abelian-varieties-full-scan`, §5, Theorem, printed p. 46,
    PDF p. 28, and its Corollary (b), printed p. 50, PDF p. 30), hence
    constant because `Spec V` is connected;
  - the dimensions of `H^p(X_s, 𝒪)` do not change under the extension
    from `κ(s)` to its algebraic closure, since cohomology commutes with
    flat base change (the same Theorem, applied to
    `B = AlgebraicClosure κ(s)`), so `χ(𝒪_{X_s̄}) = χ(𝒪_{X_s})`;
  - each geometric fibre `X_s̄` is proper, reduced and connected over an
    algebraically closed field, so `H⁰(X_s̄, 𝒪)` is a finite reduced
    algebra without nontrivial idempotents over that field, hence equal
    to it, and `dim H⁰ = 1`; and `X_s̄` has dimension one, so
    `H^p(X_s̄, 𝒪) = 0` for `p ≥ 2` by Grothendieck's vanishing theorem.

  Hence `dim H¹(X_s̄, 𝒪) = 1 − χ(𝒪_{X_s̄})` does not depend on `s`, and
  the genus condition holds with this common value `g` (the genus of
  `C`). No genus hypothesis is needed in the Lean statement.
- The other hypotheses of Corollary 2 hold: `X` is normal, and the generic
  fibre `C` is smooth and geometrically connected, hence geometrically
  irreducible, because a connected smooth scheme over an algebraically
  closed field is irreducible.
- The pair `(J, F)` with `IsAlbanese c J F` is isomorphic to the Jacobian of
  `C` with Milne's map (J. S. Milne, *Jacobian varieties*, registered as
  `milne-jacobian-varieties-1986-author-2021`, Proposition 6.4 and Remark
  6.5, PDF pp. 20–21, for positive genus; both are zero for genus zero), as
  the Markdown of
  `Langlands.AbelianScheme.JacobianPotentialSemiabelianStatement`
  explains. A Néron model of the Jacobian is therefore a Néron model of
  `J`, through the isomorphism of generic fibres.
- Semi-abelian reduction gives an extension `1 → T → J⁰_k → B → 0` of an
  abelian variety `B` by a torus `T` over `k`. The identity component of a
  group scheme of finite type over a field commutes with extension of the
  base field, so the identity component of the fibre of `J` over the
  algebraic closure `k̄` of `k` is the base change of `J⁰_k`, an extension
  of the abelian variety `B_{k̄}` by the torus `T_{k̄}`, which is split
  because `k̄` is algebraically closed. This is
  `N.HasGeometricSemiabelianReduction`.

The statement is used, with the semistable reduction theorem
`Langlands.AbelianScheme.CurveSemistableReductionStatement`, in
`Langlands/AbelianScheme/JacobianPotentialSemiabelianReduction.lean`.
