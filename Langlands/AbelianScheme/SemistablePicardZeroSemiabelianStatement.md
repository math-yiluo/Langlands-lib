# `Pic⁰` of a semistable curve over an algebraically closed field

`Langlands.AbelianScheme.SemistablePicardZeroSemiabelianStatement` says that
the identity component of the Picard scheme of a proper semistable curve over
an algebraically closed field is an extension of an abelian variety by a
split torus. The module states the proposition and does not prove it.

## Statement

The universe is `u`. For

- an algebraically closed field `k`;
- a scheme `X` with a proper morphism `p : X ⟶ Spec k` such that
  `IsSemistableCurveOverField p`
  (`Langlands/AbelianScheme/SemistableCurve.lean`: `X` is reduced,
  connected and of dimension one, and each point of `X` is a smooth point or
  an ordinary double point);
- a commutative group scheme `P` over `Spec k` with
  `IsPicardIdentityComponent p P`
  (`Langlands/AbelianScheme/PicardIdentityComponent.lean`),

there are a commutative group scheme `H` over `Spec k` and a homomorphism
`i : H ⟶ P` such that

- `Langlands.GroupScheme.IsRelativeIdentityComponent P.toGrp
  (CommGroupScheme.groupHom i)`: `i` is the inclusion of the identity
  component of `P`;
- `H` has a `SplitSemiabelianPresentation`
  (`Langlands/AbelianScheme/PotentialSemistableReductionStatement.lean`): a
  smooth surjective homomorphism from `H` onto an abelian variety over `k`
  whose scheme-theoretic kernel is isomorphic to a split torus
  `𝔾_m^r`.

Since `P` is itself the identity component of the Picard scheme, it is
connected, and `H = P` with `i` the identity is the intended witness; the
conclusion has the form used in
`Langlands.CommGroupScheme.HasGeometricSemiabelianReduction`.

## Relation to the sources

Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), registered as
`bosch-lutkebohmert-raynaud-1990-neron-models`, §9.2 (printed page `p` is
PDF page `p + 7`):

- Definition 6 (printed pp. 245–246, PDF pp. 252–253): the fibre conditions
  of a semi-stable curve, and ordinary double points over an algebraically
  closed field, which `IsSemistableCurveOverField` and
  `IsOrdinaryDoublePoint` formalize.
- Example 8 (printed p. 246, PDF p. 253): for a semi-stable curve `X` over a
  field `k`, with irreducible components `X₁, …, X_r` and normalizations
  `X̃ᵢ`, there is an exact sequence
  `1 → T → Pic⁰_{X/k} → ∏ᵢ Pic⁰_{X̃ᵢ/k} → 1`, where `T` is a torus whose
  rank is that of `H¹(Γ(X), ℤ)` for the dual graph `Γ(X)` (over an
  algebraically closed field), and `∏ᵢ Pic⁰_{X̃ᵢ/k}` is an abelian variety,
  the product of the Jacobians of the smooth proper curves `X̃ᵢ`.

Over an algebraically closed field the torus `T` is split. The quotient map
is a surjective homomorphism of smooth group schemes with smooth kernel `T`,
hence smooth, and its scheme-theoretic kernel is `T`. This is a
`SplitSemiabelianPresentation` of `Pic⁰_{X/k}`. When all `X̃ᵢ` have genus
zero, the abelian variety is zero and `Pic⁰_{X/k}` is the torus itself.
