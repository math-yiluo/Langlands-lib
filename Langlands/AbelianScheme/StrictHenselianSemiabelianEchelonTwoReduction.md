# Inertia of echelon two from semiabelian reduction, from its ingredients

The module `Langlands/AbelianScheme/StrictHenselianSemiabelianEchelonTwoReduction.lean`
states and proves
`Langlands.AbelianScheme.StrictHenselianSemiabelianEchelonTwoReductionStatement`: at every
universe `u`,

```
StrictHenselianInertiaInvariantTateStatement.{u} →
  Tate.PrimeAdic.InvariantRationalPairingStatement.{u} →
    StrictHenselianToricPartRankStatement.{u} →
      SplitSemiabelianTateRankStatement.{u} →
        StrictHenselianSemiabelianEchelonTwoStatement.{u}
```

The four premises are:

- `StrictHenselianInertiaInvariantTateStatement`
  (`Langlands/AbelianScheme/StrictHenselianInertiaInvariantTateStatement.lean`): over a
  strictly Henselian discrete valuation ring, the inertia-fixed subspace of the rational
  `ℓ`-adic Tate module of `A` is isomorphic to the rational Tate module of the identity
  component of the geometric special fibre of the Néron model (SGA 7 IX, 2.2.5 with
  (2.2.3.3));
- `Tate.PrimeAdic.InvariantRationalPairingStatement`
  (`Langlands/AbelianScheme/Tate/InvariantRationalPairingStatement.lean`): over a field
  containing all `ℓ`-power roots of unity, the rational Tate module carries a nondegenerate
  bilinear form invariant under the fundamental group (the Weil pairing along a
  polarization);
- `StrictHenselianToricPartRankStatement`
  (`Langlands/AbelianScheme/StrictHenselianToricPartRankStatement.lean`): a split torus of
  rank `μ` embedded in the geometric special fibre gives `μ ≤ dim (V ∩ I_U)`, where `V` is
  the fixed part and `I_U` the augmentation submodule (the inclusion (2.4.6) of the
  orthogonality theorem SGA 7 IX 2.4);
- `SplitSemiabelianTateRankStatement`
  (`Langlands/AbelianScheme/SplitSemiabelianTateRankStatement.lean`): an extension of an
  abelian variety by a split torus of rank `μ`, of dimension `n`, over an algebraically
  closed field has rational Tate module of dimension `2 n - μ` (SGA 7 IX (2.1.8),
  (2.1.11)).

The conclusion `StrictHenselianSemiabelianEchelonTwoStatement`
(`Langlands/AbelianScheme/StrictHenselianSemiabelianEchelonTwoStatement.lean`) is the
Galois criterion of semistable reduction in the direction (i) ⇒ (iv), SGA 7 I, Exposé IX,
Proposition 3.5, over a strictly Henselian trait: if the Néron model of `A` has semiabelian
geometric reduction, then `(ρ g - 1) (ρ h - 1) = 0` on the rational Tate module for all `g`
and `h` in the fundamental group of `Spec L`. The Markdown pages of the five propositions
give their sources.

The theorem `strictHenselianSemiabelianEchelonTwoReduction` proves the implication. The
module also proves two lemmas of linear algebra.

## Mathematical argument

Let `d` be the dimension of `A`, let `J` be the identity component of the geometric special
fibre of the Néron model, an extension of an abelian variety by a split torus of rank `μ`,
and write `U = V_ℓ(A)` with fixed part `V` and augmentation submodule `I_U`.

1. `U` has dimension `2 d`, and `V ≅ V_ℓ(J)` has dimension `2 d - μ`, since `J` has
   dimension `d`.
2. For an invariant form `β`, a fixed vector `m` satisfies
   `β ((σ - 1) x, m) = β (σ x, σ m) - β (x, m) = 0`, so `V` lies in the orthogonal of
   `I_U`. As `β` is nondegenerate, this orthogonal has dimension `2 d - dim I_U`, so
   `dim I_U ≤ μ`.
3. The torus of `J` embeds in the geometric special fibre, so `μ ≤ dim (V ∩ I_U)`.
4. Hence `V ∩ I_U = I_U`, that is, `I_U ⊆ V`. For all `g` and `h`, `(h - 1) x` lies in
   `I_U ⊆ V`, so `(g - 1) (h - 1) x = 0`.

This is the counting of ranks in the proof of SGA 7 IX 3.5, (i) ⇒ (ii) ⇒ (iv), arranged
without the dual abelian variety. There, semiabelian reduction means that the unipotent rank
`λ` vanishes, so in the diagram (2.5.4) the orthogonal `V^⊥` has the rank `μ` of the toric
part, which lies in `V ∩ V^⊥` by (2.4.6); so `V^⊥ ⊂ V` rationally, and `V^⊥ ⊗ ℚ_ℓ` is the
augmentation submodule of `U ⊗ ℚ_ℓ`.

## Lean proof

The section `LinearAlgebra` proves, for a family `ρ : I → V ≃ₗ[K] V` of linear
automorphisms:

- `fixed_le_orthogonal_augmentation`: if a bilinear form `β` satisfies
  `β (ρ g x) (ρ g y) = β x y`, then `⨅ g, ker (ρ g - 1)` lies in
  `β.orthogonal (⨆ g, range (ρ g - 1))`. For a fixed vector `m`, every
  `(ρ g - 1) x` lies in the kernel of `β.flip m` by invariance, and the orthogonal is
  described by `LinearMap.BilinForm.mem_orthogonal_iff`.
- `echelonTwo_of_finrank`: over a field, on a finite-dimensional space of dimension `2 d`,
  with `β` nondegenerate and invariant, if the fixed part has dimension `2 d - μ` (in the
  form `dim V + μ = 2 d`) and `μ ≤ dim (V ⊓ I_U)`, then
  `(ρ g - 1) * (ρ h - 1) = 0` for all `g` and `h`. The previous lemma with
  `LinearMap.BilinForm.finrank_orthogonal` gives `dim V + dim I_U ≤ 2 d`, so
  `dim I_U ≤ dim (V ⊓ I_U)`, and `Submodule.eq_of_le_of_finrank_le` gives
  `V ⊓ I_U = I_U`; the product vanishes on each vector because `(ρ h - 1) x ∈ I_U ⊆ V`.

The theorem `strictHenselianSemiabelianEchelonTwoReduction` takes the four premises and the
data of the conclusion, with the semiabelian reduction hypothesis unpacked as
`J`, `i : J ⟶ N.geometricSpecialFibre` with `IsRelativeIdentityComponent`, and a
presentation `P : SplitSemiabelianPresentation J`.

- `exists_hasRelativeDimension_of_field` gives the dimension `d` of `A`. The Néron model
  `N` is smooth of relative dimension `d` (`N.smoothOfRelativeDimension`), hence so is its
  base change `N.geometricSpecialFibre` (stability of `SmoothOfRelativeDimension` under
  pullback), and so is `J`, since `i` is an open immersion
  (`IsRelativeIdentityComponent.isOpenImmersion`).
- `ℓ` is nonzero in `k = AlgebraicClosure (ResidueField W)`, as the image of a unit of `W`.
  `SplitSemiabelianTateRankStatement` applied to `J`, `d` and `P` gives
  `dim V_ℓ(J) + P.torusRank = 2 d`.
- The composite `t = P.torusIso.hom ≫ CommGroupScheme.kernelι P.quotientMap ≫ i` maps the
  split torus to the geometric special fibre. Its underlying morphism is a monomorphism, as
  a composite of an isomorphism, an immersion (`GroupScheme.kernelι_isImmersion`) and an
  open immersion. `StrictHenselianToricPartRankStatement` applied to `t` gives
  `P.torusRank ≤ dim (V ⊓ I_U)`.
- `StrictlyHenselianKummerUnits.exists_isPrimitiveRoot` gives primitive `ℓ^m`-th roots of
  unity in `W`, mapped injectively into `L`, so `InvariantRationalPairingStatement` gives a
  nondegenerate invariant form `β` on `V_ℓ(A)`.
- `Tate.PrimeAdic.geometricPrimeAdicRank` gives that `V_ℓ(A)` is finite-dimensional of
  dimension `2 d`, and `StrictHenselianInertiaInvariantTateStatement` gives a linear
  isomorphism `V ≃ V_ℓ(J)`, so `dim V + P.torusRank = 2 d`.
- `echelonTwo_of_finrank` with these inputs gives the conclusion.
