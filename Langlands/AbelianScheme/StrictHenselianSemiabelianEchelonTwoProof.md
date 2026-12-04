# Inertia of echelon two from semiabelian reduction

The module `Langlands/AbelianScheme/StrictHenselianSemiabelianEchelonTwoProof.lean` proves
`StrictHenselianSemiabelianEchelonTwoStatement` at every universe `u`, by the theorem
`Langlands.AbelianScheme.strictHenselianSemiabelianEchelonTwo`.

The statement is Grothendieck's Galois criterion of semistable reduction in the direction
(i) ⇒ (iv), SGA 7 I, Exposé IX, Proposition 3.5, over a strictly Henselian discrete valuation
ring `W` with fraction field `L`: if the Néron model `N` of an abelian variety `A` over `L` has
geometric semiabelian reduction (`N.HasGeometricSemiabelianReduction`), then for every prime
`ℓ` invertible in `W`, every geometric point of `Spec L` and all `g` and `h` in the finite
étale fundamental group, the action `ρ` on the rational `ℓ`-adic Tate module `V_ℓ(A)`
satisfies `(ρ g - 1) (ρ h - 1) = 0`. The page
`Langlands/AbelianScheme/StrictHenselianSemiabelianEchelonTwoStatement.md` gives the precise
data and the comparison with SGA 7 IX 3.5 and with Bosch, Lütkebohmert and Raynaud,
*Néron Models*, §7.4, Theorem 6.

## Proof

The proof is one application of
`strictHenselianSemiabelianEchelonTwoReduction` (module
`Langlands.AbelianScheme.StrictHenselianSemiabelianEchelonTwoReduction`), which proves

```
StrictHenselianInertiaInvariantTateStatement.{u} →
  Tate.PrimeAdic.InvariantRationalPairingStatement.{u} →
    StrictHenselianToricPartRankStatement.{u} →
      SplitSemiabelianTateRankStatement.{u} →
        StrictHenselianSemiabelianEchelonTwoStatement.{u}
```

to proofs of its four premises:

- `strictHenselianInertiaInvariantTate` (module
  `Langlands.AbelianScheme.StrictHenselianInertiaInvariantTateProof`): the inertia-fixed part
  `V` of `V_ℓ(A)` is isomorphic to the rational Tate module of the identity component of the
  geometric special fibre of `N` (SGA 7 IX 2.2.5 with (2.2.3.3));
- `Tate.PrimeAdic.invariantRationalPairing` (module
  `Langlands.AbelianScheme.Tate.InvariantRationalPairingProof`): over a field containing all
  `ℓ`-power roots of unity, `V_ℓ(A)` carries a nondegenerate bilinear form invariant under the
  fundamental group;
- `strictHenselianToricPartRankReduction strictHenselianToricKernelAugmentation`: the module
  `Langlands.AbelianScheme.StrictHenselianToricPartRankReduction` proves
  `StrictHenselianToricKernelAugmentationStatement → StrictHenselianToricPartRankStatement`, and
  `strictHenselianToricKernelAugmentation` (module
  `Langlands.AbelianScheme.StrictHenselianToricKernelAugmentationProof`) proves its premise,
  the inclusion (2.4.6) of the orthogonality theorem SGA 7 IX 2.4. Together they give that a
  split torus of rank `μ` in the geometric special fibre yields `μ ≤ dim (V ∩ I_U)`, where
  `I_U` is the augmentation submodule `⨆ g, range (ρ g - 1)`;
- `splitSemiabelianTateRank` (module `Langlands.AbelianScheme.SplitSemiabelianTateRankProof`):
  an extension of an abelian variety by a split torus of rank `μ`, of dimension `n`, over an
  algebraically closed field has rational Tate module of dimension `2 n - μ` (SGA 7 IX
  (2.1.8), (2.1.11)).

The page `Langlands/AbelianScheme/StrictHenselianSemiabelianEchelonTwoReduction.md` explains
how these combine: with `d = dim A`, the fixed part `V` has dimension `2 d - μ`; the invariant
nondegenerate form puts `V` in the orthogonal of `I_U`, so `dim I_U ≤ μ`; the toric part gives
`μ ≤ dim (V ∩ I_U)`; hence `I_U ⊆ V`, and `(ρ g - 1)` kills every `(ρ h - 1) x`. This is the
count of ranks in the proof of SGA 7 IX 3.5, (i) ⇒ (ii) ⇒ (iv), arranged without the dual
abelian variety.

The converse direction (iv) ⇒ (i), with the same data, is the proposition
`StrictHenselianEchelonTwoSemiabelianStatement` of
`Langlands/AbelianScheme/StrictHenselianEchelonTwoSemiabelianStatement.lean`.
