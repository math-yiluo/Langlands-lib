# Inducing models on the standard Levi subgroups of the classical matrix models

The module `Langlands.Endoscopy.GenericIntertwining.ClassicalInducingModel` defines when a
representation `π` of a standard Levi subgroup of a p-adic classical matrix model is
isomorphic to an external tensor product `τ_1 ⊠ ⋯ ⊠ τ_k ⊠ σ` of representations `τ_i` of the
general linear factors and a representation `σ` of the smaller classical group of the same
family. Through this form, the general linear factors and the smaller classical group can be
treated separately, as in Arthur's definition of the normalized intertwining operators.

## Source

J. Arthur, *The endoscopic classification of representations: orthogonal and symplectic
groups*, AMS Colloquium Publications 61 (2013), §2.3: the decomposition (2.3.4)
`M = GL(N'_1) × ⋯ × GL(N'_{r'}) × G_-` of a standard Levi subgroup, parallel to the
decomposition `φ = φ'_1 ⊕ ⋯ ⊕ φ'_{r'} ⊕ φ_-` of a parameter (p. 80, PDF p. 96). An irreducible
representation of `M(F)` is a tensor product of irreducible representations of the factors.
Arthur's induction hypothesis on p. 82 (PDF p. 98) concerns the factor `G_-` alone ("there is
of course nothing new to prove for the general linear factors"). For quasi-split unitary
groups the general linear factors are over the quadratic extension `E`: C. P. Mok,
*Endoscopic classification of representations of quasi-split unitary groups*, Mem. AMS 235
(2015), §3.3.

## Definitions

- `GenericIntertwining.IsBlockTensorModel e π τ σ`: for a homomorphism
  `e : (∏_k A_k) × H →* M`, representations `τ_k` of `A_k`, `σ` of `H` and `π` of `M`, the
  pullback `π ∘ e` is isomorphic (`Representation.Equiv`) to
  `BinaryTensor.external (FiniteTensor.external τ) σ`, the external tensor product
  `(⊠_k τ_k) ⊠ σ` of representations of `(∏_k A_k) × H`.
- `SplitBC.IsInducingModel F b c π τ σ` (`Sp_{2n}`, `SO_{2n+1}`): `π` is a representation of
  the standard Levi `(SplitBC.standardParabolic F c).M` of `SplitBC.points b n F`, `τ_k` of
  `GL_{width k}(F)` for the ends `k` of the cuts `c`, and `σ` of
  `SplitBC.points b (n - c.last) F`; `e` is the standard identification
  `SplitBC.LeviBlocks.leviEquiv c : (c.Blocks F × points b (n - c.last) F) ≃ₜ* leviM b c F`
  of the module `Langlands.Endoscopy.Classical.SplitBCLeviProof`.
- `EvenOrthogonal.MatrixModel.IsBlockLeviProduct F s e` (quasi-split `SO_{2m+2}`, a standard
  flag `s`): for all blocks `a`, all `h` in `special (m - s.cuts.last) d` and all indices
  `i, j`, the `(coord m i, coord m j)` entry of `e (a, specialEquiv h)` is the `i`-th coordinate
  of `s.cuts.blockAction a h (e_j)`. This is the entry formula of `BlockLeviProductStatement`,
  with the smaller group taken as `points (m - s.cuts.last) d` through the isomorphism
  `Comparison.specialEquiv : special ≃* points`.
- `EvenOrthogonal.MatrixModel.IsWingLeviProduct F c r e` (a flag `⟨c, some r⟩` with a wing
  `r`, `r^2 = d`): the entry formula of `WingLeviProductStatement`, with `c.wingAction r` in
  place of the block action; the Levi subgroup is then `∏_{k ∈ c.finish.ends} GL_{width k}(F)`.
- `EvenOrthogonal.MatrixModel.IsBlockInducingModel F s π τ σ`: some `e` satisfies
  `IsBlockLeviProduct F s e` and `IsBlockTensorModel e π τ σ`, with `σ` a representation of
  `points (m - s.cuts.last) d`.
- `EvenOrthogonal.MatrixModel.IsWingInducingModel F c r π τ`: some `e` satisfies
  `IsWingLeviProduct F c r e` and `π ∘ e` is isomorphic to `⊠_k τ_k`.
- `QuasiSplitUnitary.IsInducingModel F E b c π τ σ`: `τ_k` are representations of
  `GL_{width k}(E)`, `σ` of `QuasiSplitUnitary.points F E b (n - c.last)`, and `e` is
  `QuasiSplitUnitary.standardLeviEquiv F E b c` of the module
  `Langlands.Endoscopy.Classical.UnitaryLeviAction`.

## Conventions

- In the even orthogonal model the identification of the Levi subgroup with the product is
  given by its matrix entries rather than by a named map. The Library proves that such maps
  exist: `EvenOrthogonal.MatrixModel.blockLeviProductStatement` gives an isomorphism
  `s.cuts.Blocks F × special (m - s.cuts.last) d ≃* (standardParabolic F s).M` with the entry
  formula for every flag with `s.wing = none` or `s.cuts.last = m`; composing it with the inverse
  of `specialEquiv` in the second factor gives a map satisfying `IsBlockLeviProduct`.
  `EvenOrthogonal.MatrixModel.wingLeviProductStatement` gives the wing maps. The block
  predicate is meant for flags with `s.wing = none` or `s.cuts.last = m`, the wing predicate
  for flags with a wing.
- The predicates ask only for an isomorphism of representations. They impose no continuity,
  smoothness or irreducibility on `π`, `τ` or `σ`; statements using them add such hypotheses.
- The full orthogonal group `O_{2m+2}` is not treated in this module.
