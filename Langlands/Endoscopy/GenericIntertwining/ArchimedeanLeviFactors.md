# Archimedean classical Levi subgroups as products, and Hilbert block models

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups* (arXiv:2410.13504, source `agikms-2410-13504-v3-pdf`), §2.5
"The case of classical groups", start from a standard Levi subgroup of a classical group $G$
written as
$$M = \mathrm{GL}_{n_1}(E)\times\cdots\times\mathrm{GL}_{n_m}(E)\times G_0,$$
and from an irreducible representation of $M$ written as
$\pi = \tau_1\boxtimes\cdots\boxtimes\tau_m\boxtimes\pi_0$, with representations $\tau_i$ of
the blocks $\mathrm{GL}_{n_i}(E)$ and $\pi_0$ of the residual classical group $G_0$.

This module proves both descriptions for the archimedean realizations of $\mathrm{Sp}_{2n}$
and $\mathrm{SO}_{2n+1}$ over $F=\mathbb R$ and over $F=\mathbb C$ (where $E=F$; the complex
groups are realized as real reductive groups), and of the quasi-split unitary groups over
$F=\mathbb R$ (where $E=\mathbb C$). It is stated for the Hilbert representations of the Levi subgroup
$Z_G(A)$ of a `FlagPair`, which are the inducing representations of the Library's normalized
induction. The decomposition of $\pi$ is proved, not assumed: it comes from the tensor
factorization theorem for finite products of real reductive groups in the module
`Langlands.Representation.RealReductive.TensorFactorization`.

Even orthogonal groups and full orthogonal groups are not treated in this module.

## Levi subgroups as products

`subgroupCongrHom` turns an equality of subgroups of a topological group into an isomorphism
of topological groups.

**Symplectic and odd orthogonal groups.** Let `b : SplitBC.Family`, `n : ℕ`, `K` an
`RCLike` field with the positivity hypothesis `hp` of `bcGroup`, and `c : EvenOrthogonal.Cuts n`
a cut of `n` into blocks of widths `c.width k`, `k : c.ends`.

* `bcStandard_leviSubgroup`: the Levi subgroup `(bcStandard b n K hp c).pair.leviSubgroup` of
  the standard flag pair is the block diagonal subgroup `SplitBC.LeviBlocks.leviM b c K`. The
  proof uses `FlagPair.mem_levi_iff_shape` with the scalar split part `bc_scalar` and
  `SplitBC.cutLabel_monotone`.
* `bcLeviEquiv`: the isomorphism of topological groups
  `(c.Blocks K × points b (n - c.last) K) ≃ₜ* (bcStandard b n K hp c).pair.leviSubgroup`,
  composed of `SplitBC.LeviBlocks.leviEquiv c` and `subgroupCongrHom`. Here
  `c.Blocks K = ∀ k : c.ends, GL_{c.width k}(K)` and `points b (n - c.last) K` is the group of
  the same family of rank `n - c.last`.

**Unitary groups.**

* `unitaryStandard_leviSubgroup`: the Levi subgroup of `unitaryStandard b c` (a flag pair of
  `unitaryReal (size b n)`) is `QuasiSplitUnitary.Levi.subgroup Complex.conjAe b c`.
* `unitaryLeviEquiv`: the isomorphism of topological groups
  `(c.Blocks ℂ × QuasiSplitUnitary.groupOf Complex.conjAe (size b (n - c.last))) ≃ₜ*
  (unitaryStandard b c).pair.leviSubgroup`, composed of
  `QuasiSplitUnitary.Levi.continuousProductEquiv` (with `Langlands.Endoscopy.Real.conjAe_mul_self`, complex conjugation
  being an involution, and `Complex.continuous_conj`) and `subgroupCongrHom`. The blocks are
  `GL_{c.width k}(ℂ)` and the residual factor is the quasi-split unitary group of size
  `size b (n - c.last)`.

## Hilbert block models

For a family of blocks `A : ι → Type u` and a residual factor `H : Type u`:

* `LeviFactor A H : Option ι → Type u` has `LeviFactor A H none = H` and
  `LeviFactor A H (some k) = A k`. It carries the group, topology and topological group
  instances of the factors (`LeviFactor.instGroup`, `LeviFactor.instTopologicalSpace`,
  `LeviFactor.instIsTopologicalGroup`).
* `LeviFactor.optionEquiv A H : (∀ o, LeviFactor A H o) ≃ₜ* (∀ k, A k) × H`.
* `LeviFactor.rep A H τ σ` is the family of representations of the factors equal to `σ` at
  `none` and to `τ k` at `some k`.
* `leviPullback A H e π`, for `e : ((∀ k, A k) × H) ≃ₜ* M` and a Hilbert representation `π` of
  `M`, is the restriction of `π` along `e ∘ optionEquiv` to the `Option`-indexed product, on
  the same Hilbert space.
* `IsHilbertBlockModel A H e π τ σ` says that `leviPullback A H e π` is the completed tensor
  product (`IsTensorProduct`, from the module
  `Langlands.Representation.RealReductive.TensorRealization`) of the block representations
  `τ k` and the residual representation `σ`. This is the statement
  $\pi\cong\tau_1\boxtimes\cdots\boxtimes\tau_m\boxtimes\pi_0$, realized on the Hilbert space
  of `π` itself.

Results:

* `isUnitary_leviPullback`, `isIrreducible_leviPullback`: the pullback of a unitary
  (irreducible) representation is unitary (irreducible), since `e ∘ optionEquiv` is
  surjective.
* `exists_isHilbertBlockModel` (existence): if every block `A k` and the residual factor `H`
  satisfy `Langlands.Analysis.PrimaryRepresentationsHaveIrreducibleSubspace.{w}`, every
  irreducible unitary `π : HilbertRepresentation.{uM, w} M` has a Hilbert block model by
  irreducible unitary `τ k` and `σ` on spaces in `Type w`. The proof applies
  `exists_isTensorProduct` to `leviPullback A H e π` over the index type `Option ι` and
  splits the resulting family into its values at `some k` and at `none`.
* `IsHilbertBlockModel.isEquivalent` (uniqueness): for irreducible unitary `π`, two Hilbert
  block models of `π` by unitary representations have equivalent blocks `τ k ≃ τ' k` and
  equivalent residual representations `σ ≃ σ'`. The proof is
  `TensorRealization.isEquivalent_factor` at `some k` and at `none`.

## The archimedean classical cases

Each of the following theorems says: every irreducible unitary Hilbert representation `π` of
the standard Levi subgroup has a Hilbert block model, along the isomorphism of the first
section, by irreducible unitary representations `τ k` of the blocks and `σ` of the residual
group. The hypothesis of `exists_isHilbertBlockModel` is
`RealReductiveGroup.primaryRepresentationsHaveIrreducibleSubspace` for `glReal`, `glComplex`,
`bcReal`, `bcComplex` and `unitaryReal`.

* `bcReal_exists_isHilbertBlockModel`: real `Sp_{2n}` and `SO_{2n+1}`, blocks
  `GL_{c.width k}(ℝ)`, residual group `points b (n - c.last) ℝ`.
* `bcComplex_exists_isHilbertBlockModel`: complex `Sp_{2n}` and `SO_{2n+1}` as real groups,
  blocks `GL_{c.width k}(ℂ)`, residual group `points b (n - c.last) ℂ`.
* `unitary_exists_isHilbertBlockModel`: quasi-split real unitary groups, blocks
  `GL_{c.width k}(ℂ)`, residual group the quasi-split unitary group of size
  `size b (n - c.last)`.

By `IsHilbertBlockModel.isEquivalent` the factors are unique up to equivalence. This module
does not treat temperedness of the factors, the split part of the Levi subgroup, or the
Langlands parameters of the blocks.
