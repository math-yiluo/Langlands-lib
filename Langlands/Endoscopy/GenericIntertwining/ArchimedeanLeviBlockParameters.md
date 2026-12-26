# Bounded parameters of the blocks of tempered archimedean Levi representations

Atobe–Gan–Ichino–Kaletha–Mínguez–Shin (*Local intertwining relations and co-tempered
A-packets of classical groups*, arXiv:2410.13504v3, §1.7 and §2.5, TeX source lines 3194–3196;
source `agikms-2410-13504-v3-pdf`) write an irreducible tempered representation of a Levi
subgroup $M\cong\prod_k\mathrm{GL}_{n_k}(E)\times G_0$ as
$\tau_1\boxtimes\cdots\boxtimes\tau_m\boxtimes\pi_0$ with irreducible tempered $\tau_k$ and
$\pi_0$, and attach to each $\tau_k$ its bounded Langlands parameter $\phi_k$. This module
proves this for the standard Levi subgroups of real and complex $\mathrm{Sp}_{2n}$ and
$\mathrm{SO}_{2n+1}$ and of the quasi-split real unitary groups, with the existence of bounded
parameters of tempered representations of $\mathrm{GL}_n(\mathbb R)$ and
$\mathrm{GL}_n(\mathbb C)$ as a hypothesis.

## The predicate

`IsIrreducibleUnitaryTempered R σ`, for a real reductive structure `R` on a group $G$ and a
Hilbert representation $\sigma$ of $G$: $\sigma$ is unitary, irreducible, and tempered
(`Langlands.RealReductive.IsTempered`) for every Haar measure on the zero group ${}^0G$
(`R.zeroGroup`) with its Borel structure. Temperedness does not depend on the Haar measure,
since two Haar measures differ by a positive constant; the predicate quantifies over all of
them so that it needs no chosen measure.

## Results

Let `b` be the symplectic or odd orthogonal family, `c` cuts of $n$ with block widths
$w_k$ = `c.width k` and $\ell$ = `c.last`, and `bcLeviEquiv` the identification of
$\prod_k\mathrm{GL}_{w_k}(E)\times G_{n-\ell}(E)$ with the standard Levi subgroup (module
`Langlands.Endoscopy.GenericIntertwining.ArchimedeanLeviFactors`). The hypothesis `hGL` is
`ArchimedeanGLFactor.TemperedGLParameterStatement` (module
`Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLFactorParameters`): every irreducible
unitary tempered Hilbert representation of $\mathrm{GL}_n(\mathbb R)$ or $\mathrm{GL}_n(\mathbb C)$
has a Langlands parameter whose exponents all have real part $0$.

* `bcReal_blocks_of_isTempered`: let $\pi$ be an irreducible unitary representation of the real
  standard Levi subgroup, tempered for a Haar measure on its zero group, and $\tau,\sigma$ a
  block model of $\pi$ (`IsHilbertBlockModel` along `bcLeviEquiv`). Then every $\tau_k$
  satisfies `IsIrreducibleUnitaryTempered (glReal (c.width k))` and, under `hGL`, has a
  parameter `ds` with `IsRealHilbertParameter (τ k) ds` and `IsBoundedReal ds`; $\sigma$
  satisfies `IsIrreducibleUnitaryTempered (bcReal b (n - c.last))`.
* `bcComplex_blocks_of_isTempered`: the same over $\mathbb C$, with `glComplex`,
  `IsComplexHilbertParameter`, `IsBoundedComplex` and `bcComplex`.
* `bcReal_exists_temperedBlocks` and `bcComplex_exists_temperedBlocks`: every irreducible
  unitary tempered representation of the standard Levi subgroup has such a block model.

## Proofs

Unitarity and irreducibility pass from $\pi$ to its pullback along the Levi identification
(`isUnitary_leviPullback`, `isIrreducible_leviPullback`) and from there to the factors of the
tensor product (`TensorRealization.isUnitary_factor` and
`TensorRealization.isIrreducible_factor`). Temperedness of the factors is
`bcReal_isTempered_factors` and `bcComplex_isTempered_factors` (module
`Langlands.Endoscopy.GenericIntertwining.ArchimedeanLeviTempered`). The parameter of $\tau_k$
comes from `hGL` applied to the Haar measure `Measure.haar` on the zero group of the block,
which is locally compact. The existence results take the block model from
`bcReal_exists_isHilbertBlockModel` and `bcComplex_exists_isHilbertBlockModel`.

## Unitary groups

The standard Levi subgroup of the quasi-split real unitary group `unitaryStandard b c` is
identified with $\prod_k\mathrm{GL}_{w_k}(\mathbb C)\times U_{N}$, $N$ = `size b (n - c.last)`,
by `unitaryLeviEquiv b c` (module `Langlands.Endoscopy.GenericIntertwining.ArchimedeanLeviFactors`).
Its matrix `QuasiSplitUnitary.Levi.insertBlocks` is block diagonal for the labelling
`cutLabel b c`, with the blocks $a_k$ at the positions `blockPos b c k` and the residual matrix
$h$ at the positions `middlePos b c`.

* `star_mul_self_submatrix_eq_one`: let $g$ be a square matrix over $\mathbb R$ or $\mathbb C$
  whose entries between indices of different labels vanish, and $e$ an injective map onto the
  indices of one label. If $g^*g=1$, then the diagonal block $g_{e,e}$ satisfies
  $g_{e,e}^*g_{e,e}=1$: in $(g^*g)_{e(x),e(y)}=\sum_l\overline{g_{l,e(x)}}\,g_{l,e(y)}$ only
  the indices $l$ of that label contribute (`Fintype.sum_of_injective`).
* `insertBlocks_star_mul_self`: if the unitary Levi matrix $X$ of $(a,h)$ satisfies $X^*X=1$,
  then $a_k^*a_k=1$ for every $k$ and $h^*h=1$.
* `unitaryLeviEquiv_symm_mem_maximalCompact`: the coordinates of an element of the maximal
  compact subgroup of the Levi subgroup are unitary blocks and an element of the maximal compact
  subgroup of `unitaryReal N`.
* `unitary_isTempered_factors`: if $\pi\ne0$ is tempered for a Haar measure on the zero group
  of the Levi subgroup and has a block model $\tau,\sigma$ along `unitaryLeviEquiv`, every
  $\tau_k$ is tempered for every Haar measure on the zero group of `glComplex (c.width k)`, and
  $\sigma$ for every Haar measure on the zero group of `unitaryReal N`. The proof is
  `IsHilbertBlockModel.isTempered_factor` (module
  `Langlands.Endoscopy.GenericIntertwining.ArchimedeanLeviTempered`) with the maximal compact
  subgroups of the blocks and of the residual group.
* `unitary_blocks_of_isTempered` and `unitary_exists_temperedBlocks`: the counterparts of
  `bcComplex_blocks_of_isTempered` and `bcComplex_exists_temperedBlocks`, with
  `IsIrreducibleUnitaryTempered (unitaryReal N) σ` for the residual factor and the block models
  of `unitary_exists_isHilbertBlockModel`; they are proved in the same way.

This module does not prove `TemperedGLParameterStatement`; its results hold under that
hypothesis. It does not treat the even orthogonal groups.
