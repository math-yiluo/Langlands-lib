# Coset-sum Hecke kernels of a representation of a subgroup

The module `Langlands.Representation.Hecke.CosetKernel` (namespace
`Langlands.Hecke.CosetKernel`) gives a measure-free version of the Hecke algebra
of `End(W)`-valued kernels denoted `H(G, ρ̌)` in Bushnell–Kutzko (1993), §4.1,
printed p. 143, where `ρ̌` is the contragredient of `ρ`. It works with an arbitrary
group `G`, a subgroup `J`, a commutative ring `k` and a representation `ρ` of `J` on a
`k`-module `W`. No topology is used. Integrals over `G` are replaced by finite sums over
the left cosets `G/J`.

## Kernels, convolution and unit

- `IsHeckeKernel ρ f` says that `f : G → End_k(W)` satisfies `f(a g) = ρ(a) ∘ f(g)` and
  `f(g b) = f(g) ∘ ρ(b)` for `a, b ∈ J`. This is the condition
  `Φ(k₁ g k₂) = ρ(k₁) ∘ Φ(g) ∘ ρ(k₂)` defining BK93's algebra of `End(W)`-valued
  functions (p. 143).
- `IsCosetFinite J f` says that the support of `f` and the support of `g ↦ f(g⁻¹)` each
  meet only finitely many left cosets of `J`. If `J` is a compact open subgroup of a
  locally profinite group, this holds for a kernel exactly when its support is compact.
  Both supports are unions of left cosets because multiplication by the operators of
  `ρ` preserves nonvanishing. Each coset is compact, and any compact support and its
  inverse meet only finitely many cosets because the cosets form an open cover.
- `cosetSum J φ = ∑ᶠ_{c ∈ G/J} φ(c.out)` sums a function over chosen coset
  representatives. For right `J`-invariant functions (`IsRightInvariant`) it does not
  depend on the representatives (`IsRightInvariant.apply_out`). It is invariant under left
  translation (`cosetSum_left_mul`). It commutes with composition by linear maps
  (`comp_cosetSum`, `cosetSum_comp`) and with additive maps (`map_cosetSum`). Two coset
  sums with jointly finite support may be exchanged (`cosetSum_comm`).
- `conv J f p` is the coset convolution `(f * p)(g) = ∑_{yJ ∈ G/J} f(y) ∘ p(y⁻¹ g)`.
  Its summand is right `J`-invariant (`IsHeckeKernel.isRightInvariant_conv`). With the left
  Haar measure normalized by `vol(J) = 1`, each `yJ` has volume one, so the sum is BK93's convolution
  `Φ₁ * Φ₂(g) = ∫_G Φ₁(x) ∘ Φ₂(x⁻¹ g) dx`.
- `unit ρ` is `ρ` on `J` and zero off `J`. It is BK93's unit element `e` (p. 143).

The algebra laws proved are:

- `IsHeckeKernel.conv` and `isCosetFinite_conv`: the convolution of kernels is a kernel,
  and finiteness is preserved;
- `isHeckeKernel_unit` and `isCosetFinite_unit` show that `unit ρ` is a coset-finite kernel.
  `conv_unit` and `unit_conv` give the two-sided unit laws.
- `conv_assoc`: convolution is associative;
- `conv_add_left`, `conv_add_right`, `conv_smul_left` and `conv_smul_right`: convolution
  is bilinear.

The laws for sums with variable support take the corresponding coset-finiteness hypotheses.
`exists_mul_of_conv_ne_zero` says that `(f * p)(g) ≠ 0` forces `g = y z` with
`f(y) ≠ 0` and `p(z) ≠ 0`.

## Action on intertwiners

Let `π` be a representation of `G` on a `k`-module `V`. For `Φ : W → V`,
`act J π f Φ = ∑_{gJ ∈ G/J} π(g) ∘ Φ ∘ f(g⁻¹)`. If `Φ` is a `J`-intertwiner from `ρ` to the
restriction of `π`, the summand is right `J`-invariant (`isRightInvariant_act`).

- `act_comp_rho` and `act_apply_rho`: `act J π f Φ` is again a `J`-intertwiner.
- `act_unit`: the unit kernel acts as the identity.
- `act_act`: `act J π p (act J π f Φ) = act J π (f * p) Φ`, so `act` is a right action of
  coset convolution on `Hom_J(ρ, π|_J)`.
- `act_injOn_of_conv_eq_unit` proves injectivity on `J`-intertwiners. If `f * p = unit ρ`
  for coset-finite kernels, then applying `p` after `f` recovers `Φ` by `act_act` and
  `act_unit`. The zero-kernel forms are `act_eq_zero_of_conv_eq_unit` and
  `intertwiningMap_eq_zero_of_conv_eq_unit`.

For smooth complex representations, this action is the right action by precomposition on
`Hom_J(ρ, π) ≅ Hom_G(c-Ind_J^G ρ, π)`. In the compact induction model of functions `v` with
`v(jg) = ρ(j)v(g)`, a kernel `f` acts by left convolution. Applying it to the standard function
supported on `J` with value `w` at `1` gives the function `g ↦ f(g)w` when `vol(J) = 1`.
The map corresponding to `Φ` sends this function to `∑_{gJ} π(g) Φ(f(g⁻¹)w)`.
The Lean module proves the action laws directly from the finite sums.

## Kernels supported on one double coset

- `IsIntertwinerAt ρ x T` says that `T(ρ(x h x⁻¹) w) = ρ(h)(T w)` whenever `h` and
  `x h x⁻¹` lie in `J`. In other words, `T` is a homomorphism from `ρ^x : h ↦ ρ(x h x⁻¹)`
  to `ρ` on `J ∩ x⁻¹ J x`. For `k = ℂ`, these are the elements of the intertwining space
  `intertwiningSpace ρ ρ x` of `Langlands.BushnellKutzko.RepresentationIntertwining`.
- `cosetKernel ρ x T` is zero off the double coset `J x⁻¹ J`. Its value at `a x⁻¹ b`
  (`a, b ∈ J`) is `ρ(a) ∘ T ∘ ρ(b)`. The definition chooses one such factorization of
  each element of `J x⁻¹ J`. `IsIntertwinerAt.eq` shows that the value does not depend on
  the factorization, and `cosetKernel_apply` records the value.
- `isHeckeKernel_cosetKernel`: it is a Hecke kernel.
- `isCosetFinite_cosetKernel`: it satisfies `IsCosetFinite` when `J x⁻¹ J` and `J x J` are
  finite unions of left cosets of `J`.
- `cosetKernel_inv`: its value at `x⁻¹` is `T`.
- `cosetKernel_ne_zero`: it is nonzero when `T` is.

This is the construction in the proof of BK93 (4.1.1), printed p. 144, with `g = x⁻¹`.
There `^gK = x⁻¹ K x` and `^gρ(y) = ρ(x y x⁻¹)`, and a nonzero
`f ∈ Hom_{^gK ∩ K}(^gW, W)` gives the function supported on `K g K` with value
`ρ(k₁) ∘ f ∘ ρ(k₂)` at `k₁ g k₂`.

## Source

C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact open subgroups*,
Annals of Mathematics Studies 129, Princeton University Press (1993), §4.1,
printed pp. 143–144 (the Hecke algebra, its convolution and unit, and Proposition (4.1.1)).
The registered source is `bushnell-kutzko-1993-admissible-dual-gln`, SHA-256
`811693b94c03fcbc2cfe33955bc5a00b0fc0b5645ca343f8cc1a3c6511de9c73`
(PDF page = printed page + 12). The coset sums, the finiteness condition `IsCosetFinite` and the
action `act` are this module's finite-sum reformulation of those integrals. The algebra
and action laws are proved directly in Lean.

The coset sums use `Langlands.Cohomology.SupercuspidalExtCharZero.cosetSum` with the chosen representatives of `G ⧸ J`.
