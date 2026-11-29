# Hecke injectivity for simple types of kind (a) from invertibility of the Hecke kernels

The module `Langlands.BushnellKutzko.PositiveDepthTypeHeckeInjectivityReduction` proves that
`PositiveDepthTypeHeckeInvertibilityStatement` implies `PositiveDepthTypeHeckeInjectivityStatement`.
It does so by comparing the normalized Hecke operator `typeHeckeMean` with the action `act` of
coset kernels from `Langlands.Representation.Hecke.CosetKernel`.

Source: C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact open
subgroups* (1993), `bushnell-kutzko-1993-admissible-dual-gln` (SHA-256
`811693b94c03fcbc2cfe33955bc5a00b0fc0b5645ca343f8cc1a3c6511de9c73`; PDF page = printed page
+ 12), §4.1, printed pp. 143–144, and (4.2.4), printed p. 148. The scalar Hecke algebra
description in (4.2.4) gives the action on the multiplicity space `Hom_J(ρ, π)`. The Lean
proof uses the coset-sum action of the `End(W)`-valued kernels of §4.1 and the right
convolution inverse.

## Generic lemmas

These hold for a group `G`, a subgroup `J`, a representation `ρ` of `J` on a complex vector
space `W` and a representation `π` of `G` on `V`.

- `orbit_mk_eq_range`: the orbit of the coset `yJ` under left multiplication by `J` is the
  set of cosets `a y J`, `a ∈ J`.
- `isIntertwinerAt_of_intertwiningSpace`: an element `Θ` of `intertwiningSpace ρ ρ x`
  satisfies `IsIntertwinerAt ρ x Θ`.
- `act_cosetKernel_eq_smul_typeHeckeMean`: suppose `T` satisfies `IsIntertwinerAt ρ x T`,
  `Φ : W → V` is a `J`-intertwiner, and the orbit `J · xJ` in `G/J` is finite. Then
  `act J π (cosetKernel ρ x T) Φ = N • typeHeckeMean ρ π x T Φ`, where `N` is the number of
  cosets `a x J`, `a ∈ J`, viewed in `ℂ`.
- `finite_orbit_mk_of_isCompact_isOpen`: if `J` is a compact open subgroup of a topological
  group, every orbit `J · yJ` in `G/J` is finite. The orbit is the compact image of `J`
  under the continuous map `a ↦ a y J`, and `G/J` is discrete because `J` is open.

Proof of `act_cosetKernel_eq_smul_typeHeckeMean`. Write `φ(g) = π(g) ∘ Φ ∘ f(g⁻¹)` with
`f = cosetKernel ρ x T`. By definition, `act J π f Φ` is the sum of `φ` over coset
representatives. `φ` is right `J`-invariant, and `φ(a g) = π(a) ∘ φ(g) ∘ ρ(a)⁻¹` for `a ∈ J`.
Since `f` vanishes off `J x⁻¹ J`, `φ(c.out)` is zero unless the coset `c` lies in the orbit
`X = J · xJ`. So `act J π f Φ` is the finite sum of `φ(c.out)` over `c ∈ X`. The value at the
coset `xJ` is `φ(x) = π(x) ∘ Φ ∘ T` (`cosetKernel_inv`). The map `c ↦ φ(c.out)` is therefore a
`J`-equivariant surjection from `X` onto the orbit of `π(x) ∘ Φ ∘ T` under
`j ↦ π(j) ∘ (-) ∘ ρ(j)⁻¹`. By `Compact.finiteMean_comp`, the mean over `X` equals the mean
over that orbit, which is `typeHeckeMean ρ π x T Φ`
(`Compact.orbitMean_eq_finiteMean`). Multiplying the mean by `N = |X|` gives the sum.

## `PositiveDepthTypeHeckeInjectivityReductionStatement`

```lean
def PositiveDepthTypeHeckeInjectivityReductionStatement : Prop :=
  PositiveDepthTypeHeckeInvertibilityStatement.{uF, uρ} →
    PositiveDepthTypeHeckeInjectivityStatement.{uF, uρ, uπ}
```

The premise and the conclusion share the universes of the field and of the carrier of the
type. The carrier of the representation `π` of the conclusion lies in an independent
universe. The theorem `positiveDepthTypeHeckeInjectivityReduction` proves the implication.

Proof. Take kind-(a) data, `x ∈ B_β^×`, nonzero `Θ ∈ I_x(ρ)`, a smooth representation `π`
and `Φ ∈ Hom_J(ρ, π)` with `typeHeckeMean ρ π x Θ Φ = 0`.

1. The premise gives a coset-finite Hecke kernel `p` with
   `conv J (cosetKernel ρ x Θ) p = unit ρ` and `conv J p (cosetKernel ρ x Θ) = unit ρ`.
2. `J` is compact and open (`GLSimpleTypeData.isCompact_isOpen` applied to
   `GLSimpleTypeData.positiveDepth`). So the orbits `J · xJ` and `J · x⁻¹J` are finite, and
   `cosetKernel ρ x Θ` is coset-finite (`isCosetFinite_cosetKernel`).
3. By `act_cosetKernel_eq_smul_typeHeckeMean`, `act J π (cosetKernel ρ x Θ) Φ` is a multiple
   of `typeHeckeMean ρ π x Θ Φ = 0`, so it is zero.
4. `intertwiningMap_eq_zero_of_conv_eq_unit` then gives `Φ = 0`. That lemma uses
   `act_act`, which says `act J π p (act J π f Φ) = act J π (f * p) Φ`, together with
   `act_unit`. The equality used is `f * p = unit ρ`.
