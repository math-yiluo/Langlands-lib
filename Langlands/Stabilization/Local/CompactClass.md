# Almost compact orbital classes supported on finitely many heights

The module `Langlands.Stabilization.Local.CompactClass` states, for an orbital
chart, when an almost compact orbital class is the class of a compactly supported
test. This is the step of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, VIII.4.2 (printed p. 973), where the stable compact
weighted integral `cSθ^G̃_M̃(f)`, a priori an element of
`SI_ac(M̃(F)) ⊗ Mes(M(F))`, is shown to be compactly supported, that is, to lie in
`SI(M̃(F)) ⊗ Mes(M(F))`. This file states the result and does not prove it.

## Setting

The objects come from `Langlands.Stabilization.Local.AlmostCompact` and
`Langlands.Stabilization.Local.OrbitalExtension`.

- `D : HeightChart M B` is a height function `D.height : M → B` with values in an
  abelian group `B` (the lattice of values of `H_M̃`). It is locally constant.
- `O : OrbitalChart D ι` is a family of orbital forms `O.value i` on the
  Schwartz–Bruhat space of `M`, indexed by `i : ι`. Each form lives at one height
  `O.ht i`: multiplying a test by a function `b` of the height multiplies
  `O.value i` by `b (O.ht i)` (the field `atHeight`).
- `O.compact.Q` is the quotient of the compactly supported tests by the common
  kernel of the forms. It plays the role of `I(M̃(F))` or `SI(M̃(F))`, depending
  on the family.
- `O.almost.Q` is the same quotient of the almost compact tests `D.ac`, whose
  slice at each height is compactly supported. The `i`-th form evaluates the slice
  at height `O.ht i`. This quotient plays the role of `I_ac(M̃(F))` or
  `SI_ac(M̃(F))`.
- `O.ofCompact : O.compact.Q →ₗ[ℂ] O.almost.Q` is the inclusion of compact classes,
  and `O.component y : O.almost.Q →ₗ[ℂ] O.compact.Q` takes the class of the height
  slice at `y`. Both maps are defined in `OrbitalExtension`.
- `O.almost.eval i` and `O.compact.eval i` are the linear forms that the orbital
  forms induce on the quotients (`Tests.eval`).

## Statement

`OrbitalChart.CompactClassStatement` says the following for every orbital chart `O`
on a totally disconnected locally compact Hausdorff topological group `M`.

1. **Reconstruction.** Let `x : O.almost.Q` and let `S : Finset B` be a finite set
   of heights. Suppose `O.almost.eval i x = 0` for every index `i` with
   `O.ht i ∉ S`. Then
   `x = O.ofCompact (∑ y ∈ S, O.component y x)`.
   In other words, `x` is the compact class formed by its finitely many nonzero
   height components.
2. **Image of the compact classes.** A class `x : O.almost.Q` lies in the range of
   `O.ofCompact` if and only if there is a finite set `S` of heights such that
   `O.almost.eval i x = 0` for every `i` with `O.ht i ∉ S`.

The reverse implication in part 2 is part 1. The forward implication says that the
class of a compactly supported test `g` vanishes on every orbital form whose height
lies outside the finite set `D.height '' tsupport g`. That set is finite because
the height is locally constant and the support of `g` is compact.

`OrbitalChart.OrbitalExtensionStatement`, in the module `OrbitalExtension`, states
that `O.ofCompact` is injective. Under that statement, part 1 identifies `x` with a unique compact
class.

## Relation to the source

In VIII.4.2, φ = `cSθ^G̃_M̃(f)` is an element of `SI_ac(M̃(F)) ⊗ Mes(M(F))`. The
compactness property VIII.1.9(2) carries over to the stable distribution
`cS^G̃_M̃(δ, f) = S^M̃(δ, φ)`. Hence there is a compact subset `Ω` of `G̃(F)` such
that `S^M̃(δ, φ) = 0` for every stable distribution `δ` whose support does not meet
`Ω^G`, the set of `G(F)`-conjugates of `Ω`. The source concludes that φ is
compactly supported.

The Lean statement takes its hypothesis in terms of heights. An orbital form whose
height lies outside a finite set `S` must vanish on `x`. To get this from the
source's hypothesis one uses a fact about reductive groups that is not part of this
module: the elements of `M̃(F)` whose `G(F)`-conjugacy class meets a compact set
have only finitely many values of `H_M̃`. Then every orbital form of height outside
that finite set is supported away from `Ω^G`.

The module covers stable and ordinary orbital families equally, because the family
`O.value` is arbitrary. It therefore serves for `SI` in VIII.4.2 and for `I` in the
ω-equivariant setting of VIII.4.3.
