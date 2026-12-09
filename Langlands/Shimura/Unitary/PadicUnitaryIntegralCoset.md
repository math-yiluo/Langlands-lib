# The integral coset condition for the unitary group in `p`-adic matrix charts

The module `Langlands.Shimura.Unitary.PadicUnitaryIntegralCoset` specializes the integral coset
condition of [`UnitarySubalgebraCoset`](../../TraceFormula/UnitarySubalgebraCoset.md) to the
product of matrix algebras at a rational prime `p`, with the transported involution of a
second-kind involution and the product of the integral matrix rings. All declarations are in
the namespace `Langlands.Shimura.KottwitzUnramified.PadicCharts`.

## Setting

`K` is a number field and `p` a rational prime; `v = rationalPrimePlace p`, and `w` runs over
the finite set `FinitePlacesAbove K v` of places of `K` above `p`, with completion `K_w` and
valuation ring `O_w`. The algebra is
`M = MatrixProduct K v n = ∏_{w | p} M_n(K_w)`, and
`integralMatrixOrder p K n = ∏_{w | p} M_n(O_w)`, a `ℤ_p`-subalgebra of `M` that is finite as a
`ℤ_p`-module (`integralMatrixOrder_fg`).

In the second part `K` is a CM quadratic extension of a totally real field `E`, `w ↦ w̄` is
complex conjugation on the places above `p` (`placeConj`), `A` is a `K`-algebra with a
second-kind involution `σ` (`SecondKindInvolution E K A`), `φ` is a choice of matrix charts
`K_w ⊗_K A ≅ M_n(K_w)` for all `w | p`, and `ρ = padicMatrixInvolution σ φ` is the
`ℚ_p`-linear involution of `M` transported from `σ`. It maps the factor at `w̄` to the factor at
`w`. The unitary group is `U = ρ.unitary = {g ∈ M^× | g ρ(g) = 1}`.

For a group `G`, `γ ∈ G` and a subset `K ⊆ G`, `IsTwistedCosetCondition (MonoidHom.id G) γ K`
says that every `x ∈ G` with `x⁻¹ γ x ∈ K` is `c k` with `c` in the centralizer of `γ` and
`k ∈ K`.

## The integral units and the regularity condition

- `completedIntegersSubringLocal` (scoped instance): the valuation ring `O_w`, as a subring of
  `K_w`, is a local ring.
- `integralMatrixUnits p K n : Subgroup Mˣ`: the units `g` of `M` with `g` and `g⁻¹` in
  `∏_w M_n(O_w)`, that is `subalgebraUnits (integralMatrixOrder p K n)`.
  `mem_integralMatrixUnits` spells this out entrywise.
- `IsIntegralRegular g` for `g ∈ Mˣ`: at every `w | p`, the matrices `g_w` and `g_w⁻¹` have
  entries in `O_w`, and the characteristic polynomial of `g_w`, computed over `O_w`, is
  separable. This is the usual condition that `g_w` be integral and regular semisimple with
  regular semisimple reduction modulo the maximal ideal of `O_w`.

## Results over `GL_n`

- `isTwistedCosetCondition_integralMatrixUnits`: for integral regular `g`, every `x ∈ M^×` with
  `x⁻¹ g x` an integral unit is `c k` with `c` commuting with `g` and `k` an integral unit.
  Proof: at each place, `isTwistedCosetCondition_integral` (module
  `TraceFormula/IntegralCentralizerCoset`) decomposes `x_w = c_w k_w`; the families `(c_w)` and
  `(k_w)` are reassembled into units of `M` through `MulEquiv.piUnits`.
- `commute_of_isIntegralRegular`: for integral regular `g`, any two elements of `M` commuting
  with `g` commute with each other. At each place the characteristic polynomial of `g_w` over
  `K_w` is the image of the one over `O_w`, hence separable, and
  `KottwitzLocal.commute_of_separable_charpoly` applies.

## Central elements and the involution

- `padicMatrixInvolution_scalars`: for scalars `t = (t_w)`, the involution maps the central
  element `(t_w · 1)_w` to `(c_w(t_{w̄}) · 1)_w`, where `c_w = completedConj w : K_{w̄} → K_w`
  is the completion of complex conjugation. This follows from `padicMatrixInvolution_apply_place`,
  since the charts are `K_w`-algebra isomorphisms and `σ(1) = 1`.
- `exists_scalar_sub_involution_unit`: assume that at every place with `w̄ = w` there are
  `a, b ∈ O_w` with `(a - ā) b = 1`, where `ā = completedConjTo w w hw a` (hypothesis
  `hfixed`). Then there are integral scalars `t = (t_w)` and `s = (s_w)` with
  `(t_w - c_w(t_{w̄})) s_w = 1` for every `w`.

  Proof: at a fixed place take `t_w = a` and `s_w = b`. The other places fall into pairs
  `{w, w̄}` with `w ≠ w̄`; a well-order of the places (`WellOrderingRel`) picks one place of each
  pair, which gets `t = 1`, and its partner gets `t = 0`. Conjugation fixes `0` and `1`, so
  `t_w - c_w(t_{w̄})` is `1` or `-1`, and `s_w` is `1` or `-1` accordingly.

## The unitary coset condition

`isTwistedCosetCondition_padicUnitary_integral`: suppose that

- `ρ` maps `∏_w M_n(O_w)` into itself (`hstable`), and
- `hfixed` holds,

and let `γ ∈ U` be integral regular. Then every `x ∈ U` with `x⁻¹ γ x ∈ U ∩ integralMatrixUnits`
is `c k` with `c ∈ U` commuting with `γ` and `k ∈ U ∩ integralMatrixUnits`.

Proof: this is `isTwistedCosetCondition_unitary_subalgebraUnits` over `O = ℤ_p` (a complete
noetherian local ring whose residue field is `ℤ/p`, by `PadicInt.residueField`), with
`R = ∏_w M_n(O_w)`, finite over `ℤ_p` by `integralMatrixOrder_fg`, and `c` the identity of `ℤ_p`.
Its hypotheses are supplied as follows:

- the coset condition in `M^×`: `isTwistedCosetCondition_integralMatrixUnits`;
- commutativity of elements commuting with `γ`: `commute_of_isIntegralRegular`;
- `ρ`-stability of `R`: `hstable`;
- `ρ(a · 1) = a · 1` for `a ∈ ℤ_p`: `ρ` is `ℚ_p`-linear;
- the element `τ ∈ R ∩ Z(γ)` with `τ - ρ(τ)` invertible in `R`: `τ = (t_w · 1)_w` and
  `d = (s_w · 1)_w` from `exists_scalar_sub_involution_unit` and `padicMatrixInvolution_scalars`;
  central elements commute with `γ`.

## Origin

The norm step goes back to Jean-Pierre Serre, *Local Fields* (Greenberg translation, Springer,
1979), Chapter V, §2, printed p. 82, Proposition 3 b), its Corollary and Remark 1
(`serre-1979-local-fields`): for an unramified extension of local fields with finite residue
fields, the norm maps the valuation-ring units of the upper field onto those of the base field.
This module does not apply Serre's theorem directly. It applies the finite-algebra version of
the norm step proved in [`UnitarySubalgebraCoset`](../../TraceFormula/UnitarySubalgebraCoset.md)
(through `isTwistedCosetCondition_unitary_subalgebraUnits`) to the commutative integral
centralizer `R ∩ Z(γ)`, with the scalar element `τ` above, for which `τ - ρ(τ)` is a unit of
`R`. In Clozel, *Représentations galoisiennes associées aux représentations automorphes
autoduales de GL(n)* (1991), §4.4, printed p. 126, associated spherical factors are chosen at the
places outside the finite exceptional set; the coset condition proved here is a local input for
comparing orbital integrals of their unit elements.

## Scope

`hstable` and `hfixed` are hypotheses; `PadicMatrixUnitNormalization` uses the same
stability hypothesis `hstable`. At a
place with `w̄ = w`, `hfixed` holds when `K_w` is unramified over the completion of `E`: then
conjugation acts nontrivially on the residue field of `O_w`, and any `a ∈ O_w` whose residue is
moved by it has `a - ā` a unit. This module does not prove that implication. The
centralizer `U_γ` is the full centralizer of `γ` in `U`; no connectedness is involved.
