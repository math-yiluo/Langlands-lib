# Torsion bounds for `ℤ_p`-modules and polynomials in intertwined operators

The module `Langlands.Geometry.LambdaAdicTorsionBound` collects three
elementary algebraic facts used to control the eigenvalues of Frobenius on
finite-level `ℓ`-adic cohomology: bounded `p`-power torsion of finitely
generated `ℤ_p`-modules, the `p`-power torsion nature of the kernel of the
base change `M ⟶ ℚ̄_p ⊗_{ℤ_p} M`, and the transport of integer polynomials in
an operator along an intertwining additive map. The module is internal and
asserts no result from the literature; all three facts are standard
commutative algebra. All declarations are in the namespace
`Langlands.Geometry.LambdaAdicTorsionBound`.

Notation: `p` is a prime (`[Fact p.Prime]`), `ℤ_p = ℤ_[p]` the `p`-adic
integers, `ℚ̄_p = PadicAlgCl p` Mathlib's algebraic closure of `ℚ_[p]`, and
`M` a `ℤ_p`-module.

## Torsion

- `exists_pow_smul_eq_zero_of_finite`: if `M` is finitely generated
  (`Module.Finite ℤ_[p] M`), there is `e : ℕ` such that `pᵉ • x = 0` for
  every `x : M` with `pᵏ • x = 0` for some `k`. Proof: `ℤ_p` is noetherian,
  so the `p`-power torsion submodule `Submodule.torsion' ℤ_[p] M (powers p)`
  is finitely generated, by a finite set `s`; each generator `y` is killed by
  some `p^{n(y)}`, and `e = sup_{y ∈ s} n(y)` works, by induction over the
  span of `s`.
- `exists_pow_smul_eq_zero_of_smul_eq_zero`: if a nonzero `a : ℤ_p` kills
  `x : M`, then `p^{v(a)} • x = 0` for the `p`-adic valuation `v(a)`.
  Proof: `a = u · p^{v(a)}` with `u` a unit (`PadicInt.unitCoeff_spec`);
  apply `u⁻¹`.
- `injective_algebraMap_padicAlgCl`: the structure map `ℤ_p ⟶ ℚ̄_p` is
  injective, as the composite of `ℤ_p ⟶ ℚ_p` (fraction field) and the field
  embedding `ℚ_p ⟶ ℚ̄_p`.
- `exists_pow_smul_eq_zero_of_isBaseChange`: let `M` be finitely generated,
  `N` a `ℚ̄_p`-module with compatible `ℤ_p`-structure, and
  `f : M ⟶ N` a `ℤ_p`-linear map that is a base change to `ℚ̄_p`
  (`IsBaseChange (PadicAlgCl p) f`). If `f x = 0`, then `pᵏ • x = 0` for some
  `k`. Proof: let `M' = M ⧸ torsion(M)`. The map
  `g : M ⟶ ℚ̄_p ⊗_{ℤ_p} M'`, `m ↦ 1 ⊗ [m]`, factors through `f` by the
  universal property of the base change (`IsBaseChange.lift_eq`), so
  `g x = 0`. The module `M'` is torsion-free over the principal ideal domain
  `ℤ_p`, hence flat, so `ℚ̄_p ⊗ M'` receives `M'` injectively (tensoring the
  injection `ℤ_p ⟶ ℚ̄_p` with `M'`). Hence `x` lies in the torsion
  submodule: some nonzero `a : ℤ_p` kills `x`, and the previous lemma turns
  `a` into a power of `p`.

## Polynomials in intertwined operators

- `map_aeval_apply`: let `G`, `H` be modules over semirings `R₁`, `R₂`, let
  `Ψ : G ⟶ H` be additive (any `AddMonoidHomClass`), and let
  `a : Module.End R₁ G`, `b : Module.End R₂ H` satisfy `Ψ (a y) = b (Ψ y)`
  for all `y`. Then for every integer polynomial `Q : ℤ[X]` and every
  `y : G`, `Ψ (Q(a) y) = Q(b) (Ψ y)`, where `Q(a) = aeval a Q`. Proof:
  induction on `Q`; constants act through `ℤ`-scalar multiplication, which
  `Ψ` preserves, sums are clear, and the monomial step uses the hypothesis
  once. The intended use takes for `a` and `b` the pullbacks along an
  automorphism on two cohomology groups and for `Ψ` a map between them.
- `aeval_apply_congr`: two linear endomorphisms `a : Module.End R₁ G` and
  `b : Module.End R₂ G` of the same additive group with the same underlying
  map (`a y = b y` for all `y`) satisfy `Q(a) y = Q(b) y` for every integer
  polynomial `Q`. Proof: the same induction on `Q`. It identifies a
  polynomial in a `ℤ_p`-linear operator with the same polynomial in the
  operator viewed as `ℤ`-linear.
