# Euler–Poincaré functions on the Lie algebras of the inner forms of `GL_n`: proof

This module proves `Langlands.HarmonicAnalysis.EulerPoincare.LieAlgebraEulerPoincareFunctionStatement`
of `Langlands.HarmonicAnalysis.EulerPoincare.LieAlgebraFunctionStatement`, as the theorem
`Langlands.HarmonicAnalysis.EulerPoincare.lieAlgebraEulerPoincareFunction`.

Let `F` be a nonarchimedean local field of characteristic zero with residue field of order `q`,
`ψ` a unitary additive character of `F` with conductor exponent `c`, and `n > 0`. On every central
simple algebra `B ≅ M_m(D)` of reduced degree `n` over `F`, the Schwartz–Bruhat function

`f = Σ_T (-1)^{|T|-1} / (n · μ(P_T)) · 1_{e⁻¹ 𝔄_T}`

of `Langlands.HarmonicAnalysis.EulerPoincare.EulerPoincareFunction` (the sum runs over the
nonempty subsets `T` of `{0, …, m-1}`, `𝔄_T` is the parahoric order of the standard lattice chain
of type `T` in `M_m(D)`, `P_T` the subgroup of `GL_m(D)` fixing each lattice of that chain, and
`μ` the reduced-trace Haar measure on `Bˣ`)
has value `(-1)^{m-1} K` at `0`, where

`K = eulerPoincareConstant q c n = q^{n(n+1)/2} · q^{-c n²/2} / (n (q^n - 1))`,

and its orbital integral at every regular elliptic element `s Y` whose minimal polynomial has
coefficients in `𝒪[F]` is the reciprocal of `ellipticTorusCentralVolume F T μT`. The constant
`K` depends only on `F`, `ψ` and `n`, is nonzero, and equals `q^{n(n+1)/2} / (n (q^n - 1))` when
`ψ` has conductor `𝒪[F]` (that is, `c = 0`).

The group Euler–Poincaré function is the precedent (R. Kottwitz, *Tamagawa numbers*, Ann. of
Math. 127 (1988), §2, printed pp. 634–635; P. Schneider and U. Stuhler, *Representation theory and
sheaves on the Bruhat–Tits building*, Publ. Math. IHÉS 85 (1997), §III.4, printed pp. 135–137 and
140–141). There, a signed sum runs over the facets of the building modulo the group, and the term
of a facet is built from its compact stabilizer and the orientation character of that stabilizer,
weighted by the inverse volume of the stabilizer. The function `f` is a Lie-algebra analogue with its own normalization: it uses the
subgroups `P_T` fixing each lattice rather than the full facet stabilizers, the factor `1/n` and
no orientation character. Its orbital integrals at regular elliptic elements are computed here by
unfolding over a window of degrees and through the combinatorics of the lattice chains stable
under the element.

## Statements

All declarations are in the namespace `Langlands.HarmonicAnalysis.EulerPoincare`.

- `pos_of_algEquiv_matrix`: a nontrivial algebra isomorphic to `M_m(D)` has `m > 0`.
- `finiteDimensional_of_algEquiv_matrix`: if `B ≅ M_m(D)` with `m > 0` and `B` is
  finite-dimensional over `F`, then so is `D` (through the scalar embedding `D → M_m(D)`).
- `isCentral_of_algEquiv_matrix`: if `B ≅ M_m(D)` with `m > 0` and `B` is central over `F`, then
  so is `D` (the centre of `M_m(D)` is the image of the centre of `D` under the scalar
  embedding).
- `lieAlgebraEulerPoincareFunction`: the target statement.

## Proof

The constant is `K = eulerPoincareConstant q c n` from
`Langlands.HarmonicAnalysis.EulerPoincare.ParahoricVolume`. It is nonzero by
`eulerPoincareConstant_ne_zero` (as `q > 1`), and when `ψ` has conductor `𝒪[F]` the conductor
exponent `additiveConductorExp ψ` is `0` (`additiveConductorExp_eq_zero`), so
`eulerPoincareConstant_zero` gives the stated value.

Fix `B`, `m`, `D` and an isomorphism `e : B ≅ M_m(D)`. Then `m > 0`, and `D` is a
finite-dimensional central division algebra over `F`, given its module topology. By
`reducedDegree_eq_of_algEquiv`, `n = m d` with `d` the reduced degree of `D`. The unit group `Bˣ` is
locally compact, and the reduced-trace Haar measure `μ` on it is a Haar measure. Take
`f = eulerPoincareFunction F D μ e`.

**Value at `0`.** This is `eulerPoincareFunction_zero_eq` together with `n = m d`.

**Orbital integrals.** Let `T` be a field extension of degree `n`, `iB : T → B` an `F`-algebra map,
`b` a generator of `T`, `Y = iB b`, `C` the centralizer of `Y` in `Bˣ` with Haar measure `μC`
transported from a Haar measure `μT` on `Tˣ`, and `s ∈ Fˣ` with `s b` integral over `𝒪[F]`.

1. *The degree on the torus.* Write `φ : Bˣ ≅ GL_m(D)` for the isomorphism induced by `e`, and
   `deg = matDeg ∘ φ`, which is locally constant (`isLocallyConstant_matDeg_comp`). On
   `ι = Units.map iB : Tˣ → Bˣ`, `deg (ι τ) = ord(N_{T/F} τ)` (`matDeg_units_map_algHom`). The
   group of values of `ord ∘ N_{T/F}` is `h ℤ` for some `h > 0` attained at some `τ₁`
   (`exists_pos_generator`); since `N_{T/F}(ϖ) = ϖ^n` for the uniformizer `ϖ` of `F`
   (`baseUniformizer`), `h` divides `n`.
2. *The centralizer.* As `[B : F] = [T : F]²`, the map `ι` is a homeomorphic isomorphism of `Tˣ`
   onto `C` (`maximalSubfieldUnitCentralizer`). Hence every degree on `C` is a multiple of `h`,
   `h` is attained, and the degree-zero part `C₀` of `C` is `ι(normOneUnits F T)`, which is
   compact (`isCompact_normOneUnits`).
3. *A stable lattice.* The minimal polynomial of `s b` is monic with integral coefficients and
   kills `e (s Y)`, so `e (s Y)` maps some lattice of `D^m` into itself
   (`exists_isLattice_latMap_le`).
4. *The orbital identity.* The main theorem
   `measureReal_mul_integral_orbitalIntegrand_eulerPoincareFunction` of
   `Langlands.HarmonicAnalysis.EulerPoincare.EulerPoincareFunction` now gives
   `(μC.real C₀ : ℂ) · ∫ f(s · g⁻¹ Y g) dν(g) = h / n`, the integral running over the quotient
   `C\Bˣ`. Since `μC` is the image of `μT`, `μC.real C₀ = μT.real (normOneUnits F T)`, the
   finite volume of a compact set under a Haar measure.
5. *The volume.* By `index_range_sup_normOneUnits`, the index of `Fˣ · normOneUnits F T` in `Tˣ` is
   `n / h`, so `ellipticTorusCentralVolume F T μT = μT(normOneUnits F T) · n / h`. Multiplying the
   identity of step 4 by `n / h` gives the statement.
