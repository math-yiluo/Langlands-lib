# Vanishing from a cuspidal piece of a local representation

This module turns a "locally cuspidal" subspace of a representation into vanishing of the
automorphic functions it maps to. In Kazhdan and Patterson's proof of Theorem II.2.5 of
*Metaplectic forms* (Publ. Math. IHÉS 59, 1984, §II.2), the last piece `V_{d-1}` of the
filtration of a local component, regarded as a representation of the cover `P̃` of the mirabolic
subgroup, is cuspidal (p. 123): its coinvariants along the lift of every nontrivial unipotent
radical contained in the mirabolic subgroup are zero. The functions produced from such pieces are
then cuspidal with respect to every unipotent subgroup of the mirabolic subgroup (p. 125).

This module proves an abstract form of that step. The local representation is a representation
`ρ` of a group `G₀`, mapped into the group `E` by a homomorphism `j`. Let `W` be a subspace stable
under a subgroup `P₀` of `G₀` and, for each proper two-block shape `(a, b)`, contained in the span
of the differences `ρ u w - w` with `w ∈ W` and `u` in a subgroup of `G₀` that `j` sends into the
lifted block radical of that shape. Then the constant terms of the functions `T w`, `w ∈ W`, vanish
at every point `y * j g` with `g ∈ P₀` and `y` commuting with `j(G₀)`. If moreover the Whittaker
coefficients of all the functions `T x` vanish on a subgroup `H` as in the theorem
`eq_zero_of_borelWhittakerCoefficient_eq_zero` of the module `Vanishing`, and every element of `H`
has the form `y * j g` above, then that theorem shows that every `T w`, `w ∈ W`, vanishes on `H`.
The Lean statements and proofs are this module's own. All results are proved; the only standing
hypothesis is `CompactSpace (AdeleQuotient K)`.

## Setting

`K` is a number field, `E` a group with a topology for which multiplication is continuous (used
for the integrability of the constant-term integrand, hence for the linear form and the vanishing
theorems below), `p : E →* GL_{r+1}(𝔸_K)`, `s` a lift of
`GL_{r+1}(K)` to `E`, and `U : UnipotentLiftFamily p s` a family of lifts `U.lift h` of the block
unipotent radicals of shape `(a, b)`, `h : a + b = r + 1`. `G₀` is a group with a homomorphism
`j : G₀ →* E`, `ρ` a complex representation of `G₀` on `V`, and `T : V →ₗ[ℂ] (E → ℂ)` a linear map
whose values are continuous, left invariant under `s(GL_{r+1}(K))`, and intertwine `ρ` with right
translation through `j`:

```text
T (ρ g x) e = T x (e * j g)    for all g ∈ G₀, x ∈ V, e ∈ E.
```

The constant term at `e` along the shape `h` is the integral

```text
∫_{Mat_{a×b}(𝔸_K/K)} constantTermIntegrand (U.lift h) φ e X dX
```

for the Haar probability measure `matrixQuotientHaar K a b`, as in the module `Vanishing`.

## Results

`constantTermIntegral_lift_mul`. For a function `φ` left invariant under `s(GL_{r+1}(K))`, the
constant term at `U.lift h (ofAdd Y) * e` equals the constant term at `e`, for every adelic
matrix `Y`. The proof writes the integrand at the translated point as the integrand at `e`
shifted by the image of `Y` in `Mat_{a×b}(𝔸_K/K)` (`constantTermIntegrand_mk` and additivity of
the lift), and uses the invariance of the Haar integral under translation
(`integral_add_right_eq_self`). Continuity of multiplication is not used.

`constantTermIntegralForm U T hTc hTs h e`. The linear form `x ↦` (constant term of `T x` at `e`
along `h`) on `V`. Additivity uses the integrability of the integrand
(`integrable_constantTermIntegrand`), which needs the continuity and invariance hypotheses
`hTc` and `hTs`.

`constantTermIntegral_eq_zero_of_cuspidalPiece`. Let `P₀` and `R` be subgroups of `G₀` with
`j(u) = U.lift h (ofAdd Y)` for some `Y` whenever `u ∈ R`. Let `W` be a subspace of `V`, stable
under `ρ(P₀)`, and contained in the span of the vectors `ρ u w - w` with `u ∈ R` and `w ∈ W`.
Then for `w ∈ W`, `g ∈ P₀`, and `y ∈ E` commuting with every `j(g')`, the constant term of `T w`
at `y * j g` along `h` is `0`.

Proof: by the intertwining property the constant term of `T x` at `y * j g` is that of
`T (ρ g x)` at `y`. Since `y` commutes with `j(u) = U.lift h (ofAdd Y)`, the constant term of
`T (ρ u w')` at `y` is that of `T w'` at `U.lift h (ofAdd Y) * y`, which equals the constant term
at `y` by `constantTermIntegral_lift_mul`. So the vectors `ρ u w' - w'` lie in the kernel of the
form `constantTermIntegralForm` at `y`, hence so does their span, and that span contains
`ρ g w ∈ W`.

`CompatibleBorelLift.eq_zero_of_cuspidalPiece`. Let `L : CompatibleBorelLift U` and let `H` be a
subgroup of `E` containing `L(N(𝔸_K))` and every `s(γ)` with `γ` rational and `IsMir r γ`.
Let `ψ` be a continuous character of `𝔸_K`, trivial on `K` and not identically `1`. Let `P₀` be
a subgroup of `G₀` and `R h` a subgroup of `G₀` for each shape `h`, with `j(R h)` inside the
lifted radical `U.lift h` whenever `a, b > 0`. Suppose every `e ∈ H` has the form `y * j g` with
`g ∈ P₀` and `y` commuting with `j(G₀)`. Let `W` be stable under `ρ(P₀)` and, for every shape
with `a, b > 0`, contained in the span of the `ρ u w - w` with `u ∈ R h`, `w ∈ W`. If
`borelWhittakerCoefficient U ψ (T x)` vanishes on `H` for every `x ∈ V`, then `T w` vanishes on
`H` for every `w ∈ W`.

Proof: the previous result gives the vanishing of the constant terms of `T w` at every point of
`H`, for every shape with `a, b > 0`; then
`CompatibleBorelLift.eq_zero_of_borelWhittakerCoefficient_eq_zero` applies to `T w`.

## Use

Kazhdan and Patterson's own argument (pp. 123–126) is semilocal. They choose a finite set `S` of
places containing the archimedean places and at least one nonarchimedean place, pass to the
`S`-arithmetic group `Γ_S` in the cover `G̃_S` of `∏_{v ∈ S} GL_{r+1}(K_v)`, and form the tensor
product `T_S = ⊗_{v ∈ S} T_v` of the cuspidal pieces `T_v = V_{d-1}` of the local components. For
`f ∈ T(1) = T_S` the function `p ↦ θ(π₀(p) f)` on the cover of the mirabolic group over `S` is
expanded in a Fourier series by following the proof of Theorem 1 of Piatetski-Shapiro's *Euler
subgroups* (their reference [40]); every term of the expansion is a Whittaker coefficient.

This module is designed for a proposed one-place version of that step. There `G₀` is the cover
of `GL_{r+1}(K_v)` at one nonarchimedean place `v`, `j` its embedding into the adelic cover, `P₀`
the preimage of the mirabolic subgroup, `R h` the subgroups of the local cover that `j` sends into
the lifted block radicals, `W` a nonzero `P₀`-stable subspace contained in the spans of
differences above, and `T` a nonzero intertwiner from the local representation into the
automorphic functions. The subgroup `H` is the preimage of the mirabolic subgroup at `v`; its
elements are `y * j g` with `y` trivial at `v`, and such `y` commute with `j(G₀)`. The theorem
`CompatibleBorelLift.eq_zero_of_cuspidalPiece` uses the intertwiner `T`, the radical lifts `R h`
and this commuting factorization of the elements of `H` as hypotheses.
