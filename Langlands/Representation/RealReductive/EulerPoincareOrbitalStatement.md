# Euler–Poincaré functions with their orbital integrals

Module `Langlands.Representation.RealReductive.EulerPoincareOrbitalStatement`, namespace
`Langlands.RealReductive`. The module states one proposition,
`EulerPoincareOrbitalStatement R`, for a linear real reductive group
`R : RealReductiveGroup 𝔸 G`, and does not prove it. It is the entry S10.5′ of the design note
`notes/representation/real-reductive-groups-design.md` (WP10).

## Statement

Assume that `G` is the group of real points of a connected reductive group `𝐆` over `ℝ`
(`R.IsConnectedRealPoints` of the module `Langlands.Representation.RealReductive.InnerType`:
the image of `G` is all of `R.hull`, and `R.hull` lies in the Zariski closure of its identity
component), that `G` is connected as a topological space (`ConnectedSpace G`), and that
`⁰G = G` (`R.zeroGroup = ⊤`). The group `U(p, q)` satisfies the three hypotheses: it is the
group of real points of a connected group, it is connected, and its centre `U(1)` is compact.
Let `K = R.maximalCompact`. Let `F` be a finite-dimensional continuous representation of `G`
(a `HilbertRepresentation` with finite-dimensional space) and `(ρF, dF)` its Harish-Chandra
module (`IsHarishChandraModuleOf R F.toFrechet ρF dF`; for a finite-dimensional `F` every
vector is smooth and `K`-finite, and these are the restriction of `F` to `K` and its
differential). Let `μ` be a Haar measure on `⁰G = G` and `W` a neighbourhood of `K` in `G`.
Then there is `f : G → ℂ` that is smooth (for the exponential charts
`R.expChartedSpace`), compactly supported, with `tsupport f ⊆ W`, and bi-`K`-finite (the
span of the functions `g ↦ f(k₁ g k₂)`, `k₁, k₂ ∈ K`, is finitely generated), such that
simultaneously:

1. **Traces.** For every admissible Hilbert representation `π` of `G`
   (`IsAdmissibleLC π.action K`) whose Harish-Chandra module `(ρ, dπ)` has finite length,
   the operator `π(f) = ∫_G f(g) π(g) dμ(g)` is trace class with trace
   `ep(𝔤, K; π ⊗ F) = ∑_q (-1)^q dim H^q(𝔤, K; π ⊗ F)`
   (`HasTraceOn π.action R.zeroGroup μ f (R.eulerPoincare ρ dπ ρF dF)`, with
   `RealReductiveGroup.eulerPoincare` of the module
   `Langlands.Representation.RealReductive.Cohomology`).
2. **Non-elliptic orbital integrals.** For every `γ ∈ ⁰G` that is regular
   (`RealReductiveGroup.IsRegular`) and not elliptic regular
   (`RealReductiveGroup.IsEllipticRegular`), and for all orbital measure data
   `m : OrbitalMeasureData μ γ` (a Haar measure on the centralizer and the compatible measure
   on the quotient), the orbital integral `orbitalIntegralOn m f` is `0`.
3. **Elliptic orbital integrals.** For every elliptic regular `γ ∈ ⁰G` and all orbital
   measure data `m`, `m.centralizer(Z_G(γ)) · O_γ(f) = tr F(γ)`. The centralizer of an
   elliptic regular element is compact, so its measure has finite total mass; for the
   centralizer measure of mass one the orbital integral is `tr F(γ)`.

The numbers in 2 and 3 do not depend on the choice of `μ` once `f` is fixed by the traces:
replacing `μ` by `c μ` replaces `f` by `f / c` and the quotient measure by `c` times it.

## Scope

The hypothesis `R.IsConnectedRealPoints` is the setting of Clozel–Labesse 2011 (§1, printed
p. 107: the real points of a connected reductive group over `ℝ`), whose computation gives 2
and 3, and it contains `U(p, q)`, the case used by the design note. Such groups are of inner
type (`connectedRealPointsInnerType`, module
`Langlands.Representation.RealReductive.InnerTypeConnectedProof`), so they belong to
Harish-Chandra's class and admit Arthur's multipliers. Some hypothesis of this kind is needed
for 2. For a group of the linear class that is not the group of real points of a connected
group, the Library's regularity (`IsRegular`: the Weyl discriminant `D_ℓ`, at the least index
`ℓ` that occurs on the identity component, is non-zero) admits points whose centralizer is not
a torus. An example: `G = SL₂(ℝ) × C` with `C = {(a, b) ∈ O(2)² : det a = det b}`, whose
Zariski closure has two components, which has `⁰G = G`, and `γ = (1, r)` for a pair `r` of
reflections. Then `D_3(γ) ≠ 0`, the centralizer `SL₂(ℝ) × Z_C(r)` is not compact, and, for
suitable measures, the orbital integral at `γ` of a function with property 1 (for trivial
`F`) is the value at `1` of a function on `SL₂(ℝ)` with the Euler–Poincaré traces of
`SL₂(ℝ)`. That value is not `0`, because `SL₂(ℝ)` has discrete series (Clozel–Labesse 2011,
§4, printed p. 112: `f_ep^I(1) = (−1)^{q(I)} d(I)` for the measure normalized there).

The hypothesis `ConnectedSpace G` makes the maximal compact subgroup `K` connected (by the
Cartan decomposition `G ≅ K × 𝔭`), which the derivation of 2 and 3 below uses to obtain
Assumption 2.1 of Clozel–Labesse 2011 from `μ_F ≠ 0`. The printed proof of their Lemma 3.1
argues one regular point at a time and does not give this for disconnected `G`. An example:
the full group `G` of real points of `SO(2, 1)`, for the form `diag(1, 1, −1)`, which
satisfies `R.IsConnectedRealPoints` and `⁰G = G` and has two connected components. There `K`
consists of the matrices `diag(B, det B)` with `B ∈ O(2)`; for trivial `F` the density of
`μ_F` at the rotation through the angle `ϕ` is `2 − 2 cos ϕ`, so `μ_F ≠ 0`; but
`r = diag(1, −1, −1) ∈ K` is regular, and its centralizer contains the split torus of the
last two coordinates. So Assumption 2.1 fails at `r`, and Proposition 3.3 does not apply to
it. (The value `0` of 2 at such points is still expected, from the vanishing of the traces of
`f` on the representations induced from proper parabolic subgroups, but no available source
prints the argument for disconnected `G`, and the statement does not claim it.)

## Sources

- Labesse, *Pseudo-coefficients très cuspidaux et K-théorie*, Math. Ann. 291 (1991):
  §7, Proposition 12 and its proof, printed pp. 615–616, for the identity automorphism, gives
  a function with the trace identity 1 for every admissible representation of finite length
  of a group of Harish-Chandra's class, not necessarily connected, with cohomology relative
  to `K`. Write `E` for Labesse's coefficient system: his cohomology is that of `π ⊗ Ě`, and
  his function is the regularization by an Arthur multiplier `φ` with `φ̂(ν_E) = 1` of the
  measure on `K` with density `k ↦ conj χ_{P,E}(k)`, where `χ_{P,E}` is the character of the
  virtual representation `∑_i (−1)^i Λ^i 𝔭_ℂ ⊗ E` of `K` (printed p. 615; the bar is dropped
  in the text of p. 616). Substitute `E = F^∨`, so that `Ě = F`. The representations `Λ^i 𝔭`
  are real, and `conj tr F^∨(k) = tr F(k)` on the compact group `K`, so the density becomes
  `tr F(k) · det(1 − Ad(k) | 𝔭)`, the multiplier is normalized by `α̂(χ_{F^∨}) = 1`, and the
  measure is the measure `μ_F` below. Proposition 4, printed p. 611, gives the smooth,
  compactly supported, bi-`K`-finite regularization of a `K`-finite measure on `K` and its
  traces. Proposition 11, printed p. 614, is the case of `𝐆(ℝ)` for `𝐆` semisimple and
  simply connected, and Proposition 5, printed p. 611, the traces of the regularized
  measures.
- Clozel–Labesse, *Orbital integrals and distributions*, in *On certain L-functions*, Clay
  Math. Proc. 13 (2011), pp. 107–115, with `θ = 1`. In §2–3 (printed pp. 108–112), `G` is the
  group of real points of a connected reductive group over `ℝ`, `F` an irreducible
  finite-dimensional representation, and `μ_F` the measure on `K` with density
  `χ_F(k) = ∑_i (−1)^i tr(k | Λ^i 𝔭 ⊗ F) = det(1 − Ad(k) | 𝔭) tr F(k)` for the normalized
  Haar measure of `K`; its traces are the Euler–Poincaré numbers of `π ⊗ F`, the convention
  of the statement, and the Lefschetz function is its regularization by an Arthur
  multiplier `α` with `α̂(λ_{F̌}) = 1`. Assumption 2.1 (printed p. 108): every regular `δ ∈ K`
  has a compact abelian stable centralizer contained in `K` (for `θ = 1` the paper calls it
  equivalent to `rank G = rank K`). Lemma 3.1 (printed p. 111): either `μ_F = 0` or
  Assumption 2.1 holds; its proof shows that `χ_F(δ) = 0` at every regular `δ` whose
  centralizer's Lie algebra meets `𝔭`, which gives the alternative when `K` is connected (see
  *Scope* and *Derivation*). Lemma 3.2 (printed p. 111): the orbital
  integrals of the regularization do not depend on the multiplier; the proof uses the density
  theorem of Kottwitz–Rogawski with Delorme–Mezo. Theorem 2.2 (printed p. 109) computes the
  orbital integrals of `μ_F`, and Proposition 3.3 (printed p. 112) concludes: at a regular
  semisimple `δ`, `∫_{I_δ \ G} φ_F(x⁻¹ δ x) dẋ = vol(I_{δ₁} \ K) tr F(δ₁)` if `δ` has a
  conjugate `δ₁ ∈ K`, and `0` otherwise, where `I_δ` is the stable centralizer. No
  connectedness of centralizers is assumed. The proof of Proposition 3.3 uses its hypothesis
  that the Lefschetz numbers are not all zero only through Lemma 3.1, to have Assumption 2.1.
- Clozel–Labesse, *Changement de base pour les représentations cohomologiques de certains
  groupes unitaires*, Appendice A of Labesse, Astérisque 257 (1999), Théorème A.1.1, printed
  p. 121, is the earlier form, for trivial coefficients and connected stable centralizers;
  §4 of the paper of 2011 corrects its signs at singular elements, which the statement does
  not use.

## Derivation

The statement combines these results as follows.

- **Reduction to irreducible `F`.** The three properties are additive in `F`: for a short
  exact sequence `0 → F₁ → F → F₂ → 0` the long exact cohomology sequence (all spaces
  finite-dimensional, as `π` has finite length) gives
  `ep(𝔤, K; π ⊗ F) = ep(𝔤, K; π ⊗ F₁) + ep(𝔤, K; π ⊗ F₂)`, and
  `tr F(γ) = tr F₁(γ) + tr F₂(γ)`. So `f = ∑_i f_i`, the sum over the composition factors
  `F_i` of `F` of functions with the properties for `F_i`, has them for `F`, with the same
  support, smoothness and bi-`K`-finiteness. Let now `F` be irreducible, so that it has one
  infinitesimal character, and let `f = (μ_F)_α` for an Arthur multiplier with
  `α̂(χ_{F^∨}) = 1`.
- **Support (the condition `tsupport f ⊆ W`).** A multiplier given by a Paley–Wiener function
  of exponential type `r` moves supports by at most `r`, so `(μ_F)_α` is supported in
  `K · exp(𝔭_r)`, the points at distance at most `r` from `K`; as `K` is compact, this set lies
  in `W` for small `r`. This is the support clause (M3) of the multiplier item S11.0 of the
  design note, applied to the measure `μ_F`; Arthur's support bound for functions (Arthur
  1983, Theorem III.4.2, printed pp. 86–88, and Corollary 4.3, the support bound for test
  functions, printed p. 88) is not printed for
  measures on `K`, and Labesse's Proposition 4 gives the regularization without the radius.
- **Traces (1).** `G` is of Harish-Chandra's class (section *Scope*), so Labesse's
  Proposition 12 for the identity automorphism, with `E = F^∨`, gives 1 for every
  admissible representation of finite length.
- **Regular points.** For `G = 𝐆(ℝ)`, `D_ℓ` is a regular function on `𝐆`, not zero on the
  Zariski dense subgroup `G⁰`, and `D_ℓ(γ) ≠ 0` exactly when `γ` is regular semisimple in
  `𝐆`. Then the identity component of the centralizer of `γ` in `𝐆` is a maximal torus
  `𝐓`, which for `θ = 1` is the stable centralizer of Clozel–Labesse, and `I_γ = 𝐓(ℝ)` has
  finite index in the centralizer `Z_G(γ)` of the statement. For a Haar measure on `Z_G(γ)`,
  restricted to `I_γ`, `vol(Z_G(γ)) = [Z_G(γ) : I_γ] vol(I_γ)` and
  `∫_{I_γ \ G} = [Z_G(γ) : I_γ] ∫_{Z_G(γ) \ G}`, so `m · O_γ(f)` is the same for both groups,
  and so is the vanishing of `O_γ(f)`.
- **Values (2), (3).** If `μ_F = 0`, then `f = 0` and its traces are `0`, so the
  Euler–Poincaré numbers are `0`; at an elliptic regular `γ`, conjugate to `t ∈ K` with
  compact centralizer in `K` (below), `Ad(t)` fixes no non-zero vector of `𝔭`, so
  `det(1 − Ad(t) | 𝔭) ≠ 0` and `χ_F(t) = 0` give `tr F(γ) = 0`. Otherwise Assumption 2.1 holds,
  by the argument of Lemma 3.1 completed with the connectedness of `K`: let `T_K` be a
  maximal torus of `K`; every element of the connected compact group `K` is conjugate into
  `T_K`, and `χ_F` is a class function, so `χ_F ≠ 0` on `T_K`; as
  `χ_F(t) = det(1 − Ad(t) | 𝔭) tr F(t)`, no non-zero vector of `𝔭` is fixed by `T_K`, so the
  Lie algebra `𝔱_K` of `T_K` is a Cartan subalgebra of `𝔤`; a regular `δ ∈ K` is conjugate in
  `K` to some `t ∈ T_K`, and the Lie algebra of `Z_G(t)` contains `𝔱_K` and has dimension
  `rank 𝔤`, so it is `𝔱_K ⊂ 𝔨`; `Z_G(t)` is stable under the Cartan involution, so
  `Z_G(t) = Z_K(t) · exp(𝔷_𝔭(t)) = Z_K(t)` is compact and lies in `K`, and so does its subgroup
  `I_t` (the stable centralizer is abelian, being the group of real points of a torus).
  Then Lemma 3.2 lets the computation of Proposition 3.3 apply to the function `f`
  of the trace identity, and with `vol(K) = 1`, `vol(I_{δ₁} \ K) = 1 / vol(I_{δ₁})`, so
  `vol(I_γ) · O_γ(f) = tr F(γ)` when `γ` is conjugate into `K` and `O_γ(f) = 0` otherwise.
  Under Assumption 2.1 a regular `γ` is conjugate into `K` exactly when it is elliptic
  regular: a compact `Z_G(γ)` lies in a conjugate of `K` (the maximal compact subgroups are
  conjugate), and contains `γ`; conversely, for `γ ∈ K` the stable centralizer is compact,
  and so is `Z_G(γ)`, which contains it with finite index. With the previous item this gives
  2 and 3 for the orbital measure data of the statement.

## Use

The statement is the case `θ = 1` of the Lefschetz functions of the design note's WP11, and
it supplies the function `f` of the real place `U(p, q)` in the association statement S11.7.
For compact `G` the function `tr F / μ(G)` has properties 1–3 (Schur orthogonality).
