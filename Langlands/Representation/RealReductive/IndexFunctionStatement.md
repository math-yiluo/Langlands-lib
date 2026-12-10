# Index functions with their orbital integrals

Module `Langlands.Representation.RealReductive.IndexFunctionStatement`, statement
`Langlands.RealReductive.IndexFunctionStatement`. Nothing is proved here.

An index function is a smooth function on `G` whose traces are the Dolbeault indices
`I(V; E)` of a Hermitian grading. Its regular orbital integrals are explicit: `0` at the
regular elements that are not elliptic, and `tr(k⁻¹ | E) / det(1 − Ad(k) | 𝔭⁻)` at an
elliptic regular `k ∈ K`, for the centralizer measure of mass one. It is the second
instance of `RegularizedMeasureOrbitalStatement`, next to the Euler–Poincaré functions of
`EulerPoincareOrbitalStatement`.

## Statement

Assume that `G` is the group of real points of a connected reductive group `𝐆` over `ℝ`
(`R.IsConnectedRealPoints`, module `Langlands.Representation.RealReductive.InnerType`), that
`G` is connected as a topological space (`ConnectedSpace G`), and that `⁰G = G`
(`R.zeroGroup = ⊤`). Let `K = R.maximalCompact`. The data are:

- a Hermitian grading `Hg : HermitianGrading R.harishChandraPair`, that is,
  `𝔤_ℂ = 𝔨_ℂ ⊕ 𝔭⁺ ⊕ 𝔭⁻` (module `Langlands.Representation.Archimedean.HermitianGrading`;
  the pair `R.harishChandraPair` and the predicate below are explained in
  `Langlands.Representation.RealReductive.IndexDensity`);
- a finite-dimensional complex vector space `E` with a representation `σK` of `K` and a Lie
  algebra map `σ : 𝔨_ℂ → End E` satisfying `R.IsKTypeDifferential σK σ` (continuous
  matrix coefficients, and `σ` the differential of `σK`);
- a Haar measure `μ` on `⁰G = G`;
- a neighbourhood `W` of `K` in `G`.

Then there is `f : G → ℂ`, smooth for the charted structure `R.expChartedSpace`, compactly
supported, with `tsupport f ⊆ W`, and bi-`K`-finite (the functions `g ↦ f(k₁ g k₂)`,
`k₁, k₂ ∈ K`, span a finitely generated space), such that:

1. for every admissible Hilbert representation `π` of `G` (`IsAdmissibleLC`) whose
   Harish-Chandra module `(ρ, dπ)` has finite length, `∫_G f(g) π(g) dμ(g)` is trace class
   with trace `I(V; E)` (`HasTraceOn V.action R.zeroGroup μ f`). Here
   `I(V; E) = Hg.dolbeaultIndex ρ dπ σK σ = ∑_{q ≤ dim 𝔭⁻} (−1)^q dim C^q(V; E)`, and the
   cochains `C^q(V; E) = Hg.dolbeaultCochains ρ dπ σK σ q` are the `K`- and
   `𝔨`-equivariant alternating maps from `(𝔭⁻)^q` to `Hom(E, V)` (module
   `Langlands.Representation.Archimedean.DolbeaultComplex`);
2. at every regular `γ ∈ ⁰G` that is not elliptic regular (module
   `Langlands.Representation.RealReductive.Regular`), the orbital integral
   `O_γ(f) = orbitalIntegralOn m f` is `0` for all orbital measure data `m` (module
   `Langlands.Representation.RealReductive.OrbitalIntegral`);
3. at every elliptic regular `k ∈ K` (written as `γ ∈ ⁰G` together with `k ∈ K` and
   `(k : G) = γ`), and for all orbital measure data `m` at `k` whose centralizer measure has
   total mass `m(Z)`,
   `m(Z) · det(1 − Ad(k) | 𝔭⁻) · O_k(f) = tr(σ_K(k⁻¹))`.
   The determinant is the complex determinant of `1 − Hg.minusAd k` on `𝔭⁻`. It is not zero
   at an elliptic regular `k` (*Derivation*), so 3 says
   `m(Z) · O_k(f) = tr(σ_K(k⁻¹)) / det(1 − Ad(k) | 𝔭⁻)`.

Clause 1 covers every admissible representation of finite length. When the Dolbeault
cochain spaces are infinite-dimensional, `dolbeaultIndex` is defined with `finrank = 0`;
for admissible `π` they are finite-dimensional (*Derivation*), so this does not happen.

## Scope

The hypotheses on `G` are those of `EulerPoincareOrbitalStatement` and
`RegularizedMeasureOrbitalStatement`. The groups `U(p, q)` satisfy them and have a Hermitian
grading: `H = diag(½ 1_p, −½ 1_q)`. A Hermitian grading forces a compact Cartan
subgroup: a Cartan subalgebra of `𝔨_ℂ` contains `H`, so its centralizer in `𝔤_ℂ` lies in
`ker ad H = 𝔨_ℂ`, and it is a Cartan subalgebra of `𝔤_ℂ`. This is why no elliptic regular
element is assumed, unlike `RegularizedMeasureOrbitalStatement`. A compact `G` has the
grading `H = 0` with `𝔭^± = 0`. Then `I(V; E) = dim Hom_K(E, V)`, every element of `G` is
elliptic, and `f = tr(σ_K(k⁻¹)) / μ(G)` works by Schur orthogonality.

The coefficient `E` is a representation of `K` only. Neither irreducibility nor an
extension to `G` is assumed. For the Harris group, `E` is the `K`-subrepresentation of a
representation of `G` annihilated by `𝔭⁻` (*Use*).

## Sources

- J.-P. Labesse, *Pseudo-coefficients très cuspidaux et K-théorie*, Math. Ann. 291 (1991),
  607–616. §1, p. 608: `G` of Harish-Chandra's class with `rank G = rank K`. §2, p. 609:
  the measure `ϕ_{P,γ}` on `K` and its trace `I(π; P, γ) = tr π(conj ϕ_{P,γ}) =
  dim Hom_K(γ ⊗ S⁺, π) − dim Hom_K(γ ⊗ S⁻, π)`, the index of a Dirac operator. p. 610:
  Proposition 2 (`I(π; P, γ) ≠ 0` only at one infinitesimal character, from
  Atiyah–Schmid (4.20)); the formula `I(π; P, γ) = ∫_K Θ_π conj χ_{P,γ} dk` for finite
  length. p. 611: Proposition 4 (a function `f` in `C_c^∞(G, K)` with
  `π(f) = ϕ̂(ν_π) π(ϕ)` for irreducible admissible `π`, the multiplier `ϕ̂` being the
  transform of a smooth, compactly supported, Weyl-invariant density on the Cartan space)
  and Proposition 5 (`tr π(conj f_{P,γ}) = I(π; P, γ)` for admissible `π` of finite length;
  the *fonction-indice*). These give clause 1 in Labesse's Dirac form. Labesse conjugates
  the measure and the test function in the trace; the `f` here integrates `f(g) π(g)` and
  plays the part of `conj f_{P,γ}`.
  For the chamber `P_n` of the roots in `𝔭⁺`, `ρ_n` half their sum, and the genuine
  coefficient `γ = E ⊗ e^{−ρ_n}` on the spin double cover `K̃`, Labesse's index is `I(V; E)`
  with the half-spin labels fixed by his printed character product on the inverse image of
  a maximal torus (p. 609, `tr S⁺ − tr S⁻ = ∏_{α ∈ P_n} (e^{α/2} − e^{−α/2})`, which equals
  `e^{ρ_n}` times the alternating character of `Λ 𝔭⁻`). His adjacent display writes `S⁺` and
  `S⁻` as the even and odd parts of an exterior algebra; read with the grading's `𝔭⁺` (twisted
  by `e^{−ρ_n}`), those labels swap in odd dimension and the index becomes
  `(−1)^{dim 𝔭⁻} I(V; E)`. Both displays are explained together in the Markdown of
  `Langlands.Representation.RealReductive.IndexDensity`. Source ID
  `labesse-1991-pseudo-coefficients-tres-cuspidaux`.
- L. Clozel, J.-P. Labesse, *Orbital integrals and distributions*, in *On certain
  L-functions*, Clay Math. Proc. 13 (2011), 107–115, Theorem 2.2, p. 109, with Lemma 3.2
  and Proposition 3.3, pp. 111–112 (`θ = 1`). Theorem 2.2 computes the orbital integrals of
  the compactly supported measure `φ dk` on `K`, for a continuous, `K`-finite class function
  `φ` on `K`: `0` at the regular elements that are not elliptic, and
  `m · det_ℝ(1 − Ad(k) | 𝔭) · O_k(φ dk) = φ(k)` at an elliptic regular `k ∈ K`. The passage
  to a smooth `f` with the traces of `φ dk`, by the argument of Lemma 3.2 and
  Proposition 3.3, is the derived statement `RegularizedMeasureOrbitalStatement`, with the
  real determinant on `𝔭` and right-hand side `φ(k)`. Clause 2 is its first conclusion. Clause 3 is its
  second conclusion for `φ = φ_E`, after the factor `det(1 − Ad(k) | 𝔭⁺)` is cancelled
  (*Derivation*); its `E`-dependent value holds only for this density.

## Derivation

*Clause 1.* Let `φ_E = R.indexDensity Hg σK`, the index density of
`Langlands.Representation.RealReductive.IndexDensity`. For an admissible `π` and the
representation `τ = Λ^q 𝔭⁻ ⊗ E` of `K`, `∫_K conj χ_τ(k) π(k) dk` (`dk` of mass one) has
finite rank and trace `dim Hom_K(τ, π)` (Schur orthogonality). A `K`-map `τ → π` has
finite-dimensional image, so it lands in the `K`-finite vectors. It satisfies the
`𝔨`-condition of the cochains by differentiation, because `dπ` and `σ` are the
differentials of `ρ` and `σ_K`. So `Hom_K(τ, π) = C^q(V; E)`, these spaces are
finite-dimensional, and `∫_K φ_E(k) π(k) dk` has trace `I(V; E)`, with no finite length
needed. A multiplier `α` regularizes `φ_E dk` into a function `f` with
`π(f) = α̂(ν_π) π(φ_E dk)` for irreducible admissible `π` (Labesse, Proposition 4, p. 611,
whose proof follows Arthur 1983, Théorème III.4.2, p. 86, as cited there; Arthur's
multipliers are introduced by Labesse on p. 610). That `f` is supported in a given
neighbourhood of `K` when the radius of `α` is small is clause (M3) of the multiplier item
S11.0 of the design note `notes/representation/real-reductive-groups-design.md`. Then
`α̂ = 1` is needed only where the index does not vanish. First let `E` be irreducible. Take
Casimir data `(a, b)` from a basis of `𝔤` orthonormal for the trace form and adapted to
`𝔨₀ ⊕ 𝔭`, so that the Casimir operator of `(a, b)` on the Harish-Chandra module is
`dπ(Ω)`. The element `casimirKPart a b = Ω_𝔨 − Z` of `U(𝔨_ℂ)` (module
`Langlands.Representation.Archimedean.HermitianGrading`) acts on `E` through `σ` by an
operator commuting with `σ_K`, hence by a scalar `c_E` (Schur). Then
`DolbeaultCasimirVanishingStatement` (module
`Langlands.Representation.Archimedean.DolbeaultCasimirVanishingStatement`) shows that the
index vanishes on every module on which `dπ(Ω) − c_E` is bijective, in particular on every
irreducible module on which `dπ(Ω)` is a scalar other than `c_E`. In Labesse's text the
corresponding step is Proposition 2, p. 610, with the whole infinitesimal character. A
multiplier that depends only on the value of the infinitesimal character on `Ω` and equals
`1` at `c_E` then gives clause 1 on irreducible `π`, and finite length follows by additivity
of both traces along a composition series. A reducible `E` is a direct sum of irreducible
`E_j` (`K` is compact); `φ_E = ∑_j φ_{E_j}` and `I(V; E) = ∑_j I(V; E_j)`, so the sum of the
functions for the `E_j` works. Item S10.5‴ of the design note
`notes/representation/real-reductive-groups-design.md` describes this reduction of clause 1
to the regularization of a central measure on `K` whose trace vanishes away from the
specified Casimir value.

*Clauses 2 and 3.* `RegularizedMeasureOrbitalStatement` applies to `φ = φ_E` and to the `f`
of clause 1. `φ_E` is continuous on `K` (because the matrix coefficients of `σ_K` are), a
class function, and `K`-finite. `G` has an elliptic regular element (*Scope*). Clause 2 is
its clause 1. Its clause 2 reads `m(Z) · det_ℝ(1 − Ad(k) | 𝔭) · O_k(f) = φ_E(k)`, and:

- `𝔭_ℂ = 𝔭⁺ ⊕ 𝔭⁻`, so `det_ℝ(1 − Ad(k) | 𝔭) = det(1 − Ad(k) | 𝔭⁺) · det(1 − Ad(k) | 𝔭⁻)`;
- `φ_E(k) = tr σ_K(k⁻¹) · det(1 − Ad(k⁻¹) | 𝔭⁻)` (`∑_i (−1)^i tr Λ^i A = det(1 − A)`);
- `det(1 − Ad(k⁻¹) | 𝔭⁻) = det(1 − Ad(k) | 𝔭⁺)`. Write `H = A + iB` with `A, B` central
  in `𝔨₀`. Then `ad A` and `ad B` commute and have imaginary eigenvalues on `𝔭_ℂ`, while
  `ad H` has eigenvalues `±1` there. So `ad A = 0` on `𝔭_ℂ`, and the complex conjugation of
  `𝔤_ℂ` along `𝔤` exchanges `𝔭⁺` and `𝔭⁻`. It commutes with `Ad(k)`, so the eigenvalues of
  `Ad(k)` on `𝔭⁻` are the conjugates `z̄_j` of its eigenvalues `z_j` on `𝔭⁺`. These have
  modulus one, so the eigenvalues of `Ad(k⁻¹)` on `𝔭⁻` are the `z_j`;
- `det(1 − Ad(k) | 𝔭⁺) ≠ 0`. A nonzero real `X ∈ 𝔭` fixed by `Ad(k)` would put the
  non-compact one-parameter group `exp(tX)` into the centralizer of `k` in `⁰G = G`.

Cancelling `det(1 − Ad(k) | 𝔭⁺)` gives clause 3.

*Check of the conventions.* For `U(1, 1)`, `K = {diag(a, b)}` and `H = diag(½, −½)`. Then
`𝔭⁺ = ℂ E₁₂`, on which `Ad(k)` acts by `z = a b̄`, and `𝔭⁻ = ℂ E₂₁`, on which it acts by
`z̄`. The element `k` is elliptic regular when `a ≠ b`. For trivial `E`,
`φ_E(k) = 1 − z` and clause 3 gives `m(Z) · O_k(f) = 1 / (1 − z̄)`. On the trivial
representation of `G` the index is `dim Hom_K(ℂ, ℂ) − dim Hom_K(𝔭⁻, ℂ) = 1`. By the Weyl
integration formula (compact Cartan subgroup `T = K` of volume one, Weyl group of `K`
trivial, the split Cartan subgroup contributing `0` by clause 2),
`∫_G f dμ = ∫_T |1 − z|² (1 − z̄)⁻¹ dt = ∫_T (1 − z) dt = 1`. The two agree. Take next
for `E` the character `k ↦ z`. Then `𝔭⁻ ⊗ E` is trivial, so the index on the trivial
representation is `0 − 1 = −1`, and clause 3 gives
`∫_G f dμ = ∫_T |1 − z|² z̄ (1 − z̄)⁻¹ dt = ∫_T (z̄ − 1) dt = −1`. With `𝔭⁺` in place of
`𝔭⁻`, or `tr σ_K(k)` in place of `tr σ_K(k⁻¹)`, this integral would be `0`.

## Use

`HarrisKottwitzIndexRealTestsStatement` (module
`Langlands.Shimura.PEL.HarrisKottwitzIndexRealTests`) states the existence of Kottwitz's
real test functions for the Harris group with their stable orbital values. Its Markdown
describes a proposed construction of the test function `f₁` that takes a Labesse index
function as input. That input uses the antiholomorphic tangent space `𝔭⁻` and the
`K`-subrepresentation `E'` of `ξ^∨` annihilated by `𝔭⁻`, with the index the Euler
characteristic of `Hom_K(Λ^• 𝔭⁻ ⊗ E', P)`. This statement with `E = E'` supplies such an
input: clause 1 gives its traces `I(V; E')`, and clause 3 gives its ordinary orbital
integrals at the elliptic regular elements of `K`. The further steps of that construction
(the stable sums, the passage from `G` to the Harris group and the extension to all
semisimple elements) are not part of this statement.
