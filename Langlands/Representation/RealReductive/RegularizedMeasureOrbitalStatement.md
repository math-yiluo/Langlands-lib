# Orbital integrals of functions with the traces of a central measure on `K`

Module `Langlands.Representation.RealReductive.RegularizedMeasureOrbitalStatement`, statement
`Langlands.RealReductive.RegularizedMeasureOrbitalStatement`. Nothing is proved here.

A smooth function on `G` whose traces are those of a central measure `φ dk` on the maximal
compact subgroup `K` has explicit regular orbital integrals: `φ(k) / det(1 − Ad(k) | 𝔭)`, for
the centralizer measure of mass one, at an elliptic regular `k ∈ K`, and `0` at the regular
elements that are not elliptic. The Euler–Poincaré functions are the case
`φ = tr F · det(1 − Ad | 𝔭)` (section *Use*).

## Statement

Assume that `G` is the group of real points of a connected reductive group `𝐆` over `ℝ`
(`R.IsConnectedRealPoints`, module `Langlands.Representation.RealReductive.InnerType`), that
`G` is connected as a topological space (`ConnectedSpace G`), that `⁰G = G`
(`R.zeroGroup = ⊤`), and that `G` has an elliptic regular element (`R.IsEllipticRegular`,
module `Langlands.Representation.RealReductive.Regular`: regular, with compact centralizer in
`⁰G`), which for such `G` amounts to a compact Cartan subgroup. The group `U(p, q)`
satisfies these hypotheses. Let `K = R.maximalCompact` and `dk = R.maximalCompactHaar`, the
Haar measure of `K` of total mass one (module `Langlands.Representation.RealReductive.Induction`).

Let `φ : G → ℂ` be such that its restriction to `K` is continuous, invariant under
conjugation by `K` (`φ(k x k⁻¹) = φ(x)` for `k, x ∈ K`) and `K`-finite (its left translates by
`K`, as functions on `K`, span a finitely generated, that is finite-dimensional, space); so
`φ|_K` is a finite linear combination of characters of irreducible representations of `K`.
Only `φ|_K` enters. Let `μ` be a Haar measure on `⁰G = G`, and let `f : G → ℂ` be smooth (for
the charted structure `R.expChartedSpace`), compactly supported and bi-`K`-finite, such that
for every admissible Hilbert representation `π` of `G` (`IsAdmissibleLC`) whose
Harish-Chandra module `(ρ, dπ)` has finite length there is `c ∈ ℂ` with

- `∫_K φ(k) π(k) dk` trace class with trace `c` (`HasTraceOn V.action R.maximalCompact
  R.maximalCompactHaar φ c`), and
- `∫_G f(g) π(g) dμ(g)` trace class with trace `c` (`HasTraceOn V.action R.zeroGroup μ f c`).

Then:

1. at every regular `γ ∈ ⁰G` that is not elliptic regular, the orbital integral
   `O_γ(f) = orbitalIntegralOn m f` is `0` for all orbital measure data `m` (module
   `Langlands.Representation.RealReductive.OrbitalIntegral`: a Haar measure on the centralizer
   of `γ` in `⁰G` and a compatible quotient measure for `μ`);
2. at every elliptic regular `k ∈ K` and for all orbital measure data `m` at `k` whose
   centralizer measure has total mass `m(Z)`,
   `m(Z) · det(1 − Ad(k) | 𝔭) · O_k(f) = φ(k)`.

In 2 the determinant is written as the determinant on `𝔤 = R.lieAlgebra` of
`1 − Ad(k) ∘ P`, where `Ad(k) = R.maximalCompactAdjoint k` (module
`Langlands.Representation.RealReductive.Pair`) and `P` is the projection of `𝔤` onto
`𝔭 = R.pSpace` along `𝔨 = R.realKAlgebra` (`Submodule.projectionOnto` with the
complementarity `R.isCompl_realKAlgebra_pSpace`). As `Ad(k)` preserves `𝔨` and `𝔭` (`k` is
fixed by the Cartan involution), `1 − Ad(k) ∘ P` is the identity on `𝔨` and `1 − Ad(k)` on
`𝔭`, so its determinant is `det(1 − Ad(k) | 𝔭)`. At an elliptic regular `k ∈ K` this
determinant is not zero (*Derivation*), so 2 says `m(Z) · O_k(f) = φ(k) / det(1 − Ad(k) | 𝔭)`.
The product `m(Z) · O_k(f)` does not depend on the choice of the centralizer measure.

The hypothesis on `f` is a condition on traces only; in the applications `f` is the
regularization of the measure `φ dk` by an Arthur multiplier normalized at the infinitesimal
characters where the traces of `φ dk` are supported. The statement is the case `θ = 1` of
the orbital-integral computation of Clozel–Labesse 2011 in the form of a general density.

## Scope

The statement makes four separate assumptions: `R.IsConnectedRealPoints`, `ConnectedSpace G`,
`⁰G = G`, and the existence of an elliptic regular element. `R.IsConnectedRealPoints` is the
setting of Clozel–Labesse 2011 (§1, printed p. 107) and makes `G` of inner type
(`connectedRealPointsInnerType`), hence of Harish-Chandra's class, as Arthur's multipliers
require. `ConnectedSpace G` makes `K` connected (Cartan decomposition), which the derivation
uses to obtain Assumption 2.1 of Clozel–Labesse at every regular point of `K`. The first
assumption does not imply the second. An example is the full group `G` of real points of
`SO(2, 1)`, for the form `diag(1, 1, −1)`. It satisfies `R.IsConnectedRealPoints` and
`⁰G = G` and has two connected components. Its maximal compact subgroup `K` consists of the
matrices `diag(B, det B)` with `B ∈ O(2)`, and contains the regular element
`r = diag(1, −1, −1)`, whose centralizer contains the split torus of the last two
coordinates; so Assumption 2.1 fails at `r`. `U(p, q)` satisfies all four assumptions. The
elliptic regular element plays the part of the hypothesis `μ_F ≠ 0` of the Euler–Poincaré
case (Proposition 3.3 of Clozel–Labesse 2011): for a general density `φ` it is not implied
by `φ ≠ 0`. Without a
compact Cartan subgroup the statement would only claim the vanishing 1, which is expected
(the traces of `f` then vanish on all tempered representations) but is not printed in this
form.

## Sources

- Clozel–Labesse, *Orbital integrals and distributions*, in *On certain L-functions*, Clay
  Math. Proc. 13 (2011), pp. 107–115, with `θ = 1`. §2 (printed pp. 108–109): `G` the group
  of real points of a connected reductive group over `ℝ`, Haar measures fixed on `G` and on
  `K`, and `μ` the measure on `K` given by a smooth function `χ` on `K`. Assumption 2.1
  (printed p. 108): every regular `δ ∈ K` has a compact abelian stable centralizer `I_δ`
  contained in `K`. Theorem 2.2 (printed p. 109): under Assumption 2.1 the orbital integral
  of `μ` at a regular `δ` is defined, and if `δ` has a conjugate `δ₁ ∈ K` and `χ` is invariant
  under conjugation by `K`, `O_δ(μ) = (J^K(δ₁) / J^G(δ₁)) χ(δ₁) vol(I_{δ₁} \ K)`, with
  `J^G(δ) = det(1 − Ad(δ) | 𝔤 / 𝔦_δ)` and `J^K(δ) = det(1 − Ad(δ) | 𝔨 / 𝔦_δ)`, introduced
  on the compact locus (printed p. 108), where these determinants are positive. The proof
  of Theorem 2.2 (printed pp. 109–110) supplies the integration formulas used below. They
  are written here with the Jacobian of the Haar change of variables, the absolute value
  `D^G(tδ) = |det(1 − Ad(tδ) | 𝔤 / 𝔦_δ)|`, which equals `J^G(tδ)` on the compact locus
  (see the Derivation). For a strongly regular `δ` (centralizer equal to `I_δ`) the map
  `I_δ \ G × I_δ → G, (x, t) ↦ x⁻¹ t δ x` is a local diffeomorphism near `t = 1` with
  Jacobian `D^G(tδ)`, one to one for `t` in a small neighbourhood of `1`. Let `ϕ = ϕ₀ ψ`,
  with `ϕ₀` smooth, invariant under conjugacy and supported near the orbit of `δ`, and `ψ`
  smooth, compactly supported and equal to `1` on a neighbourhood of `K`. Then
  `∫_G ϕ(x) h(x) dx = ∫_{I_δ} D^G(tδ) ϕ₀(tδ) ∫_{I_δ \ G} h(x⁻¹ t δ x) dẋ dt` for a function
  `h` with `ψ = 1` on its support (printed for the regularizations `f_α` of `μ`), and
  `∫_K ϕ(k) χ(k) dk = ∫_{I_δ} J^K(tδ) ϕ₀(tδ) ∫_{I_δ \ K} χ(k⁻¹ t δ k) dk̇ dt` when
  `δ ∈ K`. The function `t ↦ O_{tδ}` is smooth for `t` near `1`, and the result extends by
  continuity from the strongly regular elements to all regular ones (end of the proof,
  printed p. 110). Lemma 3.2 (printed p. 111) and its proof: the regularization of `μ_F`
  by an Arthur multiplier `α` tends to `μ_F` as a distribution when `α` tends to the
  Dirac measure. The proof pairs it with a test function by the Plancherel formula and uses
  only `π(μ_{F,α}) = α̂(λ_π) π(μ_F)` and dominated convergence. The orbital integrals of
  smooth compactly supported functions are determined by their traces, by the density
  theorem of Kottwitz–Rogawski, whose hypotheses Delorme–Mezo verified. Proposition 3.3
  (printed p. 112) applies Theorem 2.2 to the density `χ_F = det(1 − Ad | 𝔭) tr F`, for
  which the regularizations have orbital integrals independent of `α`. Theorem 2.2 is
  printed for a general `χ`.
- Labesse, *Pseudo-coefficients très cuspidaux et K-théorie*, Math. Ann. 291 (1991),
  Proposition 4 (printed p. 611): for a smooth compactly supported `W`-invariant density `α`
  on the Cartan subalgebra and a `K`-finite measure `ϕ` on `K` there is `f ∈ C_c^∞(G)`,
  bi-`K`-finite, with `π(f) = α̂(ν_π) π(ϕ)`. The proof follows Arthur's Theorem III.4.2 and
  shows that `λ ↦ α̂(ν_σ + λ) I(σ, λ, ϕ)` lies in the Paley–Wiener space, as `α̂` is the
  Fourier transform of a smooth compactly supported density and the operators
  `I(σ, λ, ϕ)` of the induced representations do not depend on `λ`.
- Arthur, *A Paley-Wiener theorem for real reductive groups*, Acta Math. 150 (1983),
  Theorem III.4.1 (printed p. 85), the Paley–Wiener theorem for bi-`K`-finite functions (for
  each finite set of `K`-types, a topological isomorphism between the functions supported
  in the set `G_N` of the `k₁ exp(H) k₂` with `‖H‖ ≤ N` and the Paley–Wiener functions of
  exponential type `N`), Theorem III.4.2 (printed pp. 86–88): for a `W`-invariant
  compactly supported distribution `α` on the Cartan subalgebra and a bi-`K`-finite
  `f ∈ C_c^∞(G)` there is a unique bi-`K`-finite `f_α ∈ C_c^∞(G)` with
  `π(f_α) = α̂(ν_π) π(f)`, and Corollary 4.3 (printed p. 88), the bound for the support of
  `f_α` by the radii of the supports of `f` and `α`.

## Derivation

The statement is derived from these results as follows.

- **Compact Cartan subgroup in `K`.** Let `γ` be elliptic regular. Its centralizer `Z` in
  `G = ⁰G` is compact, so it lies in a conjugate of `K` (the maximal compact subgroups of
  `G` are conjugate). For `G = 𝐆(ℝ)` the Library's regularity (`D_ℓ(γ) ≠ 0`) is regular
  semisimplicity in `𝐆`, so the Lie algebra of `Z` is a Cartan subalgebra `𝔥` of `𝔤`. After
  conjugation `𝔥 ⊂ 𝔨`, and `𝔥` is a maximal abelian subalgebra of `𝔨` (it is its own
  centralizer in `𝔤`), the Lie algebra `𝔱_K` of a maximal torus `T_K` of `K`.
- **Assumption 2.1 at every regular point of `K`.** `K` is connected, so a regular `δ ∈ K`
  is conjugate in `K` to some `t ∈ T_K`. The Lie algebra of `Z_G(t)` contains `𝔱_K` and has
  dimension `rank 𝔤`, so it is `𝔱_K ⊂ 𝔨`; `Z_G(t)` is stable under the Cartan involution, so
  `Z_G(t) = Z_K(t) · exp(𝔷_𝔭(t)) = Z_K(t)` is compact and lies in `K`, and so does the stable
  centralizer `I_t ⊂ Z_G(t)`, the group of real points of a torus. In particular
  `Ad(t)` fixes no non-zero vector of `𝔭`, and `det(1 − Ad(t) | 𝔭) ≠ 0`.
- **The density.** Let `μ_φ = φ dk`, a measure on `K` given by a smooth function (a
  `K`-finite continuous function on `K` is a finite sum of matrix coefficients) invariant
  under conjugation by `K`. For a regular `δ ∈ K`, `𝔦_δ ⊂ 𝔨` and `𝔤 / 𝔦_δ = 𝔨 / 𝔦_δ ⊕ 𝔭` as
  `Ad(δ)`-modules, so `J^G(δ) / J^K(δ) = det(1 − Ad(δ) | 𝔭)`. These determinants are
  positive: `Ad(δ)` is orthogonal for an `Ad(K)`-invariant inner product on `𝔤` and fixes
  no non-zero vector of `𝔤 / 𝔦_δ`, so its eigenvalues on `𝔨 / 𝔦_δ` and on `𝔭` are `−1`
  and pairs `e^{±iϑ}` with `e^{iϑ} ≠ 1`, contributing factors `2` and
  `|1 − e^{iϑ}|² > 0`. Hence `D^G(δ) = J^G(δ)` for regular `δ ∈ K`. With `vol(K) = 1`,
  `vol(I_δ \ K) = 1 / vol(I_δ)`. Theorem 2.2 gives the value
  `φ(δ) / (vol(I_δ) det(1 − Ad(δ) | 𝔭))` for the orbital integral of `μ_φ` itself, which the
  paper defines through wave-front sets. The items below show that `f` has these orbital
  integrals. They do not pass through the orbital integrals of `μ_φ`, but compare `f` with
  `μ_φ` against smooth test functions only, along the proof of Theorem 2.2.
- **Regularizations with the same orbital integrals.** Fix a smooth `W`-invariant
  probability density `α` on the Cartan subalgebra with support in the ball of radius `1`,
  and put `α_ε(H) = ε^{−d} α(H / ε)` for `0 < ε ≤ 1` (`d` the dimension), so that
  `α̂_ε(ν) = α̂(εν)`. Let `f_ε` be given by Arthur's Theorem III.4.2 from `f` and `α_ε`,
  and `g_ε` by Labesse's Proposition 4 from `μ_φ` and `α_ε`. For `π` irreducible with
  infinitesimal character `ν_π`,
  `tr π(f_ε) = α̂_ε(ν_π) tr π(f) = α̂_ε(ν_π) tr π(μ_φ) = tr π(g_ε)`, and by additivity along
  composition series the same holds for all admissible `π` of finite length. By the density
  theorem used in Lemma 3.2, `f_ε` and `g_ε` have the same orbital integrals at every
  regular semisimple element.
- **Supports and limits.** Let `f` be supported in `G_N`. By Corollary 4.3 of Arthur,
  `f_ε` is supported in `G_{N+1}`. By the proof of Labesse's Proposition 4, the transform
  of `g_ε` is a Paley–Wiener function of the exponential type of `α̂_ε`, at most `1`, so
  `g_ε` is supported in `G_1` by Arthur's Theorem III.4.1. Fix `ψ ∈ C_c^∞(G)` equal to `1`
  on a neighbourhood of `G_{N+1}`. As `ε → 0`, `α̂_ε f̂ → f̂` in the Paley–Wiener space of
  type `N + 1` and of the `K`-types of `f`, so `f_ε → f` in `C_c^∞(G)` by Theorem III.4.1.
  The argument of the proof of Lemma 3.2, which uses only
  `π(g_ε) = α̂_ε(ν_π) π(μ_φ)`, gives `∫_G g_ε ϕ dx → ∫_K φ ϕ dk` for every `ϕ ∈ C_c^∞(G)`.
- **Testing near a strongly regular orbit.** Let `δ` be strongly regular. As orbital
  integrals are invariant under conjugation, we may assume `δ ∈ K` when `δ` has a conjugate
  in `K`. Let `V` be a neighbourhood of `1` in `I_δ` on which the map
  `(x, t) ↦ x⁻¹ t δ x` of the proof of Theorem 2.2 is one to one, `b ∈ C_c^∞(V)`, and `ϕ₀`
  the smooth function invariant under conjugacy with `ϕ₀(x⁻¹ t δ x) = b(t)` for `t ∈ V`,
  supported in the conjugacy classes of the `tδ`, as in that proof. Put `ϕ = ϕ₀ ψ`. The
  first integration formula of that proof, applied to `f_ε`, `g_ε` and `f` (all supported
  where `ψ = 1`), and the equality of the orbital integrals of `f_ε` and `g_ε` give
  `∫_G f_ε ϕ dx = ∫_V D^G(tδ) b(t) O_{tδ}(f_ε) dt = ∫_V D^G(tδ) b(t) O_{tδ}(g_ε) dt
  = ∫_G g_ε ϕ dx`. Letting `ε → 0` by the previous item,
  `∫_V D^G(tδ) b(t) O_{tδ}(f) dt = ∫_G f ϕ dx = ∫_K φ ϕ dk`. If `δ ∈ K`, the second
  integration formula (which needs `I_δ ⊂ K`, Assumption 2.1 at `δ`) and the invariance of
  `φ` under conjugation by `K` give
  `∫_K φ ϕ dk = ∫_V J^K(tδ) b(t) vol(I_δ \ K) φ(tδ) dt`. If `δ` has no conjugate in `K`,
  then `Z_G(δ)` is not compact (last item), nor is its finite-index subgroup `I_δ`; for
  `t ∈ I_δ` the centralizer of `tδ` contains `I_δ`, so `tδ` has no conjugate in `K`
  either, `ϕ₀` vanishes on `K`, and `∫_K φ ϕ dk = 0`. Both sides are continuous in `t ∈ V`
  (the smoothness of `t ↦ O_{tδ}` near `1` in the proof of Theorem 2.2) and `b` is
  arbitrary, so at `t = 1`, `D^G(δ) O_δ(f) = J^K(δ) vol(I_δ \ K) φ(δ)` for `δ ∈ K`, which
  is `vol(I_δ) · det(1 − Ad(δ) | 𝔭) · O_δ(f) = φ(δ)` as `D^G(δ) = J^G(δ)` (previous
  items), and `D^G(δ) O_δ(f) = 0` when `δ` has no conjugate in `K`, so `O_δ(f) = 0`, as
  `D^G(δ) > 0` (`Ad(δ)` fixes no non-zero vector of `𝔤 / 𝔦_δ` at strongly regular `δ`).
- **All regular points.** For `θ = 1` the stable centralizer of a regular `δ` is
  `I_δ = 𝐓(ℝ)`, `𝐓 = Z_𝐆(δ)⁰` the maximal torus containing `δ`, and `I_{tδ} = I_δ` for the
  regular `tδ`, `t ∈ I_δ`. Such a `tδ` fails to be strongly regular only when `w(tδ) = tδ`
  for some `w ≠ 1` in the Weyl group of `𝐓`, that is, when `t` lies in one of finitely
  many cosets of proper closed subgroups of `𝐓(ℝ)`; so the strongly regular `tδ` are dense
  near `δ`. Both identities of the previous item, with a Haar measure on `I_δ` fixed, are
  continuous in `t` near `1`, so they extend to every regular `δ`, as at the end of the
  proof of Theorem 2.2.
- **The orbital measure data of the statement.** The stable centralizer `I_δ = 𝐓(ℝ)` of a
  regular `δ` has finite index in the centralizer `Z_G(δ)` used by `OrbitalMeasureData`. For a Haar measure on `Z_G(δ)`
  restricted to `I_δ`, `vol(Z_G(δ)) = [Z_G(δ) : I_δ] vol(I_δ)` and
  `∫_{I_δ \ G} = [Z_G(δ) : I_δ] ∫_{Z_G(δ) \ G}`, so `m(Z) · O_δ(f)`, and the vanishing of
  `O_δ(f)`, are the same for both groups.
- **Conjugacy into `K`.** A regular `γ` is conjugate into `K` exactly when it is elliptic
  regular: a compact `Z_G(γ)` lies in a conjugate of `K` and contains `γ`; conversely, for
  `γ ∈ K` the centralizer is compact by the second item. This gives 1, and 2 with
  `δ = k`.

## Use

- **Euler–Poincaré functions.** For a finite-dimensional representation `F` of `G`, the
  density `φ = tr F · det(1 − Ad | 𝔭) = ∑_i (−1)^i tr(Λ^i 𝔭 ⊗ F)` on `K` has the traces
  `ep(𝔤, K; π ⊗ F)` (Labesse 1991, §7, p. 615, with `E = F^∨`), and
  `φ(k) / det(1 − Ad(k) | 𝔭) = tr F(k)`; so 1 and 2 give clauses (ii) and (iii) of the
  Euler–Poincaré statement S10.5′ of the design note
  `notes/representation/real-reductive-groups-design.md` for any function with its
  clause (i).
- **Index functions.** For a group with a Hermitian grading `𝔤_ℂ = 𝔨_ℂ ⊕ 𝔭⁺ ⊕ 𝔭⁻` and a
  representation `E'` of `K`, the density `φ = ∑_i (−1)^i conj tr(Λ^i 𝔭⁻ ⊗ E')` of the index
  functions of Labesse 1991, §2, is `conj tr E' · det(1 − Ad | 𝔭⁺)`, and
  `det(1 − Ad(k) | 𝔭) = det(1 − Ad(k) | 𝔭⁺) det(1 − Ad(k) | 𝔭⁻)`, so 2 gives
  `m(Z) · O_k(f) = conj tr E'(k) / det(1 − Ad(k) | 𝔭⁻)` for a function `f` with the traces of
  `φ dk`. The trace identity of these functions is not stated in this module.
