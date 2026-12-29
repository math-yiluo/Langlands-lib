# Generic global parameters for split `Sp_{2n}` and `SO_{2n+1}`

This module defines the Satake characters of the split classical groups `splitBC K b n` and of
`GL_m` at the finite places of a number field `K`. It also defines the data for the cuspidal
spectra of the groups `GL_m` and the predicate `IsGenericGlobalParameter`. That predicate says
that a family of cuspidal automorphic representations of general linear groups is a generic
global parameter of an irreducible summand of the discrete spectrum of `splitBC K b n`, matched
through Satake parameters at every finite place except one. The module contains definitions
only.

Source: J. Arthur, *The endoscopic classification of representations: orthogonal and
symplectic groups*, AMS Colloquium Publications 61 (2013): §1.3–1.4 for global parameters and
their Satake families, §3.4 and Lemma 6.2.2 for the generic parameter of a globalization.

## Places, orders and residue cardinalities

For a finite place `v` of `K` (namespace `Langlands.Global`):

- `placeOrd v x = -WithZero.log (Valued.v x)` for `x ∈ K_v = v.adicCompletion K`. This is the
  normalized order: `1` on a uniformizer, additive on nonzero elements, and `0` at `0`.
- `placeResidueCard v = |𝒪_K / 𝔭_v|` (`Ideal.absNorm v.asIdeal`), as a real number `q_v`.

## Cuspidal spectra of `GL_m`

`GeneralLinearCuspidalData K m` is a structure bundling the arguments of the Library's
`fullAEL2CuspidalSubmodule` (module `Langlands.Automorphic.GroupSchemeFullAEL2`) for the group
scheme `GL_m = GroupScheme.GeneralLinear.groupScheme (Fin m) K`:

- the parabolic-dynamic input `hPD : ParabolicDynamicStatement`;
- `hG : IsConnectedReductive GL_m`;
- central split torus data `(T, i, hi, I, e, hc)`, together with the finite-index and
  finiteness instances and the right invariance of Haar measure on `normOneSubgroup K GL_m`.

For `D : GeneralLinearCuspidalData K m`:

- `D.space` is `fullAEL2CuspidalSubmodule` for these arguments, the cuspidal spectrum
  `L²_cusp(GL_m(K) A^+ \ GL_m(𝔸_K))`;
- `D.action` is `fullAEL2CuspidalBoundedRightAction`, the right action of `GL_m(𝔸_K)` by
  bounded operators;
- `D.IsIrreducibleSummand Q₀` says that `Q₀` is closed, nonzero and `D.action`-invariant, and
  every closed invariant `Q ≤ Q₀` is `⊥` or `Q₀`.

`GeneralLinearCuspidalData.placeInclusion K m v : GL_m(K_v) →* GL_m(𝔸_K)` is the inclusion at
`v`. It is `ofPlace` composed with the identification `affinePointsHomeomorph` of the
`K_v`-points of the group scheme with invertible matrices.

## Satake characters

- `generalLinearSatakeCharacter v s`, for `s : Fin m → ℂˣ`, is the function on `GL_m(K_v)`
  `g ↦ ∏_k (s_k · q_v^{-(m - 1 - 2k)/2})^{ord_v g_{kk}}` (`k = 0, …, m - 1`). On the upper
  triangular Borel subgroup it is `χ_s δ_B^{1/2}`, where
  `χ_s(b) = ∏_k s_k^{ord_v b_{kk}}`, `δ_B` is the modulus character, and the exponent of
  `|b_{kk}|` in `δ_B^{1/2}` is `(m - 1 - 2k)/2`. A spherical representation whose Hecke algebra
  acts through this character (in the sense of `HasSphericalEigencharacter`) has Satake
  parameter `diag(s_0, …, s_{m-1})`, and local `L`-factor `∏_k (1 - s_k q_v^{-z})^{-1}`.

In the namespace `Langlands.Global.ClassicalMatrixModel`, with `b : SplitBC.Family` and `n : ℕ`:

- `standardDegree b n` is `2n + 1` for `b = .sp` and `2n` for `b = .oddSO`. This is the
  dimension of the standard representation of the dual group `SO_{2n+1}(ℂ)` of `Sp_{2n}`, resp.
  `Sp_{2n}(ℂ)` of `SO_{2n+1}`.
- `standardMultiset b n t` for `t : Fin n → ℂˣ` is the multiset
  `{t_0, …, t_{n-1}, t_0⁻¹, …, t_{n-1}⁻¹}`, with `1` added for `b = .sp`. These are the
  eigenvalues of the standard representation of the dual group at the element of the dual torus
  given by `t`.
- `rhoCoeff b n i` is `n - i` for `b = .sp` and `n - i - 1/2` for `b = .oddSO`
  (`i = 0, …, n - 1`). These are the coordinates of the half-sum of the positive roots for the
  upper triangular Borel subgroup. In the matrix model of `SplitBC` the Gram matrix is
  antidiagonal, and the diagonal torus is `diag(a_0, …, a_{n-1}, (1), a_{n-1}⁻¹, …, a_0⁻¹)`.
- `torusIndex b n i` is the coordinate `i < n` as an element of `SplitBC.Index b n`.
- `placeBorel K b n v` is the subgroup of `Ġ(K_v)` (`Ġ = splitBC K b n`) of elements whose
  scaled matrix (`scaledMatrixHom`, module `Langlands.Global.ClassicalIntegralSubgroup`) is upper
  triangular. Conjugation by the diagonal scaling matrix preserves upper triangularity and
  diagonal entries, so this is the upper triangular Borel subgroup of the matrix model.
- `satakeCharacter K b n v t` is the function on `Ġ(K_v)`
  `g ↦ ∏_{i<n} (t_i · q_v^{-ρ_i})^{ord_v g_{ii}}`, with `ρ_i = rhoCoeff b n i` and `g_{ii}` the
  diagonal entries of the scaled matrix. On `placeBorel` it is `χ_t δ_B^{1/2}`, with
  `χ_t(b) = ∏ t_i^{ord_v b_{ii}}`. It is trivial on the elements of `placeBorel` lying in
  `integralSubgroup K b n v`, whose diagonal entries are units.

The coordinates `t` are the coordinates of the dual torus. Under the identification of
unramified characters of the diagonal torus with the dual torus, `χ_t(λ(ϖ)) = λ(t)` for every
cocharacter `λ`. The cocharacter `e_i^∨` gives `t_i`.

## The predicate `IsGenericGlobalParameter`

`IsGenericGlobalParameter K b n T i hi I e hc u P D r N Pc` takes:

- central split torus data `(T, i, hi, I, e, hc)` of `Ġ = splitBC K b n` with the instances of
  the Library's quotient `L²` spaces, and the right action `R` (`quotientL2RightAction`) of
  `Ġ(𝔸_K)` on `L²(Ġ(K) A_Ġ^+ \ Ġ(𝔸_K))` for the canonical quotient measure;
- a finite place `u` and a submodule `P` of that `L²` space;
- `D : ∀ m, GeneralLinearCuspidalData K m`, `r : ℕ`, degrees `N : Fin r → ℕ`, and submodules
  `Pc j` of `(D (N j)).space`.

It is the conjunction of:

1. every `N j` is positive and `Pc j` is an irreducible summand of the cuspidal spectrum of `GL_{N j}`;
2. `j ↦ ⟨N j, Pc j⟩` (in the sigma type `Σ m, Submodule ℂ (D m).space`) is injective, so the
   `Pc j` are pairwise distinct. By multiplicity one for the cuspidal spectrum of `GL_m`
   (Shalika; Piatetski-Shapiro), distinct irreducible summands are non-isomorphic;
3. `∑_j N j = standardDegree b n`;
4. for every finite place `v ≠ u` there are `t : Fin n → ℂˣ` and `s j : Fin (N j) → ℂˣ` such
   that
   - `P` has spherical Hecke eigencharacter `satakeCharacter K b n v t` for the action
     `g ↦ R (ofPlace K Ġ (.inr v) g)`, the subgroup `integralSubgroup K b n v` and
     `placeBorel K b n v`;
   - each `Pc j` has spherical Hecke eigencharacter `generalLinearSatakeCharacter v (s j)` for
     the action `g ↦ (D (N j)).action (placeInclusion K (N j) v g)`, the subgroup
     `GL_{N j}(𝒪_v)` (`FiniteAdelicGL.localIntegral`) and the upper triangular Borel subgroup;
   - `standardMultiset b n t = ∑_j {s j 0, …, s j (N j - 1)}` as multisets of complex numbers.

The first clause of `HasSphericalEigencharacter` includes that `P` and every `Pc j` have
nonzero vectors fixed at `v`.

## Relation to Arthur's generic parameters

In Arthur's discrete generic case (§1.4, pp. 33–35), the parameters for `Ġ` are formal sums
`φ̇ = φ_1 ⊞ ⋯ ⊞ φ_r`. Every `N_j` is positive by (1.4.1), p. 27.
The `φ_j` are distinct self-dual unitary cuspidal automorphic representations
`Π̇_j` of `GL_{N_j}(𝔸_K)`, with `∑ N_j = N` the degree of the standard representation of the
dual group. At a place `v` where everything is unramified, the Satake parameter of `φ̇_v` is the
direct sum of those of the `Π̇_{j,v}`. The parameter `φ̇` is attached to an automorphic
representation `π̇` of `Ġ` when the image of the Satake parameter `c_v(π̇_v)` under the standard
representation equals it. The predicate states this matching at every finite `v ≠ u`, in terms
of Hecke eigenvalues. The equality of multisets is the equality of the semisimple conjugacy
classes in `GL_N(ℂ)`.

Genericity makes the extra Arthur `SU(2)` factor trivial. Distinctness and individual
self-duality here use ellipticity. In the globalization, the standard image at `u`
is multiplicity-free with self-dual irreducible constituents (p. 315). A repeated
global block would repeat its local constituents. A pair of distinct mutually dual
global blocks would contribute the same local constituents as well, since each
constituent at `u` is self-dual. Both possibilities are excluded.

For the trivial residual groups the same formulas have an elementary convention.
For `SO₁` the standard degree is zero and positivity forces the empty family.
For `Sp₀` the standard degree is one and the trivial `GL₁` character supplies
the single eigenvalue `1`.

The predicate omits two conditions of the discrete generic case.

- each `φ_j` is self-dual of the type of `Ġ` (orthogonal for `Sp_{2n}`, symplectic for
  `SO_{2n+1}`);
- conditions at the archimedean places.

The cuspidal spectra are taken modulo `A^+`, so the `Π̇_j` have central characters trivial on
`A^+`. This holds for self-dual cuspidal representations, whose central characters are
quadratic.
