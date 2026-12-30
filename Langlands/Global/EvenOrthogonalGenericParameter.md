# Generic global parameters for quasi-split `SO_{2m+2}`

This module defines the Satake characters of the quasi-split even special orthogonal group
`Ġ = evenSO K m d` (`SO_{2m+2}` of discriminant `d ∈ Kˣ`) at the finite places of a number field
`K`, the eigenvalue multisets of the standard representation of the dual group `SO_{2m+2}(ℂ)`, and
the predicate `IsGenericGlobalParameter`. That predicate says that a family of cuspidal
automorphic representations of general linear groups is a generic global parameter of an
irreducible summand of the discrete spectrum of `Ġ`, away from one finite place `u`. The matching
uses Satake parameters where the discriminant character is unramified, and the local Langlands
correspondence for general linear groups where it is ramified. The module contains definitions
only. All declarations are in the namespace `Langlands.Global.EvenOrthogonalGroupScheme`.

Source: J. Arthur, *The endoscopic classification of representations: orthogonal and
symplectic groups*, AMS Colloquium Publications 61 (2013): §1.3–1.4 for global parameters and
their localizations, §3.4 and Lemma 6.2.2 with Corollary 6.2.3 for the generic parameter of a
globalization.

## The matrix model and the standard minimal parabolic

The coordinates of the matrix model (`EvenOrthogonal.MatrixModel.Coord m`, `2m + 2` of them) are
the outer coordinates `0, …, m - 1`, the binary plane `mid m = m`, `mid' m = m + 1`, and the outer
coordinates `m + 2, …, 2m + 1` paired with the first ones. The Gram matrix (`gramUnit`, module
`Langlands.Endoscopy.Classical.EvenOrthogonalMatrixModel`) has coefficients `2` at `mid`, `-2d`
at `mid'` and `1` on the outer pairs, so on the binary plane the quadratic form is `x² - d y²`.

- `minimalCuts m` is the flag of cuts `{1, …, m}` (`EvenOrthogonal.Cuts m`): one block for each
  outer coordinate and one block for the binary plane. Its Levi subgroup is `GL_1^m × SO_2`,
  where `SO_2` is the special orthogonal group of `x² - d y²`.
- `outerCoord m i` is the coordinate `i < m`.
- `placeMinimalParabolic K m d v` is the subgroup of `Ġ(K_v)` (`PlaceGroupPoints K Ġ (.inr v)`)
  of elements whose matrix (`matrixHom K m d v`, module
  `Langlands.Global.EvenOrthogonalSpecialCompact`) is block upper triangular for the shape of
  `minimalCuts m`. This is the standard minimal parabolic subgroup of `Ġ(K_v)`. The diagonal
  blocks of one of its elements are those of its Levi component.

## Satake characters

Write `q_v` for `placeResidueCard v` and `ord_v` for `placeOrd v` (module
`Langlands.Global.SplitBCGenericParameter`).

- `outerSatakeCharacter K m d v t`, for `t : Fin m → ℂˣ`, is the function on `Ġ(K_v)`
  `g ↦ ∏_{i<m} (t_i · q_v^{-(m - i)})^{ord_v g_{ii}}`. The numbers `m - i` (`i = 0, …, m - 1`)
  are the coordinates of the half-sum of the positive roots on the outer coordinates of the
  diagonal torus. On the standard minimal parabolic, `g_{ii}` is the `i`-th coordinate of the
  `GL_1^m` part of the Levi component. So the function is `χ_t δ^{1/2}`, where `δ` is the modulus
  character and `χ_t(p) = ∏ t_i^{ord_v p_{ii}}`, with trivial character on the `SO_2` factor.
- `wingEigenvalue K m d v z g = g_{mid,mid} + z · g_{mid',mid}`, for `z ∈ K_v`. When `z² = d`,
  the vector `z e_mid + e_mid'` is isotropic, and the elements of `SO_2` are the matrices
  `[[a, d c], [c, a]]` with `a² - d c² = 1`. Such a matrix maps `z e_mid + e_mid'` to
  `(a + c z)(z e_mid + e_mid')`, so the wing eigenvalue of an element of the minimal parabolic is
  the eigenvalue of its `SO_2` block on this line.
- `splitSatakeCharacter K m d v z t`, for `t : Fin (m + 1) → ℂˣ`, is
  `outerSatakeCharacter K m d v (t_0, …, t_{m-1}) · t_m^{ord_v (wingEigenvalue K m d v z g)}`.
  When `d = z²` in `K_v`, `SO_2` is the split torus `GL_1` through the wing eigenvalue, the
  minimal parabolic is a Borel subgroup, and the half-sum of the positive roots has coordinate
  `0` on the wing. So this function is `χ_t δ^{1/2}` on that Borel subgroup.

A spherical representation whose Hecke algebra acts through `χ_t δ^{1/2}` (in the sense of
`HasSphericalEigencharacter`, module `Langlands.Global.SphericalHeckeEigencharacter`) is the
spherical constituent of the representation induced from the unramified character `χ_t`. Its
Satake parameter is the element of the dual torus with coordinates `t`.

## Eigenvalues of the standard representation of the dual group

- `splitStandardMultiset t`, for `t : Fin (m + 1) → ℂˣ`, is `{t_0^{±1}, …, t_m^{±1}}`, the
  eigenvalues of the standard representation of `SO_{2m+2}(ℂ)` at the dual torus element `t` of
  the split group.
- `nonsplitStandardMultiset t`, for `t : Fin m → ℂˣ`, is `{1, -1, t_0^{±1}, …, t_{m-1}^{±1}}`.
  When `Ġ_v` is quasi-split, nonsplit and unramified, the Frobenius element of `^L Ġ_v` acts on
  the dual group by the outer automorphism, and the image of `t × Frob` in `O_{2m+2}(ℂ)` has these
  eigenvalues.

## The discriminant character at a place

For a `p`-adic field `F` (`PadicField p`) and a unit `d_v` of `F`, the Library's
`EvenOrthogonal.MatrixModel.IsDiscriminantCharacter F d_v eta` (module
`Langlands.Endoscopy.GenericIntertwining.EvenOrthogonalLeviParameter`) says that the quadratic
character `eta` of `W_F`, or its absence, is the character of `F(√d_v)/F`.

- `IsUnramifiedQuadratic F eta`: `eta` (read as `1` when absent) is trivial on the inertia
  subgroup `localInertia F` (module `Langlands.Weil.Local.Assembly`).
- `ramifiedEigenvalues F t eta w`, for `t : Fin m → ℂˣ` and `w ∈ W_F`, is the function on
  `(Fin m ⊕ Fin m) ⊕ Fin 2` with values `unr(t_i)(w)`, then `unr(t_i⁻¹)(w)`, then `1` and
  `eta(w)`. Here `unr(z)` uses `Weil.Local.unramifiedCharacter` from
  `Langlands.Weil.Local.DegreeCharacters` with `CommonClosureSpectral.baseDegree` on
  `DeligneHenniart.baseExtension F`. It takes the value `z` on elements of degree `1`.
  The character is applied through `baseWeilEquiv F`. The diagonal matrix with these
  entries is the value at `w` of the parameter
  `X(t) ⊕ X(t)^∨ ⊕ 1 ⊕ eta` of `W_F`, with `X(t) = unr(t_0) ⊕ ⋯ ⊕ unr(t_{m-1})`.

## The predicate `IsGenericGlobalParameter`

`IsGenericGlobalParameter K m d T i hi I e hc u Kf P D r N Pc` takes:

- central split torus data `(T, i, hi, I, e, hc)` of `Ġ = evenSO K m d` with the instances of the
  Library's quotient `L²` spaces, and the right action `R` (`quotientL2RightAction`) of `Ġ(𝔸_K)`
  on `L²(Ġ(K) A_Ġ^+ \ Ġ(𝔸_K))` for the canonical quotient measure;
- a finite place `u`, subgroups `Kf v` of `Ġ(K_v)` at the finite places, and a submodule `P` of
  that `L²` space;
- `D : ∀ n, GeneralLinearCuspidalData K n` (module `Langlands.Global.SplitBCGenericParameter`),
  `r : ℕ`, degrees `N : Fin r → ℕ`, and submodules `Pc j` of `(D (N j)).space`.

The predicate imposes all of the following conditions.

1. every `N j` is positive and `Pc j` is an irreducible summand of the cuspidal spectrum of `GL_{N j}`;
2. `j ↦ ⟨N j, Pc j⟩` is injective, so the `Pc j` are pairwise distinct;
3. `∑_j N j = 2m + 2`;
4. for every finite place `v ≠ u` and every presentation of `K_v`: a prime `p`, a `p`-adic field
   `F`, a ring isomorphism `eF : F ≃+* K_v` that is a homeomorphism in both directions, the unit
   `d_v` of `F` with `eF d_v = d`, and `eta` with `IsDiscriminantCharacter F d_v eta`:
   - if `IsUnramifiedQuadratic F eta`, then
     - for every `z ∈ K_v` with `z² = d` there are `t : Fin (m + 1) → ℂˣ` and
       `s j : Fin (N j) → ℂˣ` such that `P` has spherical Hecke eigencharacter
       `splitSatakeCharacter K m d v z t` for the action `g ↦ R (ofPlace K Ġ (.inr v) g)`, the
       subgroup `Kf v` and `placeMinimalParabolic K m d v`; each `Pc j` has spherical Hecke
       eigencharacter `generalLinearSatakeCharacter v (s j)` for the action through
       `placeInclusion K (N j) v`, the subgroup `GL_{N j}(𝒪_v)` and the upper triangular Borel
       subgroup; and `splitStandardMultiset t = ∑_j {s j 0, …, s j (N j - 1)}`;
     - if `d` is not a square in `K_v`, the same holds with `t : Fin m → ℂˣ`,
       `outerSatakeCharacter K m d v t` and `nonsplitStandardMultiset t`;
   - if `eta` is ramified, there is `t : Fin m → ℂˣ` such that
     - `P` has spherical Hecke eigencharacter `outerSatakeCharacter K m d v t` for `Kf v` and the
       standard minimal parabolic;
     - every `Pc j` has a component at `v`: a space `W` (in the universe `w`), an irreducible
       admissible representation `σ` of `GL_{N j}(F)` on `W`, and a nonzero linear map
       `Tj : W → Pc j` with `Tj (σ g y) = (D (N j)).action (placeInclusion K (N j) v (eF g)) (Tj y)`;
     - for every full local Langlands correspondence `cGL` of `F` (`FullMap F` with
       `IsFullCorrespondence F cGL`, module `Langlands.Correspondence.FullSpecification`) and all
       such components `σ_j`, `Tj`, there are L-parameters `ρ j` of the Weil–Deligne group with
       `IsGLParameterOf F cGL (N j) (baseWeilEquiv F) (ρ j) (σ j)` (module
       `Langlands.Endoscopy.GenericIntertwining.ClassicalGLParameter`) for each `j` (using
       the positivity in clause 1), a
       bijection `eσ : (Σ j, Fin (N j)) ≃ (Fin m ⊕ Fin m) ⊕ Fin 2` and an invertible matrix `A`
       with `A · diag(ramifiedEigenvalues F t eta w) · A⁻¹ = reindex eσ (⊕_j ρ_j(w, x))` for all
       `w ∈ W_F` and `x ∈ SL₂`. So `⊕_j ρ_j ≅ X(t) ⊕ X(t)^∨ ⊕ 1 ⊕ eta`, trivial on `SL₂`.

The first clause of `HasSphericalEigencharacter` includes that `P` and every `Pc j` concerned
have nonzero vectors fixed at `v`.

## Relation to Arthur's generic parameters

In the discrete generic case (§1.4, pp. 33–34), Arthur uses formal sums `φ̇ = Π̇_1 ⊞ ⋯ ⊞ Π̇_r` of
distinct self-dual unitary cuspidal automorphic representations `Π̇_j` of `GL_{N_j}(𝔸_K)`.
Each `N_j` is positive by (1.4.1), p. 27, and `∑ N_j = 2m + 2`. The formulas also
make sense for split `SO₂`, outside the simple elliptic data of §1.2, p. 12.
The parameter `φ̇` is attached to an automorphic representation `π̇` of `Ġ`
when the localizations match: `φ̇_v = ⊕_j φ_{Π̇_{j,v}}` is the parameter of the packet containing
`π̇_v`.

- Where `Ġ_v` is unramified (`eta` unramified), `π̇_v` is spherical for the special maximal
  compact subgroup `Kf v`, `φ̇_v` is unramified, and the matching is the equality of the image of
  the Satake parameter of `π̇_v` under the standard representation with the union of the Satake
  parameters of the `Π̇_{j,v}`. Both sides are semisimple conjugacy classes in `GL_{2m+2}(ℂ)`,
  determined by their eigenvalue multisets. In the split case the wing eigenvalues for the two
  square roots `z, -z` of `d` are `a + c z` and `a - c z`, inverse to each other because
  `a² - d c² = 1`. So replacing `z` by `-z` replaces `t_m` by `t_m⁻¹`, which leaves
  `splitStandardMultiset t` unchanged.
- Where `eta` is ramified, `Ġ_v` is quasi-split and ramified, its minimal Levi subgroup is
  `GL_1^m × SO_2`, and `SO_2` is the compact norm-one group of `F(√d_v)`. A representation with a
  nonzero vector fixed by a special maximal compact subgroup is a constituent of the
  representation induced from `χ_t ⊗ 1`, and the packet containing it has the parameter
  `X(t) ⊕ X(t)^∨ ⊕ 1 ⊕ eta`, where `1 ⊕ eta` is the parameter of the trivial character of `SO_2`. The `Π̇_{j,v}` need not be
  spherical there, so their parameters enter through the local Langlands correspondence for
  `GL_{N_j}(F)`, for every full correspondence.

The predicate omits two conditions that are part of Arthur's notion:

- each `Π̇_j` is self-dual of orthogonal type;
- conditions at the archimedean places.

The cuspidal spectra are taken modulo `A^+`, so the `Π̇_j` have central characters trivial on
`A^+`. This holds for self-dual cuspidal representations, whose central characters are
quadratic.
