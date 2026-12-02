# Smooth functions on `GG(ℝ) × GG(𝔸_f)` and the actions of `𝔤_ℂ`, `U(𝔤_ℂ)` and right translation

The module `Langlands.Shimura.Unitary.SimilitudeAdelicSmoothFunctions` defines, for the Harris
similitude group `GG` of `D : CentralSimpleUnitaryData E K A n` with charts `C`, the space `𝒮` of
complex functions on `GG(ℝ) × GG(𝔸_f)` that are smooth in the archimedean variable, and on it

- the action of `𝔤_ℂ = ℂ ⊗_ℝ 𝔤` by right derivatives, a Lie algebra homomorphism
  `𝔤_ℂ → End(𝒮)`;
- the induced action of the universal enveloping algebra `U(𝔤_ℂ)` and of its centre `Z(𝔤_ℂ)`,
  with `Z(𝔤_ℂ)`-finiteness;
- right translation by `GG(ℝ) × GG(𝔸_f)` and its restrictions to `GG(ℝ)` and `GG(𝔸_f)`;
- the compatibilities: right translation by `k ∈ GG(ℝ)` conjugates the action of `U(𝔤_ℂ)`
  through the automorphism induced by `Ad(k)`, which preserves `Z(𝔤_ℂ)`, and right translation by
  `GG(𝔸_f)` commutes with `U(𝔤_ℂ)`.

The module `SimilitudeAutomorphicForms` cuts out the automorphic forms inside `𝒮`.

## The group and the smooth functions

- `D.AdelicPoints` is `GG(ℝ) × GG(𝔸_f) = σ.Points ℝ × σ.FiniteAdelicPoints` with
  `σ = D.rationalInvolution`; this is `GG(𝔸) = G_∞ × G(𝔸_f)` (Borel–Jacquet 1979, §4.1, printed
  p. 194: `G(𝔸)` is the direct product of `G_∞` and `G(𝔸_f)`). For `GG`, defined over `ℚ`, the
  archimedean factor is `GG(ℝ)`.
- `D.rationalDiagonal : σ.similitudes →* D.AdelicPoints` is the diagonal embedding of `GG(ℚ)`,
  built from the Library's `σ.diagonalPoints ℝ` and `σ.finiteAdelicDiagonal`.
- `D.realCoordinates` is a system of real linear coordinates of `ℝ ⊗_ℚ A`
  (`realLinearCoordinates A`, using that `A` is finite over `ℚ`, `D.finite_rat`).
- `D.smoothFunctions : Submodule ℂ (D.AdelicPoints → ℂ)` consists of the functions `φ` such
  that `x ↦ φ(x, y)` is smooth on `GG(ℝ)` (`AlgebraInvolution.IsSmoothReal`, module
  `SimilitudeSmoothFunctions`) for every `y ∈ GG(𝔸_f)` (`mem_smoothFunctions_iff`).

Borel–Jacquet (§4.1, printed p. 194) call a function on `G(𝔸)` smooth when it is continuous,
`C^∞` in `x ∈ G_∞` and locally constant in `y ∈ G(𝔸_f)`. `𝒮` imposes only the condition in
`x`; the automorphic forms of `SimilitudeAutomorphicForms` are moreover right invariant under a
compact open subgroup of `GG(𝔸_f)`, which gives the local constancy in `y` (see that module's
Markdown).

## The action of `𝔤_ℂ`

- `D.smoothDerivative C X : Module.End ℂ 𝒮` is `(R_X φ)(x, y) = d/dt φ(x exp(tX), y)|_{t = 0}`,
  the right derivative of `SimilitudeSmoothFunctions` in the archimedean variable
  (`smoothDerivative_apply_coe`); `D.smoothRealDerivative C` is `X ↦ R_X`, real linear.
- `smoothDerivative_commutator`: `R_X R_Y − R_Y R_X = R_{[X, Y]}`.
- `D.smoothLinear C` is the complex-linear extension `z ⊗ X ↦ z R_X` to `𝔤_ℂ`, and
  `D.smoothLie C : 𝔤_ℂ →ₗ⁅ℂ⁆ Module.End ℂ 𝒮` is the same map as a Lie algebra homomorphism, the
  bracket of `End(𝒮)` being the commutator (`smoothLie_tmul`:
  `smoothLie (z ⊗ X) = z R_X`).

## The enveloping algebra and its centre

- `D.EnvelopingAlgebra` is Mathlib's universal enveloping algebra `U(𝔤_ℂ)` and
  `D.EnvelopingCenter` its centre `Z(𝔤_ℂ)`.
- `D.envelopingAction C : U(𝔤_ℂ) →ₐ[ℂ] End(𝒮)` is the algebra homomorphism extending
  `smoothLie` (`envelopingAction_ι`), and `D.centerAction C` its restriction to `Z(𝔤_ℂ)`.
- `D.IsCenterFinite C φ`: the `Z(𝔤_ℂ)`-orbit of `φ` spans a finite-dimensional space (the
  Library's `Langlands.FiniteVectors.IsFiniteVector` for the multiplicative monoid of `Z(𝔤_ℂ)`).
  `isCenterFinite_iff_exists_ideal` proves that this holds exactly when an ideal of finite
  codimension of `Z(𝔤_ℂ)` annihilates `φ`, which is condition (c) of Borel–Jacquet's definition
  (§1.3(c), printed p. 190, and §4.2(c), printed p. 195). `D.centerAnnihilator C φ` is the
  annihilating ideal; `centerOrbitSpan_eq_range` identifies the orbit span with the image of
  `z ↦ z φ`.
- `centerAction_mul_comm`: central elements act commuting with all of `U(𝔤_ℂ)`;
  `smoothLie_centerAction`: in particular with each `R(x)`, `x ∈ 𝔤_ℂ`.

## Right translation

- `D.smoothTranslation : Representation ℂ D.AdelicPoints 𝒮` is right translation
  `(ρ(p) φ)(q) = φ(q p)`; a right translate of a smooth function is smooth
  (`IsSmoothReal.comp_mul_right`). `D.realTranslation` (`φ ↦ φ(· k, ·)`, `k ∈ GG(ℝ)`) and
  `D.finiteTranslation` (`φ ↦ φ(·, · h)`, `h ∈ GG(𝔸_f)`) are its restrictions to the two
  factors, with the evaluation lemmas `realTranslation_apply_coe` and
  `finiteTranslation_apply_coe`.
- `realTranslation_smoothDerivative`: `ρ(k) R_X = R_{Ad(k) X} ρ(k)` for `k ∈ GG(ℝ)` (from
  `rightDerivative_comp_mul_right`); `finiteTranslation_smoothDerivative`: `ρ(h) R_X = R_X ρ(h)`
  for `h ∈ GG(𝔸_f)`.
- `D.complexAdjoint k : 𝔤_ℂ →ₗ⁅ℂ⁆ 𝔤_ℂ` is `Ad(k) ⊗ 1`, a Lie algebra endomorphism with inverse
  `D.complexAdjoint k⁻¹` (`complexAdjoint_complexAdjoint_inv`), and `D.envelopingAdjoint k` the
  induced algebra endomorphism of `U(𝔤_ℂ)` (`envelopingAdjoint_ι`), again with inverse
  `D.envelopingAdjoint k⁻¹` (`envelopingAdjoint_envelopingAdjoint_inv`). Being an automorphism,
  it preserves the centre (`envelopingAdjoint_mem_center`).
- `realTranslation_smoothLie`: `ρ(k) R(x) = R(Ad(k) x) ρ(k)` for `x ∈ 𝔤_ℂ`, and
  `realTranslation_envelopingAction`: `ρ(k) R(u) = R(Ad(k) u) ρ(k)` for `u ∈ U(𝔤_ℂ)`.
  `envelopingAction_conj` is the general step: an invertible operator `T` with
  `T R(x) = R(Θ(x)) T` on generators, for an algebra endomorphism `Θ` of `U(𝔤_ℂ)`, satisfies it
  on all of `U(𝔤_ℂ)`, by the universal property of `U(𝔤_ℂ)` applied to `u ↦ T R(u) T⁻¹`.
  `Representation.toLinearEquiv` packages `ρ(g)` with inverse `ρ(g⁻¹)`.
- `finiteTranslation_smoothLie` and `finiteTranslation_envelopingAction`: right translation by
  `GG(𝔸_f)` commutes with `R(x)` and with `R(u)`.

## Provenance

The space of functions, the action of `Z(𝔤)` and the finiteness condition are those of
Borel–Jacquet's definition of automorphic forms (Borel–Jacquet 1979, §1.3, printed p. 190, and
§§4.1–4.2, printed pp. 194–195). The Lie algebra `𝔤` and the adjoint action are those of the
module `SimilitudeArchimedean`. The enveloping algebra, its centre and the actions are the
standard constructions; every property stated here is proved in the module.
