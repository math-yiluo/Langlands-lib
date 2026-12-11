import Langlands.Covering.KazhdanPatterson.MetaplecticStarMap
import Langlands.Covering.KazhdanPatterson.GenuineSmooth
import Langlands.Covering.KazhdanPatterson.LocalSplitTopology
import Langlands.Covering.KazhdanPatterson.Pullback
import Langlands.JacquetLanglands.LocalCharacter
import Langlands.JacquetLanglands.RegularElliptic
import Langlands.BaseChange.WeylIntegrationData
import Langlands.Group.GL.LocalFieldTopology

/-!
# The character relation of the metaplectic correspondence

Flicker and Kazhdan, *Metaplectic correspondence* (1986), §26, and Zou, *Local metaplectic
correspondence and applications* (2023), §3.1, relate genuine irreducible representations `π̃`
of an `n`-fold Kazhdan–Patterson cover of `GL_r(F)` and irreducible representations `π` of
`GL_r(F)` by an identity between Harish-Chandra characters (Zou, (3.2)):
`Δ(xⁿ) θ_π̃(x*) = (d_F(d_r) |n|_F^{r/2})⁻¹ ∑_{tⁿ = xⁿ} Δ(t) θ_π(t) ε(x*/t*)` for every `x` with
`xⁿ` regular semisimple.

This module defines

* `projection_kpStarMap`, `kpStarLiftRatio` and `inl_kpStarQuotient`: `x*` lies over `xⁿ`, so for
  `tⁿ = xⁿ` the quotient `x*/t*` is a root of unity;
* `kpDeterminantStarCorrection`, `kpTwistedStarMap`, `projection_kpTwistedStarMap` and
  `kpTwistedStarLiftRatio`: the star map of the cover `K · (det, det)^c`, corrected by the
  determinant factor `H(det x, det x)^{-c n(n-1)/2}` so that `x* = s(xⁿ)` for diagonal `x`, as
  Flicker–Kazhdan (1986), §4, require;
* `kpWeylDiscriminantFactor`: `Δ(g) = |D(g)|_F^{1/2}` with the adjoint Weyl discriminant `D(g)`;
* `kpLocalDegreeFactor`, `kpCenterDegree` and `kpCharacterLiftConstant`: `d_F(m) = m |m|_F^{-1/2}`,
  `d_r = gcd(n, r - 1 + 2rc)` and `d_F(d_r) |n|_F^{r/2}`;
* `IsKPCharacterLift`: the relation "`π̃` lifts to `π`" for the full group `GL_r(F)`.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open Langlands.JacquetLanglands (IsRegularSemisimple HasCharacterValue)

attribute [local instance] Langlands.trivialCoefficientAction

section StarQuotient

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ}

/-- The star map lies over the `n`-th power map: `x*` is a lift of `xⁿ`. -/
theorem projection_kpStarMap (hn : (n : F) ≠ 0)
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) (g : GeneralLinear r F) :
    projection σ (kpStarMap hn σ g) = g ^ n := by
  unfold kpStarMap kpNthPowerLift
  split_ifs <;>
    simp only [map_mul, map_pow, NormalizedTwoCocycle.Extension.projection_inl,
      NormalizedTwoCocycle.Extension.projection_sectionMap, one_mul]

/-- The coefficient `x*/t*` of the cover: the first coordinate of `x* (t*)⁻¹`. When `tⁿ = xⁿ`
this element lies in the image of the coefficients (`inl_kpStarQuotient`). -/
def kpStarLiftRatio (hn : (n : F) ≠ 0)
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) (x t : GeneralLinear r F) :
    rootsOfUnity n F :=
  (kpStarMap hn σ x * (kpStarMap hn σ t)⁻¹).left

/-- For `tⁿ = xⁿ`, `x* = ζ t*` with `ζ = kpStarLiftRatio hn σ x t`. -/
theorem inl_kpStarQuotient (hn : (n : F) ≠ 0)
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) {x t : GeneralLinear r F}
    (h : t ^ n = x ^ n) :
    inl σ (kpStarLiftRatio hn σ x t) = kpStarMap hn σ x * (kpStarMap hn σ t)⁻¹ := by
  set y := kpStarMap hn σ x * (kpStarMap hn σ t)⁻¹ with hy
  have hr : y.right = 1 := by
    change projection σ y = 1
    rw [hy, map_mul, map_inv, projection_kpStarMap, projection_kpStarMap, h, mul_inv_cancel]
  conv_rhs => rw [← NormalizedTwoCocycle.Extension.inl_mul_sectionMap σ y, hr]
  exact (mul_one _).symm

end StarQuotient

section TwistedStar

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ}

/-- The correction `H(det x, det x)^{-c n(n-1)/2}` of the star map on the cover
`K · (det, det)^c`. On that cover `s(x)ⁿ = s(xⁿ) ∏_{0<k<n} σ(xᵏ, x)`, and the determinant factor
of the cocycle contributes `∏_{0<k<n} H(det xᵏ, det x)^c = H(det x, det x)^{c n(n-1)/2}` to this
product; this element removes it. It is `1` for odd `n`, and the quadratic symbol
`(det x, -1)₂^c` for even `n` when `H` is the Hilbert symbol or its inverse. -/
def kpDeterminantStarCorrection (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (x : GeneralLinear r F) : rootsOfUnity n F :=
  H (GeneralLinear.determinant x) (GeneralLinear.determinant x) ^
    (-(c * ((n * (n - 1) / 2 : ℕ) : ℤ)))

/-- The star map `x ↦ x*` of Flicker–Kazhdan (1986), §4, and Zou (2023), §3.1, on the cover
`K · (det, det)^c` of `GL_r(F)`: `x* = H(det x, det x)^{-c n(n-1)/2} u(x) s(x)ⁿ`, with
`u(x) s(x)ⁿ` the map `kpStarMap` of Kazhdan–Patterson (1986), §4 (`u = 1` for odd `n`).
Flicker and Kazhdan define `u` as the class function with `x* = s(xⁿ)` for diagonal `x`, and
display the formula of Kazhdan–Patterson (1986), Theorem 2.1, which does not involve `c`. When
`K` is the Kazhdan–Patterson cocycle, that formula gives `u(x) s₀(x)ⁿ = s₀(xⁿ)` for diagonal `x`
on the untwisted cover; on the twisted cover the determinant factor `kpDeterminantStarCorrection`
restores this normalization. For `c` even or `n` odd the correction is trivial. -/
def kpTwistedStarMap (hn : (n : F) ≠ 0)
    (K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (x : GeneralLinear r F) :
    (K.pointwiseMul (determinantTwist H c)).Extension :=
  inl (K.pointwiseMul (determinantTwist H c)) (kpDeterminantStarCorrection H c x) *
    kpStarMap hn (K.pointwiseMul (determinantTwist H c)) x

/-- The corrected star map also lies over the `n`-th power map. -/
theorem projection_kpTwistedStarMap (hn : (n : F) ≠ 0)
    (K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (x : GeneralLinear r F) :
    projection (K.pointwiseMul (determinantTwist H c)) (kpTwistedStarMap hn K H c x) = x ^ n := by
  rw [kpTwistedStarMap, map_mul, NormalizedTwoCocycle.Extension.projection_inl, one_mul,
    projection_kpStarMap]

/-- The coefficient `x*/t*` for the corrected star map: the first coordinate of `x* (t*)⁻¹`. -/
def kpTwistedStarLiftRatio (hn : (n : F) ≠ 0)
    (K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (x t : GeneralLinear r F) : rootsOfUnity n F :=
  (kpTwistedStarMap hn K H c x * (kpTwistedStarMap hn K H c t)⁻¹).left

end TwistedStar

section Normalizations

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r : ℕ}

variable {F} in
/-- The factor `Δ(g) = |D(g)|_F^{1/2}` of Zou (2023), §3.1, for the full group `GL_r(F)`, where
`D(g)` is the adjoint Weyl discriminant `Langlands.BaseChange.weylDiscriminant` and `|·|_F` is
the normalized absolute value. -/
def kpWeylDiscriminantFactor (g : GeneralLinear r F) : ℝ :=
  Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (BaseChange.weylDiscriminant g))

/-- The constant `d_F(m) = m |m|_F^{-1/2}` of Zou (2023), §2.2, for a natural number `m`. -/
def kpLocalDegreeFactor (m : ℕ) : ℝ :=
  (m : ℝ) * LocalField.residueNormalizedAbsoluteValue F (m : F) ^ (-(1 / 2 : ℝ))

/-- The integer `d_r = gcd(n, r - 1 + 2rc)` attached to the cover with twisting parameter `c`. -/
def kpCenterDegree (r n : ℕ) (c : ℤ) : ℕ :=
  Int.gcd (n : ℤ) ((r : ℤ) - 1 + 2 * r * c)

/-- The normalizing constant `d_F(d_r) |n|_F^{r/2}` of the character relation (Zou (2023),
(3.2)). -/
def kpCharacterLiftConstant (r n : ℕ) (c : ℤ) : ℝ :=
  kpLocalDegreeFactor F (kpCenterDegree r n c) *
    LocalField.residueNormalizedAbsoluteValue F (n : F) ^ ((r : ℝ) / 2)

end Normalizations

section Relation

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ}

/-- The relation "`π̃` lifts to `π`" of Zou (2023), §3.1, (3.2), for the full group `GL_r(F)`
and the cover `K · (det, det)^c` of `GL_r(F)` with the topology of `D`: `π̃` is irreducible and
genuine (the coefficients act through the faithful character `ε`), `π` is irreducible, both are
admissible, and for every `x` with `xⁿ` regular semisimple the characters have values `θ_π̃(x*)`,
with `x*` the corrected star map `kpTwistedStarMap`,
and `θ_π(t)` at `x*` and at the `t` with `tⁿ = xⁿ` satisfying
`Δ(xⁿ) θ_π̃(x*) = (d_F(d_r) |n|_F^{r/2})⁻¹ ∑_{tⁿ = xⁿ} Δ(t) θ_π(t) ε(x*/t*)`. -/
def IsKPCharacterLift (hn : (n : F) ≠ 0)
    (K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (D : LocalSplitData (projection (K.pointwiseMul (determinantTwist H c))))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (πt : Representation ℂ (K.pointwiseMul (determinantTwist H c)).Extension V)
    (π : Representation ℂ (GeneralLinear r F) W) : Prop :=
  letI := D.topology
  haveI := D.isTopologicalGroup
  haveI := LocalFieldTopology.t2Space F
  haveI := LocalFieldTopology.generalLinear_t2Space F r
  haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  haveI := D.t2Space
  haveI := D.locallyCompactSpace
  haveI := D.totallyDisconnectedSpace
  πt.IsIrreducible ∧
    (∀ (a : rootsOfUnity n F) (v : V),
      πt (inl (K.pointwiseMul (determinantTwist H c)) a) v = (ε.val a : ℂ) • v) ∧
    π.IsIrreducible ∧
    ∃ (hπt : IsAdmissible πt) (hπ : IsAdmissible π),
      ∀ x : GeneralLinear r F, IsRegularSemisimple (x ^ n) →
        ∃ (a : ℂ) (b : GeneralLinear r F → ℂ),
          HasCharacterValue πt hπt (kpTwistedStarMap hn K H c x) a ∧
          (∀ t : GeneralLinear r F, t ^ n = x ^ n → HasCharacterValue π hπ t (b t)) ∧
          (kpWeylDiscriminantFactor (x ^ n) : ℂ) * a =
            ((kpCharacterLiftConstant F r n c)⁻¹ : ℂ) *
              ∑ᶠ (t : GeneralLinear r F) (_ : t ^ n = x ^ n),
                (kpWeylDiscriminantFactor t : ℂ) * b t *
                  (ε.val (kpTwistedStarLiftRatio hn K H c x t) : ℂ)

end Relation

end Langlands.KazhdanPatterson
