import Langlands.Representation.RealReductive.WeylIntegrationStatement

/-!
# The ρ-cover, the Weyl denominator and Harish-Chandra's invariant integral

For a linear real reductive group `R : RealReductiveGroup 𝔸 G` with Lie algebra
`𝔤 = R.lieAlgebra`, complexification `𝔤_ℂ = R.complexLieAlgebra` and a Lie subalgebra `𝔥` of
`𝔤` with Cartan subgroup `H = R.cartanSubgroup 𝔥`, this module defines (Knapp 1986, Chapter XI,
printed p. 402; Wallach 1988, 7.4.8, printed pp. 248–249):

* `R.cartanRootSpace 𝔥 α`, for an `ℝ`-linear `α : 𝔥 → ℂ`, the subspace
  `{X ∈ 𝔤_ℂ : [Y, X] = α(Y) X for all Y ∈ 𝔥}`; `R.IsCartanRoot 𝔥 α` (`α ≠ 0` with nonzero root
  space), the real roots `R.IsRealCartanRoot 𝔥 α` and the imaginary roots
  `R.IsImaginaryCartanRoot 𝔥 α`;
* `R.IsCartanPositiveSystem 𝔥 P` for a finite set `P` of such functionals: the roots are the
  disjoint union of `P` and `−P`, and `P` is closed under sums that are roots;
* `R.cartanRootCharacter 𝔥 α : H →* ℂˣ`, the scalar `ξ_α(h)` by which `Ad(h)` acts on the root
  space of `α`, as the determinant of `Ad(h)` restricted to that space;
* `R.rhoSquareCharacter 𝔥 P = ∏_{α ∈ P} ξ_α`, the character `ξ_{2ρ}`;
* `R.rhoCover 𝔥 P`, the subgroup `H̃ = {(h, z) ∈ H × ℂˣ : z² = ξ_{2ρ}(h)}` of `H × ℂˣ`, and
  `R.rhoCoverTransfer 𝔥 P P'`, the map `(h, z) ↦ (h, z ∏_{α ∈ P' \ P} ξ_α(h))` that identifies
  the covers of two positive systems;
* `R.weylDenominator 𝔥 P h̃ = ξ_ρ(h̃) ∏_{α ∈ P} (1 − ξ_α(h)⁻¹)` with `ξ_ρ(h, z) = z`, and
  `R.realRootSign 𝔥 P h`, the sign of `∏_{α ∈ P real} (1 − ξ_α(h)⁻¹)`;
* `R.invariantIntegral 𝔥 P ν f h̃ = ε_R(h) Δ(h̃) ∫_{⁰G/H} f(g h g⁻¹) dġ`, the orbital integral
  being `cartanOrbitalIntegral` for a measure `ν` on `H\⁰G`.

The module proves that `Ad(h)` preserves the root spaces for `h ∈ H`, that `rhoCover` is a
subgroup, and that the invariant integral changes sign under `(h, z) ↦ (h, −z)`. It proves no
analytic property of the invariant integral.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

open MeasureTheory Langlands.QuotientIntegration

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

namespace RealReductiveGroup

section Roots

variable (𝔥 : LieSubalgebra ℝ R.lieAlgebra)

/-- **The root space** of an `ℝ`-linear functional `α : 𝔥 → ℂ` in `𝔤_ℂ = ℂ ⊗_ℝ 𝔤`:
`{X ∈ 𝔤_ℂ : [1 ⊗ Y, X] = α(Y) X for all Y ∈ 𝔥}`. As `𝔥_ℂ` is spanned by the `1 ⊗ Y`, this is the
root space of the complex-linear extension of `α` to `𝔥_ℂ` (Wallach 1988, 0.2.1, printed
pp. 4–5). -/
def cartanRootSpace (α : 𝔥 →ₗ[ℝ] ℂ) : Submodule ℂ R.complexLieAlgebra :=
  ⨅ Y : 𝔥, LinearMap.ker (LieAlgebra.ad ℂ R.complexLieAlgebra ((1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra)) -
    α Y • LinearMap.id)

theorem mem_cartanRootSpace {α : 𝔥 →ₗ[ℝ] ℂ} {X : R.complexLieAlgebra} :
    X ∈ R.cartanRootSpace 𝔥 α ↔
      ∀ Y : 𝔥, ⁅(1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra), X⁆ = α Y • X := by
  simp [cartanRootSpace, Submodule.mem_iInf, sub_eq_zero]

/-- **Roots** of `(𝔤_ℂ, 𝔥_ℂ)`: nonzero `α` with nonzero root space. -/
def IsCartanRoot (α : 𝔥 →ₗ[ℝ] ℂ) : Prop :=
  α ≠ 0 ∧ R.cartanRootSpace 𝔥 α ≠ ⊥

/-- **Real roots**: roots taking real values on `𝔥`. -/
def IsRealCartanRoot (α : 𝔥 →ₗ[ℝ] ℂ) : Prop :=
  R.IsCartanRoot 𝔥 α ∧ ∀ Y : 𝔥, (α Y).im = 0

/-- **Imaginary roots**: roots taking purely imaginary values on `𝔥`. -/
def IsImaginaryCartanRoot (α : 𝔥 →ₗ[ℝ] ℂ) : Prop :=
  R.IsCartanRoot 𝔥 α ∧ ∀ Y : 𝔥, (α Y).re = 0

/-- **Systems of positive roots** (Wallach 1988, 0.2.4, printed p. 6): the roots are the
disjoint union of `P` and `−P = {−α : α ∈ P}`, and `α + β ∈ P` whenever `α, β ∈ P` and
`α + β` is a root. -/
def IsCartanPositiveSystem (P : Finset (𝔥 →ₗ[ℝ] ℂ)) : Prop :=
  (∀ α, R.IsCartanRoot 𝔥 α ↔ (α ∈ P ∨ -α ∈ P)) ∧ (∀ α ∈ P, -α ∉ P) ∧
    ∀ α ∈ P, ∀ β ∈ P, R.IsCartanRoot 𝔥 (α + β) → α + β ∈ P

end Roots

section Characters

variable {R} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

/-- For `h ∈ H`, the complexified `Ad(h)` fixes `1 ⊗ Y` for every `Y ∈ 𝔥`. -/
theorem complexAdjoint_tmul_of_mem_cartanSubgroup (h : R.cartanSubgroup 𝔥) (Y : 𝔥) :
    R.complexAdjoint ((h : R.zeroGroup) : G) ((1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra)) =
      (1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra) := by
  rw [complexAdjoint_tmul, R.mem_cartanSubgroup.mp h.2 Y Y.2]

/-- For `h ∈ H`, `Ad(h)` maps every root space into itself. -/
theorem complexAdjoint_mem_cartanRootSpace (h : R.cartanSubgroup 𝔥) {α : 𝔥 →ₗ[ℝ] ℂ}
    {X : R.complexLieAlgebra} (hX : X ∈ R.cartanRootSpace 𝔥 α) :
    R.complexAdjoint ((h : R.zeroGroup) : G) X ∈ R.cartanRootSpace 𝔥 α := by
  rw [mem_cartanRootSpace] at hX ⊢
  intro Y
  rw [← complexAdjoint_tmul_of_mem_cartanSubgroup h Y, ← LieEquiv.map_lie, hX Y, map_smul]

variable (R 𝔥)

/-- **The action of `H` on a root space**: `h ↦ Ad(h)` restricted to the root space of `α`. -/
def cartanRootAction (α : 𝔥 →ₗ[ℝ] ℂ) :
    R.cartanSubgroup 𝔥 →* Module.End ℂ (R.cartanRootSpace 𝔥 α) where
  toFun h := LinearMap.restrict (p := R.cartanRootSpace 𝔥 α) (q := R.cartanRootSpace 𝔥 α)
    (R.complexAdjoint ((h : R.zeroGroup) : G)).toLinearEquiv.toLinearMap
    (fun _ hX => complexAdjoint_mem_cartanRootSpace h hX)
  map_one' := by
    ext X
    simp
  map_mul' h h' := by
    ext X
    simp only [Subgroup.coe_mul, map_mul, Module.End.mul_apply, LinearMap.restrict_apply]
    rfl

/-- **The root character** `ξ_α : H → ℂˣ`, `ξ_α(h) = det(Ad(h)|_{𝔤_α})`, the scalar by which
`Ad(h)` acts on the root space `𝔤_α` of a root `α`, which is one-dimensional (Wallach 1988,
0.2.1 (2), printed p. 5); Wallach 1988, 7.4.8, printed p. 248, writes `h^α`. -/
def cartanRootCharacter (α : 𝔥 →ₗ[ℝ] ℂ) : R.cartanSubgroup 𝔥 →* ℂˣ :=
  (LinearMap.det.comp (R.cartanRootAction 𝔥 α)).toHomUnits

/-- **The character `ξ_{2ρ}`** `= ∏_{α ∈ P} ξ_α` of a finite set `P` of roots. -/
def rhoSquareCharacter (P : Finset (𝔥 →ₗ[ℝ] ℂ)) : R.cartanSubgroup 𝔥 →* ℂˣ :=
  ∏ α ∈ P, R.cartanRootCharacter 𝔥 α

/-- **The ρ-cover** `H̃ = {(h, z) ∈ H × ℂˣ : z² = ξ_{2ρ}(h)}` of the Cartan subgroup `H`, for
the positive system `P`. -/
def rhoCover (P : Finset (𝔥 →ₗ[ℝ] ℂ)) : Subgroup (R.cartanSubgroup 𝔥 × ℂˣ) where
  carrier := {x | x.2 ^ 2 = R.rhoSquareCharacter 𝔥 P x.1}
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, Prod.fst_mul, Prod.snd_mul, map_mul, mul_pow] at hx hy ⊢
    rw [hx, hy]
  one_mem' := by simp
  inv_mem' {x} hx := by
    simp only [Set.mem_ofPred_eq, Prod.fst_inv, Prod.snd_inv, map_inv, inv_pow] at hx ⊢
    rw [hx]

theorem mem_rhoCover {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {x : R.cartanSubgroup 𝔥 × ℂˣ} :
    x ∈ R.rhoCover 𝔥 P ↔ x.2 ^ 2 = R.rhoSquareCharacter 𝔥 P x.1 :=
  Iff.rfl

/-- `(h, −z)` lies in the ρ-cover together with `(h, z)`. -/
theorem neg_mem_rhoCover {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {x : R.cartanSubgroup 𝔥 × ℂˣ}
    (hx : x ∈ R.rhoCover 𝔥 P) : (x.1, -x.2) ∈ R.rhoCover 𝔥 P := by
  rw [mem_rhoCover] at hx ⊢
  simpa [neg_pow_two] using hx

open Classical in
/-- **The identification of ρ-covers** for two positive systems `P`, `P'`:
`(h, z) ↦ (h, z ξ_{ρ'−ρ}(h))` with `ξ_{ρ'−ρ} = ∏_{α ∈ P' \ P} ξ_α`, since `ρ' − ρ` is the sum
of the roots in `P'` that are not in `P`. -/
def rhoCoverTransfer (P P' : Finset (𝔥 →ₗ[ℝ] ℂ)) (x : R.cartanSubgroup 𝔥 × ℂˣ) :
    R.cartanSubgroup 𝔥 × ℂˣ :=
  (x.1, x.2 * ∏ α ∈ P' \ P, R.cartanRootCharacter 𝔥 α x.1)

/-- **The Weyl denominator** `Δ(h̃) = ξ_ρ(h̃) ∏_{α ∈ P} (1 − ξ_α(h)⁻¹)` on the ρ-cover, where
`ξ_ρ(h, z) = z` (Knapp 1986, §X.3, printed p. 349, writes `D(h) = ξ_δ(h) ∏ [1 − ξ_α(h)⁻¹]`,
assuming `ξ_δ` is a character of `H`). -/
def weylDenominator (P : Finset (𝔥 →ₗ[ℝ] ℂ)) (x : R.rhoCover 𝔥 P) : ℂ :=
  ((x : R.cartanSubgroup 𝔥 × ℂˣ).2 : ℂ) *
    ∏ α ∈ P, (1 - (((R.cartanRootCharacter 𝔥 α (x : R.cartanSubgroup 𝔥 × ℂˣ).1)⁻¹ : ℂˣ) : ℂ))

open Classical in
/-- **The real-root sign** `ε_R(h) = sign ∏_{α ∈ P real} (1 − ξ_α(h)⁻¹)`, the sign of the real
part of the product (the product is real for real roots; Knapp 1986, §X.3, printed p. 349,
`ε_R = sgn D'_R`). -/
def realRootSign (P : Finset (𝔥 →ₗ[ℝ] ℂ)) (h : R.cartanSubgroup 𝔥) : ℝ :=
  ((SignType.sign (∏ α ∈ P.filter (R.IsRealCartanRoot 𝔥),
    (1 - (((R.cartanRootCharacter 𝔥 α h)⁻¹ : ℂˣ) : ℂ))).re : SignType) : ℝ)

/-- **Harish-Chandra's invariant integral** `F_f^H(h̃) = ε_R(h) Δ(h̃) ∫_{⁰G/H} f(g h g⁻¹) dġ`
for `f : ⁰G → ℂ`, a measure `ν` on `H\⁰G` and `h̃ = (h, z)` in the ρ-cover (Knapp 1986,
Chapter XI, printed p. 402; Wallach 1988, 7.4.8 (1), printed p. 249). The orbital integral is
`cartanOrbitalIntegral 𝔥 ν h f`. -/
def invariantIntegral (P : Finset (𝔥 →ₗ[ℝ] ℂ))
    (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥))) (f : R.zeroGroup → ℂ)
    (x : R.rhoCover 𝔥 P) : ℂ :=
  (R.realRootSign 𝔥 P (x : R.cartanSubgroup 𝔥 × ℂˣ).1 : ℂ) * R.weylDenominator 𝔥 P x *
    cartanOrbitalIntegral 𝔥 ν (((x : R.cartanSubgroup 𝔥 × ℂˣ).1 : R.cartanSubgroup 𝔥) :
      R.zeroGroup) f

/-- `F_f^H(h, −z) = −F_f^H(h, z)`. -/
theorem invariantIntegral_neg (P : Finset (𝔥 →ₗ[ℝ] ℂ))
    (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥))) (f : R.zeroGroup → ℂ)
    (x : R.rhoCover 𝔥 P) :
    R.invariantIntegral 𝔥 P ν f
        ⟨((x : R.cartanSubgroup 𝔥 × ℂˣ).1, -(x : R.cartanSubgroup 𝔥 × ℂˣ).2),
          R.neg_mem_rhoCover 𝔥 x.2⟩ =
      -R.invariantIntegral 𝔥 P ν f x := by
  simp only [invariantIntegral, weylDenominator, Units.val_neg]
  ring

end Characters

end RealReductiveGroup

end Langlands.RealReductive
