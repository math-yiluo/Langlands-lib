import Langlands.Representation.RealReductive.ComplexGroupTwistCharacter
import Langlands.Representation.RealReductive.ComplexGroupUnitaryEquivalence
import Langlands.Shimura.Unitary.HarrisClozelRegularTwistedOrbitClosed

/-!
# The twist of a unitary representation of `GL_n(ℂ)` by `θ(g) = σ(g)⁻¹`

Let `σ(X) = J X* J` be an involution of `M_n(ℂ)` (`J* = J`, so `J² = 1`) and
`θ(g) = σ(g)⁻¹`. This module defines:

* `twistHarris`: the automorphism `(A, B) ↦ (-J Bᵀ J, -Jᵀ Aᵀ Jᵀ)` of
  `𝔤𝔩_n(ℂ) × 𝔤𝔩_n(ℂ)`. It maps `(X, X̄)` to `(-σX, -σX‾)`, the differential of `θ` on the
  real Lie algebra.
* `isComplexTangent_inverseUnits`: `θ` maps a tangent curve with tangent `X` to one with
  tangent `-σ X`.
-/

noncomputable section

open Langlands.Archimedean Langlands.Shimura Langlands.Shimura.ClozelRealPlace Filter
open scoped TensorProduct Matrix Topology ComplexConjugate

set_option autoImplicit false

namespace Langlands.RealReductive.ComplexGroupGK

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}

/-! ## The derivative of the inverse along a tangent curve -/

/-- If `M(0) = 1` and `M` has entrywise derivative `X` at `0`, then `M⁻¹` has entrywise
derivative `-X` at `0`. -/
theorem hasDerivAt_inv_entry {M : ℝ → Matrix (Fin n) (Fin n) ℂ} {X : Matrix (Fin n) (Fin n) ℂ}
    (h0 : M 0 = 1) (hd : ∀ a b, HasDerivAt (fun t => M t a b) (X a b) 0)
    (hu : ∀ t, IsUnit (M t).det) (a b : Fin n) :
    HasDerivAt (fun t => (M t)⁻¹ a b) (-X a b) 0 := by
  have hM : Tendsto M (𝓝 0) (𝓝 1) := by
    rw [← h0]
    exact tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => (hd i j).continuousAt.tendsto
  have hdet : ContinuousAt Ring.inverse (1 : Matrix (Fin n) (Fin n) ℂ).det := by
    rw [Matrix.det_one, Ring.inverse_eq_inv']
    exact continuousAt_inv₀ one_ne_zero
  have hinv : Tendsto (fun t => (M t)⁻¹) (𝓝 0) (𝓝 1) := by
    have h := (continuousAt_matrix_inv 1 hdet).tendsto.comp hM
    rwa [inv_one] at h
  have hentry : ∀ k, Tendsto (fun t => (M t)⁻¹ a k) (𝓝[≠] 0)
      (𝓝 ((1 : Matrix (Fin n) (Fin n) ℂ) a k)) := by
    intro k
    have hc : Continuous fun N : Matrix (Fin n) (Fin n) ℂ => N a k :=
      (continuous_apply k).comp (continuous_apply a)
    exact (hc.tendsto 1).comp (hinv.mono_left nhdsWithin_le_nhds)
  rw [hasDerivAt_iff_tendsto_slope]
  have hslope : ∀ k, Tendsto (slope (fun t => M t k b) 0) (𝓝[≠] 0) (𝓝 (X k b)) :=
    fun k => hasDerivAt_iff_tendsto_slope.mp (hd k b)
  have hlim := (tendsto_finsetSum Finset.univ fun k _ => (hentry k).mul (hslope k)).neg
  have hval : -∑ k, (1 : Matrix (Fin n) (Fin n) ℂ) a k * X k b = -X a b := by
    simp [Matrix.one_apply]
  rw [hval] at hlim
  have h1 : ∀ t, (M t)⁻¹ a b - (M 0)⁻¹ a b = -∑ k, (M t)⁻¹ a k * (M t k b - M 0 k b) := by
    intro t
    have hmul : (M t)⁻¹ * M t = 1 := Matrix.nonsing_inv_mul _ (hu t)
    have hid : (M t)⁻¹ - (M 0)⁻¹ = -((M t)⁻¹ * (M t - M 0)) := by
      rw [h0, inv_one, mul_sub, hmul, mul_one, neg_sub]
    have := congrFun (congrFun hid a) b
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply] at this
    rw [this]
  have key : ∀ t, slope (fun t => (M t)⁻¹ a b) 0 t =
      -∑ k, (M t)⁻¹ a k * slope (fun t => M t k b) 0 t := by
    intro t
    simp only [slope_def_module]
    rw [h1 t, smul_neg, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_smul_comm]
  exact hlim.congr fun t => (key t).symm

/-! ## The automorphism of `𝔤𝔩_n(ℂ) × 𝔤𝔩_n(ℂ)` -/

theorem transpose_mul_self_of {J : Matrix (Fin n) (Fin n) ℂ} (hJ2 : J * J = 1) :
    J.transpose * J.transpose = 1 := by
  rw [← Matrix.transpose_mul, hJ2, Matrix.transpose_one]

theorem twistLie_surjective (K : Matrix (Fin n) (Fin n) ℂ) (hK : K * K = 1) :
    Function.Surjective (twistLie K hK) := by
  intro X
  refine ⟨-(K * X * K).transpose, ?_⟩
  rw [twistLie_apply, Matrix.transpose_neg, Matrix.transpose_transpose]
  simp only [mul_neg, neg_mul, neg_neg, ← Matrix.mul_assoc, hK, Matrix.one_mul]
  rw [Matrix.mul_assoc, hK, Matrix.mul_one]

/-- The automorphism `(A, B) ↦ (-J Bᵀ J, -Jᵀ Aᵀ Jᵀ)` of `𝔤𝔩_n(ℂ) × 𝔤𝔩_n(ℂ)`. -/
def twistHarris (J : Matrix (Fin n) (Fin n) ℂ) (hJ2 : J * J = 1) :
    HarrisUnitaryLieAlgebra n Bool →ₗ⁅ℂ⁆ HarrisUnitaryLieAlgebra n Bool where
  toFun X := HarrisUnitaryLieAlgebra.mk fun b =>
    if b then twistLie J.transpose (transpose_mul_self_of hJ2) (X.matrices false)
    else twistLie J hJ2 (X.matrices true)
  map_add' X Y := by
    apply HarrisUnitaryLieAlgebra.ext
    funext b
    cases b
    · exact map_add (twistLie J hJ2) _ _
    · exact map_add (twistLie J.transpose _) _ _
  map_smul' c X := by
    apply HarrisUnitaryLieAlgebra.ext
    funext b
    cases b
    · exact map_smul (twistLie J hJ2) _ _
    · exact map_smul (twistLie J.transpose _) _ _
  map_lie' {X Y} := by
    apply HarrisUnitaryLieAlgebra.ext
    funext b
    rw [HarrisUnitaryLieAlgebra.matrices_lie]
    cases b
    · change twistLie J hJ2 (⁅X, Y⁆.matrices true) = ⁅twistLie J hJ2 (X.matrices true),
        twistLie J hJ2 (Y.matrices true)⁆
      rw [HarrisUnitaryLieAlgebra.matrices_lie, Pi.sub_apply, Pi.mul_apply, Pi.mul_apply,
        ← Ring.lie_def, LieHom.map_lie]
    · change twistLie J.transpose _ (⁅X, Y⁆.matrices false) =
        ⁅twistLie J.transpose _ (X.matrices false), twistLie J.transpose _ (Y.matrices false)⁆
      rw [HarrisUnitaryLieAlgebra.matrices_lie, Pi.sub_apply, Pi.mul_apply, Pi.mul_apply,
        ← Ring.lie_def, LieHom.map_lie]

theorem twistHarris_blockHom_false (J : Matrix (Fin n) (Fin n) ℂ) (hJ2 : J * J = 1)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    twistHarris J hJ2 (blockHom false A) =
      blockHom true (twistLie J.transpose (transpose_mul_self_of hJ2) A) := by
  rw [blockHom_apply, blockHom_apply]
  apply HarrisUnitaryLieAlgebra.ext
  funext c
  cases c
  · change twistLie J hJ2 (Pi.single (M := fun _ => Matrix (Fin n) (Fin n) ℂ) false A true) =
      Pi.single (M := fun _ => Matrix (Fin n) (Fin n) ℂ) true
        (twistLie J.transpose (transpose_mul_self_of hJ2) A) false
    rw [Pi.single_eq_of_ne (by decide), Pi.single_eq_of_ne (by decide), map_zero]
  · change twistLie J.transpose (transpose_mul_self_of hJ2)
        (Pi.single (M := fun _ => Matrix (Fin n) (Fin n) ℂ) false A false) =
      Pi.single (M := fun _ => Matrix (Fin n) (Fin n) ℂ) true
        (twistLie J.transpose (transpose_mul_self_of hJ2) A) true
    rw [Pi.single_eq_same, Pi.single_eq_same]

theorem twistHarris_blockHom_true (J : Matrix (Fin n) (Fin n) ℂ) (hJ2 : J * J = 1)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    twistHarris J hJ2 (blockHom true A) = blockHom false (twistLie J hJ2 A) := by
  rw [blockHom_apply, blockHom_apply]
  apply HarrisUnitaryLieAlgebra.ext
  funext c
  cases c
  · change twistLie J hJ2 (Pi.single (M := fun _ => Matrix (Fin n) (Fin n) ℂ) true A true) =
      Pi.single (M := fun _ => Matrix (Fin n) (Fin n) ℂ) false (twistLie J hJ2 A) false
    rw [Pi.single_eq_same, Pi.single_eq_same]
  · change twistLie J.transpose (transpose_mul_self_of hJ2)
        (Pi.single (M := fun _ => Matrix (Fin n) (Fin n) ℂ) true A false) =
      Pi.single (M := fun _ => Matrix (Fin n) (Fin n) ℂ) false (twistLie J hJ2 A) true
    rw [Pi.single_eq_of_ne (by decide), Pi.single_eq_of_ne (by decide), map_zero]

/-! ## The involution `σ(X) = J X* J` -/

section Involution

variable (σ : AlgebraInvolution ℝ (MatrixAlgebra n)) {J : Matrix (Fin n) (Fin n) ℂ}

theorem map_conj_of_star_eq (hJ : star J = J) : J.map (starRingEnd ℂ) = J.transpose := by
  ext i j
  have h := congrFun (congrFun hJ j) i
  rw [Matrix.star_apply] at h
  rw [Matrix.map_apply, Matrix.transpose_apply, ← h, RCLike.star_def]

theorem map_conj_star (Y : Matrix (Fin n) (Fin n) ℂ) :
    (star Y).map (starRingEnd ℂ) = Y.transpose := by
  ext i j
  rw [Matrix.map_apply, Matrix.star_apply, Matrix.transpose_apply, RCLike.star_def,
    Complex.conj_conj]

/-- `twistHarris` maps `(X, X̄)` to `(-σX, -σX‾)`. -/
theorem twistHarris_complexification (hJ : star J = J)
    (hσ : ∀ X : MatrixAlgebra n, σ X () = J * star (X ()) * J) (hJ2 : J * J = 1)
    (X : MatrixAlgebra n) :
    twistHarris J hJ2 (complexification X) = complexification (-(σ X)) := by
  apply HarrisUnitaryLieAlgebra.ext
  funext b
  cases b
  · change twistLie J hJ2 ((X ()).map (starRingEnd ℂ)) = (-(σ X)) ()
    rw [twistLie_apply, Pi.neg_apply, hσ, Matrix.star_eq_conjTranspose, Matrix.conjTranspose,
      Matrix.transpose_map]
    rfl
  · change twistLie J.transpose (transpose_mul_self_of hJ2) (X ()) =
      ((-(σ X)) ()).map (starRingEnd ℂ)
    rw [twistLie_apply, Pi.neg_apply, hσ, Matrix.map_neg _ (fun a => map_neg _ a),
      Matrix.map_mul, Matrix.map_mul, map_conj_of_star_eq hJ, map_conj_star]

/-! ## The automorphism `θ(g) = σ(g)⁻¹` -/

theorem matrixOf_inverseUnits (hσ : ∀ X : MatrixAlgebra n, σ X () = J * star (X ()) * J)
    (g : ComplexGroup n) :
    matrixOf (σ.inverseUnits g) = J * star (matrixOf g⁻¹) * J :=
  hσ _

theorem matrixOf_mul (g h : ComplexGroup n) : matrixOf (g * h) = matrixOf g * matrixOf h :=
  rfl

theorem matrixOf_inv_mul (g : ComplexGroup n) : matrixOf g⁻¹ * matrixOf g = 1 := by
  rw [← matrixOf_mul, inv_mul_cancel]
  rfl

theorem matrixOf_mul_inv (g : ComplexGroup n) : matrixOf g * matrixOf g⁻¹ = 1 := by
  rw [← matrixOf_mul, mul_inv_cancel]
  rfl

theorem matrixOf_inv (g : ComplexGroup n) : matrixOf g⁻¹ = (matrixOf g)⁻¹ :=
  (Matrix.inv_eq_left_inv (matrixOf_inv_mul g)).symm

theorem isUnit_det_matrixOf (g : ComplexGroup n) : IsUnit (matrixOf g).det :=
  Matrix.isUnit_det_of_right_inverse (matrixOf_mul_inv g)

/-- **`θ` on tangent curves.** -/
theorem isComplexTangent_inverseUnits
    (hσ : ∀ X : MatrixAlgebra n, σ X () = J * star (X ()) * J) {c : ℝ → ComplexGroup n}
    {X : MatrixAlgebra n} (hc : IsComplexTangent c X) :
    IsComplexTangent (fun t => σ.inverseUnits (c t)) (-(σ X)) := by
  refine ⟨by simp only [hc.1, map_one], fun a b => ?_⟩
  have h0 : matrixOf (c 0) = 1 := by rw [hc.1]; rfl
  have hinv := hasDerivAt_inv_entry (M := fun t => matrixOf (c t)) h0 hc.2
    (fun t => isUnit_det_matrixOf _)
  have hfun : (fun t => matrixOf (σ.inverseUnits (c t)) a b) = fun t =>
      ∑ l, (∑ k, J a k * star ((matrixOf (c t))⁻¹ l k)) * J l b := by
    funext t
    rw [matrixOf_inverseUnits σ hσ, matrixOf_inv]
    simp only [Matrix.mul_apply, Matrix.star_apply]
  have hval : (-(σ X)) () a b = ∑ l, (∑ k, J a k * star (-(X () l k))) * J l b := by
    rw [Pi.neg_apply, hσ, Matrix.neg_apply]
    simp only [Matrix.mul_apply, Matrix.star_apply, star_neg, mul_neg, neg_mul,
      Finset.sum_neg_distrib]
  rw [hfun, hval]
  exact HasDerivAt.fun_sum fun l _ =>
    (HasDerivAt.fun_sum fun k _ => ((hinv l k).star).const_mul _).mul_const _

theorem mem_compact_iff (g : ComplexGroup n) :
    g ∈ (compactInvolution n).unitary ↔ matrixOf g * star (matrixOf g) = 1 := by
  rw [(compactInvolution n).mem_unitary_iff]
  change (g : MatrixAlgebra n) * compactInvolution n g = 1 ↔ _
  rw [compactInvolution_apply_eq_star]
  constructor
  · intro h
    exact congrFun h ()
  · intro h
    funext u
    cases u
    exact h

/-- `θ` preserves the compact unitary group. -/
theorem inverseUnits_mem_compact (hJ : star J = J)
    (hσ : ∀ X : MatrixAlgebra n, σ X () = J * star (X ()) * J) {u : ComplexGroup n}
    (hu : u ∈ (compactInvolution n).unitary) :
    σ.inverseUnits u ∈ (compactInvolution n).unitary := by
  have hJ2 : J * J = 1 := signatureForm_mul_self hσ
  rw [mem_compact_iff] at hu ⊢
  have hinv : matrixOf u⁻¹ = star (matrixOf u) := by
    rw [matrixOf_inv]
    exact Matrix.inv_eq_right_inv hu
  rw [matrixOf_inverseUnits σ hσ, hinv, star_star, star_mul, star_mul, hJ]
  rw [show J * matrixOf u * J * (J * (star (matrixOf u) * J)) =
      J * (matrixOf u * (J * J) * star (matrixOf u)) * J by noncomm_ring, hJ2, Matrix.mul_one,
    hu, Matrix.mul_one, hJ2]

theorem inverseUnits_inverseUnits (g : ComplexGroup n) :
    σ.inverseUnits (σ.inverseUnits g) = g :=
  σ.inverseUnits.symm_apply_apply g

/-- The `U(n)`-finite vectors of `P ∘ θ` are those of `P`. -/
theorem complexFinite_twist (hJ : star J = J)
    (hσ : ∀ X : MatrixAlgebra n, σ X () = J * star (X ()) * J) (P : ComplexGroupRepresentation n) :
    (complexFinite n (P.action.comp σ.inverseUnits.toMonoidHom)).toSubmodule =
      (complexFinite n P.action).toSubmodule := by
  set ρθ := (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp
    (P.action.comp σ.inverseUnits.toMonoidHom)).comp (compactInvolution n).unitary.subtype
    with hρθ
  set ρ := (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp P.action).comp
    (compactInvolution n).unitary.subtype with hρ
  have h : ∀ v, FiniteVectors.orbitSpan ρθ v = FiniteVectors.orbitSpan ρ v := by
    intro v
    unfold FiniteVectors.orbitSpan
    congr 1
    ext w
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨⟨σ.inverseUnits k, inverseUnits_mem_compact σ hJ hσ k.2⟩, ?_⟩
      rw [hρ, hρθ]
      rfl
    · rintro ⟨k, rfl⟩
      refine ⟨⟨σ.inverseUnits k, inverseUnits_mem_compact σ hJ hσ k.2⟩, ?_⟩
      rw [hρ, hρθ]
      change P.action (σ.inverseUnits (σ.inverseUnits k)) v = P.action k v
      rw [inverseUnits_inverseUnits]
  have key : ∀ v, FiniteVectors.IsFiniteVector ρθ v ↔ FiniteVectors.IsFiniteVector ρ v := by
    intro v
    unfold FiniteVectors.IsFiniteVector
    rw [h v]
  ext v
  exact key v

/-- The Lie algebra action of `P ∘ θ`: `P.lie ∘ twistHarris` on the common `U(n)`-finite
vectors. -/
def twistLieAction (hJ : star J = J)
    (hσ : ∀ X : MatrixAlgebra n, σ X () = J * star (X ()) * J) (P : ComplexGroupRepresentation n) :
    HarrisUnitaryLieAlgebra n Bool →ₗ⁅ℂ⁆
      Module.End ℂ (complexFinite n (P.action.comp σ.inverseUnits.toMonoidHom)).toSubmodule :=
  (((LinearEquiv.ofEq _ _ (complexFinite_twist σ hJ hσ P)).symm.conjAlgEquiv ℂ).toAlgHom.toLieHom).comp
    (P.lie.comp (twistHarris J (signatureForm_mul_self hσ)))

theorem twistLieAction_apply_coe (hJ : star J = J)
    (hσ : ∀ X : MatrixAlgebra n, σ X () = J * star (X ()) * J) (P : ComplexGroupRepresentation n)
    (Y : HarrisUnitaryLieAlgebra n Bool)
    (x : (complexFinite n (P.action.comp σ.inverseUnits.toMonoidHom)).toSubmodule) :
    ((twistLieAction σ hJ hσ P Y x : _) : P.Space) =
      ((P.lie (twistHarris J (signatureForm_mul_self hσ) Y)
        ⟨(x : P.Space), (complexFinite_twist σ hJ hσ P).le x.2⟩ : _) : P.Space) :=
  rfl

/-- **The twisted representation `P ∘ θ`.** -/
def twistRep (hJ : star J = J) (hσ : ∀ X : MatrixAlgebra n, σ X () = J * star (X ()) * J)
    (P : ComplexGroupRepresentation n) : ComplexGroupRepresentation n where
  Space := P.Space
  action := P.action.comp σ.inverseUnits.toMonoidHom
  continuous_action :=
    P.continuous_action.comp ((continuous_inverseUnits σ).prodMap continuous_id)
  unitary g x y := P.unitary _ x y
  irreducible := ⟨P.irreducible.1, fun W hW hinv => P.irreducible.2 W hW fun g w hw => by
    have h := hinv (σ.inverseUnits g) w hw
    change P.action (σ.inverseUnits (σ.inverseUnits g)) w ∈ W at h
    rwa [inverseUnits_inverseUnits] at h⟩
  lie := twistLieAction σ hJ hσ P
  differentiates c X hc x := by
    have h := P.differentiates _ _ (isComplexTangent_inverseUnits σ hσ hc)
      ⟨(x : P.Space), (complexFinite_twist σ hJ hσ P).le x.2⟩
    rw [← twistHarris_complexification σ hJ hσ (signatureForm_mul_self hσ)] at h
    rw [twistLieAction_apply_coe]
    exact h

end Involution

end Langlands.RealReductive.ComplexGroupGK
