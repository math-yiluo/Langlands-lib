import Langlands.Global.Factors.RealTwoBlockJacquetSection
import Langlands.Representation.Archimedean.RealSignedOrthogonalDifferential
import Langlands.Representation.Archimedean.OrthogonalFinitePolynomial
import Langlands.Representation.Archimedean.RealLeviTwoBlock

/-! # Smoothness of the two-block induced section -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped Matrix Matrix.Norms.Operator Manifold ContDiff

namespace Langlands.Global.CuspidalPairEisenstein.LocalJacquet.RealTwoBlock

open Langlands.Archimedean Langlands.GeneralLinear
open Langlands.Global.RankinSelbergGlobal
open RealGodement RealGodementProfiles RealIwasawa PrincipalSeriesExtension GramFormula
open Langlands.Archimedean.RealSignedOrthogonalDifferential

/-! ## The orthogonal Iwasawa factor in matrix coordinates -/

section Matrix

variable {n : ℕ}

local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

theorem kpart_val_eq_signedOrthogonal (g : Langlands.GeneralLinear n ℝ) :
    ((kpart g : Langlands.GeneralLinear n ℝ) : Mat) = signedOrthogonal (g : Mat) := by
  have hb := isPosUpper_bpart g
  have hκ : ((kpart g : Langlands.GeneralLinear n ℝ) : Mat) *
      ((kpart g : Langlands.GeneralLinear n ℝ) : Mat)ᵀ = 1 := by
    have := Matrix.mem_unitaryGroup_iff.mp (kpart g).property
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hg : (g : Mat) = ((bpart g : Langlands.GeneralLinear n ℝ) : Mat) *
      ((kpart g : Langlands.GeneralLinear n ℝ) : Mat) := by
    rw [← Units.val_mul, bpart_mul_kpart]
  rw [hg, signedOrthogonal_mul hb.1 (fun l => (hb.2 l).ne') hκ]
  have hd : Matrix.diagonal (fun i => signReal (((bpart g : Langlands.GeneralLinear n ℝ) : Mat) i i)) = 1 := by
    rw [← Matrix.diagonal_one]
    congr 1
    funext i
    simp [signReal, hb.2 i]
  rw [hd, Matrix.one_mul]

theorem bpart_val_eq (g : Langlands.GeneralLinear n ℝ) :
    ((bpart g : Langlands.GeneralLinear n ℝ) : Mat) = (g : Mat) * (signedOrthogonal (g : Mat))ᵀ := by
  rw [← kpart_val_eq_signedOrthogonal]
  have h : (((kpart g : Langlands.GeneralLinear n ℝ)⁻¹ : Langlands.GeneralLinear n ℝ) : Mat) =
      ((kpart g : Langlands.GeneralLinear n ℝ) : Mat)ᵀ :=
    RealIwasawa.val_inv_of_mem (kpart g)
  rw [bpart, Units.val_mul, h]

theorem contDiffAt_signedOrthogonal_entry {y : Mat} (hy : IsUnit y) (p q : Fin n) :
    ContDiffAt ℝ ∞ (fun x : Mat => signedOrthogonal x p q) y :=
  (PrincipalSeriesExtension.contDiff_entry p q).contDiffAt.comp y (contDiffAt_signedOrthogonal hy)

theorem contDiffAt_bpartMatrix_entry {y : Mat} (hy : IsUnit y) (p q : Fin n) :
    ContDiffAt ℝ ∞ (fun x : Mat => (x * (signedOrthogonal x)ᵀ) p q) y := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact ContDiffAt.sum fun k _ =>
    (PrincipalSeriesExtension.contDiff_entry p k).contDiffAt.mul (contDiffAt_signedOrthogonal_entry hy q k)

end Matrix

/-! ## Products of smooth complex functions -/

theorem contMDiff_mul_complex {m : ℕ} {f g : Langlands.GeneralLinear m ℝ → ℂ}
    (hf : ContMDiff (matrixModel ℝ m) 𝓘(ℝ, ℂ) ∞ f) (hg : ContMDiff (matrixModel ℝ m) 𝓘(ℝ, ℂ) ∞ g) :
    ContMDiff (matrixModel ℝ m) 𝓘(ℝ, ℂ) ∞ (fun x => f x * g x) :=
  (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).comp_contMDiff (hf.prodMk_space hg)

/-! ## Profiles evaluated at the orthogonal factor -/

theorem contMDiff_profile_kpart {n : ℕ} {φ : Matrix.unitaryGroup (Fin n) ℝ → ℂ}
    (hc : Continuous φ)
    (hfin : FiniteDimensional ℂ (Submodule.span ℂ
      (Set.range fun k : Matrix.unitaryGroup (Fin n) ℝ => fun x => φ (x * k))))
    (c : Matrix.unitaryGroup (Fin n) ℝ) :
    ContMDiff (matrixModel ℝ n) 𝓘(ℝ, ℂ) ∞ (fun g : Langlands.GeneralLinear n ℝ => φ (c * kpartU g)) := by
  have hψc : Continuous fun k : Matrix.unitaryGroup (Fin n) ℝ => φ (c * k) :=
    hc.comp (continuous_const.mul continuous_id)
  have hψfin : FiniteDimensional ℂ (Submodule.span ℂ
      (Set.range fun k : Matrix.unitaryGroup (Fin n) ℝ => fun x => φ (c * (x * k)))) := by
    apply Submodule.finiteDimensional_of_le
      (S₂ := (Submodule.span ℂ (Set.range fun k : Matrix.unitaryGroup (Fin n) ℝ =>
        fun x => φ (x * k))).map (LinearMap.funLeft ℂ ℂ (fun x => c * x)))
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    refine ⟨fun x => φ (x * k), Submodule.subset_span ⟨k, rfl⟩, ?_⟩
    funext x
    simp only [LinearMap.funLeft_apply, mul_assoc]
  obtain ⟨P, hP⟩ := OrthogonalFinitePolynomial.exists_mvPolynomial_of_finiteDimensional_span hψc hψfin
  refine contMDiff_of_contDiffOn (ψ := fun y : Matrix (Fin n) (Fin n) ℝ =>
    MvPolynomial.eval (fun ij => ((signedOrthogonal y ij.1 ij.2 : ℝ) : ℂ)) P) ?_ ?_
  · intro y hy
    refine (contDiffAt_mvPolynomial_eval P fun ij => ?_).contDiffWithinAt
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp y (contDiffAt_signedOrthogonal_entry hy ij.1 ij.2)
  · intro g
    rw [hP (kpartU g)]
    refine congrArg (fun v => MvPolynomial.eval v P) (funext fun ij => ?_)
    change ((((kpart g : Langlands.GeneralLinear n ℝ) : Matrix (Fin n) (Fin n) ℝ) ij.1 ij.2 : ℝ) : ℂ) = _
    rw [kpart_val_eq_signedOrthogonal]

/-! ## Functions of the Levi blocks of the Borel factor -/

variable {r t : ℕ}

local notation "G" => Langlands.GeneralLinear (r + t + 2) ℝ
local notation "UN" => Matrix.unitaryGroup (Fin (r + t + 2)) ℝ
local notation "U₁" => Matrix.unitaryGroup (Fin (r + 1)) ℝ
local notation "U₂" => Matrix.unitaryGroup (Fin (t + 1)) ℝ

/-- The first diagonal block of a matrix. -/
def block₀ (y : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  Matrix.of fun a a' => y ((blockShape r t).index (0 : Fin 2) a) ((blockShape r t).index (0 : Fin 2) a')

/-- The second diagonal block of a matrix. -/
def block₁ (y : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℝ) : Matrix (Fin (t + 1)) (Fin (t + 1)) ℝ :=
  Matrix.of fun b b' => y ((blockShape r t).index (1 : Fin 2) b) ((blockShape r t).index (1 : Fin 2) b')

theorem leviOf_zero_val (g : G) :
    (leviOf g (0 : Fin 2)).val =
      block₀ ((g : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℝ) *
        (signedOrthogonal (g : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℝ))ᵀ) := by
  rw [← bpart_val_eq]
  rfl

theorem leviOf_one_val (g : G) :
    (leviOf g (1 : Fin 2)).val =
      block₁ ((g : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℝ) *
        (signedOrthogonal (g : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℝ))ᵀ) := by
  rw [← bpart_val_eq]
  rfl

theorem contDiffAt_block₀ {y : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℝ} (hy : IsUnit y) :
    ContDiffAt ℝ ∞ (fun x : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℝ =>
      block₀ (x * (signedOrthogonal x)ᵀ)) y := by
  let ofMatrix : (Fin (r + 1) → Fin (r + 1) → ℝ) →L[ℝ] Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  apply ofMatrix.contDiff.contDiffAt.comp y
  exact contDiffAt_pi.2 fun a => contDiffAt_pi.2 fun a' => contDiffAt_bpartMatrix_entry hy _ _

theorem contDiffAt_block₁ {y : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℝ} (hy : IsUnit y) :
    ContDiffAt ℝ ∞ (fun x : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℝ =>
      block₁ (x * (signedOrthogonal x)ᵀ)) y := by
  let ofMatrix : (Fin (t + 1) → Fin (t + 1) → ℝ) →L[ℝ] Matrix (Fin (t + 1)) (Fin (t + 1)) ℝ :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  apply ofMatrix.contDiff.contDiffAt.comp y
  exact contDiffAt_pi.2 fun b => contDiffAt_pi.2 fun b' => contDiffAt_bpartMatrix_entry hy _ _

theorem contMDiff_leviOf_zero {W : Langlands.GeneralLinear (r + 1) ℝ → ℂ}
    (hW : ContMDiff (matrixModel ℝ (r + 1)) 𝓘(ℝ, ℂ) ∞ W) :
    ContMDiff (matrixModel ℝ (r + t + 2)) 𝓘(ℝ, ℂ) ∞ (fun g : G => W (leviOf g (0 : Fin 2))) := by
  refine contMDiff_of_contDiffOn (ψ := fun y => unitsExtension W
    (block₀ (y * (signedOrthogonal y)ᵀ))) ?_ ?_
  · intro y hy
    have hy' : IsUnit y := hy
    have hu : IsUnit (block₀ (y * (signedOrthogonal y)ᵀ)) := by
      have h := leviOf_zero_val (r := r) (t := t) hy'.unit
      rw [IsUnit.unit_spec] at h
      rw [← h]
      exact Units.isUnit _
    exact ((contDiffOn_unitsExtension hW).contDiffAt
      (isOpen_setOf_isUnit_matrix.mem_nhds hu)).comp y (contDiffAt_block₀ hy') |>.contDiffWithinAt
  · intro g
    rw [← leviOf_zero_val, unitsExtension_val]

theorem contMDiff_leviOf_one {W : Langlands.GeneralLinear (t + 1) ℝ → ℂ}
    (hW : ContMDiff (matrixModel ℝ (t + 1)) 𝓘(ℝ, ℂ) ∞ W) :
    ContMDiff (matrixModel ℝ (r + t + 2)) 𝓘(ℝ, ℂ) ∞ (fun g : G => W (leviOf g (1 : Fin 2))) := by
  refine contMDiff_of_contDiffOn (ψ := fun y => unitsExtension W
    (block₁ (y * (signedOrthogonal y)ᵀ))) ?_ ?_
  · intro y hy
    have hy' : IsUnit y := hy
    have hu : IsUnit (block₁ (y * (signedOrthogonal y)ᵀ)) := by
      have h := leviOf_one_val (r := r) (t := t) hy'.unit
      rw [IsUnit.unit_spec] at h
      rw [← h]
      exact Units.isUnit _
    exact ((contDiffOn_unitsExtension hW).contDiffAt
      (isOpen_setOf_isUnit_matrix.mem_nhds hu)).comp y (contDiffAt_block₁ hy') |>.contDiffWithinAt
  · intro g
    rw [← leviOf_one_val, unitsExtension_val]

/-! ## The half modulus -/

theorem contMDiff_sqrt_absDet_pow {n : ℕ} (k : ℕ) :
    ContMDiff (matrixModel ℝ n) 𝓘(ℝ, ℂ) ∞ (fun m : Langlands.GeneralLinear n ℝ =>
      ((Real.sqrt (|(m : Matrix (Fin n) (Fin n) ℝ).det| ^ k) : ℝ) : ℂ)) := by
  refine contMDiff_of_contDiffOn (ψ := fun Y : Matrix (Fin n) (Fin n) ℝ =>
    ((Real.sqrt (|Y.det| ^ k) : ℝ) : ℂ)) ?_ fun _ => rfl
  intro Y hY
  have hY' : IsUnit Y := hY
  have hdet : Y.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det Y).mp hY').ne_zero
  have hd : ContDiff ℝ ∞ fun Y : Matrix (Fin n) (Fin n) ℝ => Y.det :=
    contDiff_det_comp fun p q => PrincipalSeriesExtension.contDiff_entry p q
  have habs : ContDiffAt ℝ ∞ (fun Y : Matrix (Fin n) (Fin n) ℝ => |Y.det| ^ k) Y :=
    ((contDiffAt_abs hdet).comp Y hd.contDiffAt).pow k
  have hpos : 0 < |Y.det| ^ k := pow_pos (abs_pos.mpr hdet) k
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp Y
    ((Real.contDiffAt_sqrt hpos.ne').comp Y habs)).contDiffWithinAt

theorem contMDiff_sqrt_absDet_pow_inv {n : ℕ} (k : ℕ) :
    ContMDiff (matrixModel ℝ n) 𝓘(ℝ, ℂ) ∞ (fun m : Langlands.GeneralLinear n ℝ =>
      (((Real.sqrt (|(m : Matrix (Fin n) (Fin n) ℝ).det| ^ k))⁻¹ : ℝ) : ℂ)) := by
  refine contMDiff_of_contDiffOn (ψ := fun Y : Matrix (Fin n) (Fin n) ℝ =>
    (((Real.sqrt (|Y.det| ^ k))⁻¹ : ℝ) : ℂ)) ?_ fun _ => rfl
  intro Y hY
  have hY' : IsUnit Y := hY
  have hdet : Y.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det Y).mp hY').ne_zero
  have hd : ContDiff ℝ ∞ fun Y : Matrix (Fin n) (Fin n) ℝ => Y.det :=
    contDiff_det_comp fun p q => PrincipalSeriesExtension.contDiff_entry p q
  have habs : ContDiffAt ℝ ∞ (fun Y : Matrix (Fin n) (Fin n) ℝ => |Y.det| ^ k) Y :=
    ((contDiffAt_abs hdet).comp Y hd.contDiffAt).pow k
  have hpos : 0 < |Y.det| ^ k := pow_pos (abs_pos.mpr hdet) k
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp Y
    (((Real.contDiffAt_sqrt hpos.ne').comp Y habs).inv
      (Real.sqrt_pos.mpr hpos).ne')).contDiffWithinAt

theorem sqrt_leviModulus (m : (blockShape r t).Levi ℝ) :
    Real.sqrt (leviModulus ℝ r t m) =
      Real.sqrt (|(m (0 : Fin 2)).val.det| ^ (t + 1)) *
        (Real.sqrt (|(m (1 : Fin 2)).val.det| ^ (r + 1)))⁻¹ := by
  rw [leviModulus_eq, div_eq_mul_inv, Real.sqrt_mul (pow_nonneg (abs_nonneg _) _), Real.sqrt_inv]

theorem contMDiff_sqrt_leviModulus :
    ContMDiff (matrixModel ℝ (r + t + 2)) 𝓘(ℝ, ℂ) ∞
      (fun g : G => ((Real.sqrt (leviModulus ℝ r t (leviOf g)) : ℝ) : ℂ)) := by
  have h := contMDiff_mul_complex
    (contMDiff_leviOf_zero (r := r) (t := t) (contMDiff_sqrt_absDet_pow (t + 1)))
    (contMDiff_leviOf_one (r := r) (t := t) (contMDiff_sqrt_absDet_pow_inv (r + 1)))
  refine h.congr fun g => ?_
  simp only [sqrt_leviModulus, Complex.ofReal_mul]


/-! ## Smoothness of the section -/

variable {p₁ : Fin (r + 1) → Fin 2} {p₂ : Fin (t + 1) → Fin 2} {a : ℝˣ}
  {z₁ : Fin (r + 1) → ℂ} {z₂ : Fin (t + 1) → ℂ}

theorem contMDiff_leviMap_leviOf {w : U₁ × U₂ → ℂ} (hw : IsLeviProfile p₁ p₂ w) :
    ContMDiff (matrixModel ℝ (r + t + 2)) 𝓘(ℝ, ℂ) ∞
      (fun g : G => leviMap a p₁ p₂ z₁ z₂ w (leviOf g (0 : Fin 2)) (leviOf g (1 : Fin 2))) := by
  obtain ⟨m, nodes, e, he, hdec⟩ := exists_decomposition hw
  refine (contMDiff_finsetSum (t := Finset.univ) fun j _ => contMDiff_mul_complex
    (contMDiff_leviOf_zero (r := r) (t := t)
      (contMDiff_blockMap a p₁ z₁ (fun κ₁ => w (κ₁, nodes j))))
    (contMDiff_leviOf_one (r := r) (t := t) (contMDiff_blockMap a p₂ z₂ (e j)))).congr fun g => ?_
  exact leviMap_eq_sum hw he hdec _ _

/-- The section of an orthogonal compact profile is smooth. -/
theorem contMDiff_twoBlockSection {φ : UN → ℂ} (hφ : IsCompactProfile (blockCat p₁ p₂) φ) :
    ContMDiff (matrixModel ℝ (r + t + 2)) 𝓘(ℝ, ℂ) ∞ (twoBlockSection a p₁ p₂ z₁ z₂ φ) := by
  let E := Submodule.span ℂ (Set.range fun k : UN => profileSlice φ k)
  have hE : FiniteDimensional ℂ E := finiteDimensional_slices hφ.2.1 compactLevi id
  have hEl : E ≤ leviProfiles p₁ p₂ :=
    Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact isLeviProfile_profileSlice hφ k)
  obtain ⟨M, nodes, w, hw, hrec⟩ :=
    Langlands.Analysis.finiteSubspaceInterpolation (U₁ × U₂) Unit (fun _ => E)
  have hslice (k : UN) : profileSlice φ k =
      ∑ j ∈ Finset.univ, φ (compactLevi (nodes j) * k) • w () j := by
    have hmem : profileSlice φ k ∈ ⨆ _ : Unit, E := by
      rw [iSup_const]
      exact Submodule.subset_span ⟨k, rfl⟩
    funext κ
    rw [hrec _ hmem κ, Fintype.sum_unique, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, profileSlice]
    ring
  have hwl (j : Fin M) : IsLeviProfile p₁ p₂ (w () j) := hEl (hw () j)
  have heq (g : G) : twoBlockSection a p₁ p₂ z₁ z₂ φ g =
      ((Real.sqrt (leviModulus ℝ r t (leviOf g)) : ℝ) : ℂ) *
        ∑ j ∈ Finset.univ, φ (compactLevi (nodes j) * kpartU g) *
          leviMap a p₁ p₂ z₁ z₂ (w () j) (leviOf g (0 : Fin 2)) (leviOf g (1 : Fin 2)) := by
    rw [twoBlockSection, hslice, leviMap_sum _ _ _ hwl]
  refine (contMDiff_mul_complex contMDiff_sqrt_leviModulus
    (contMDiff_finsetSum (t := Finset.univ) fun j _ => contMDiff_mul_complex
      (contMDiff_profile_kpart hφ.1 hφ.2.1 (compactLevi (nodes j)))
      (contMDiff_leviMap_leviOf (a := a) (z₁ := z₁) (z₂ := z₂) (hwl j)))).congr fun g => ?_
  exact heq g

end Langlands.Global.CuspidalPairEisenstein.LocalJacquet.RealTwoBlock
