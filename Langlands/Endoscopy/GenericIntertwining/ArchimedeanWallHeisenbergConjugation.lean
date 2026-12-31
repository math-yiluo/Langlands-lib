import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergRealization

/-! # Complex conjugation in the special unitary rank-one model -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg

open Langlands.GroupScheme.SU3Root SU21
open Langlands.Archimedean.RealBlockFourierFinite
open ComplexKernel (SU)
open scoped ComplexConjugate ComplexKernel

local instance : Algebra.IsQuadraticExtension ℝ ℂ := ⟨Complex.finrank_real_complex⟩
local notation "U₃" => SU21.group ℝ ℂ
local notation "Mat₃" => Matrix (Fin 3) (Fin 3) ℂ
local notation "ι" => fieldInvolution ℝ ℂ

private theorem gram_conj : (gram ℂ).map conj = gram ℂ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gram]

private theorem form_conj (A : Mat₃) (h : PreservesForm ι A) : PreservesForm ι (A.map conj) := by
  have he : conjugateTranspose ι (A.map conj) = (conjugateTranspose ι A).map conj := by
    ext i j
    simp [conjugateTranspose, real_conjugation]
  have hm := congrArg (fun M : Mat₃ => M.map conj) h
  change (_ * _ * A).map conj = (gram ℂ).map conj at hm
  rw [PreservesForm, he]
  simpa only [Matrix.map_mul, gram_conj] using hm

private theorem det_conj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (h : A.det = 1) :
    (A.map conj).det = 1 := by
  exact (RingHom.map_det conj A).symm.trans (by rw [h, map_one])

private def conjugateHom : U₃ →* U₃ where
  toFun g :=
    let A := (g.val : Mat₃)
    have hd : A.det = 1 := congrArg Units.val g.property.1
    ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (A.map conj) (by rw [det_conj A hd]; exact one_ne_zero),
      Units.ext (det_conj A hd), form_conj A g.property.2⟩
  map_one' := Subtype.ext (Units.ext (Matrix.map_one conj (map_zero _) (map_one _)))
  map_mul' g h := Subtype.ext (Units.ext (Matrix.map_mul (L := (g.val : Mat₃))
    (M := (h.val : Mat₃)) (f := conj)))

/-- Entrywise complex conjugation for the real Gram matrix of the rank-one group. -/
def conjugate : U₃ →ₜ* U₃ where
  toMonoidHom := conjugateHom
  continuous_toFun := by
    have h : Continuous fun g : U₃ => ((conjugateHom g).val : Mat₃) := by
      have hc : Continuous fun g : U₃ => (g.val : Mat₃) :=
        Units.continuous_val.comp continuous_subtype_val
      apply continuous_matrix
      exact fun i j => Complex.continuous_conj.comp (hc.matrix_elem i j)
    apply Continuous.subtype_mk
    apply Units.continuous_iff.mpr
    refine ⟨h, ?_⟩
    have he := h.comp (continuous_inv (G := U₃))
    simp only [Function.comp_def, map_inv] at he
    exact he

theorem conjugate_val (g : U₃) : ((conjugate g).val : Mat₃) = (g.val : Mat₃).map conj := rfl

theorem conjugate_compact (k : SU) : ∃ k' : SU, conjugate (compactBlock k) = compactBlock k' := by
  have he : star (k.val.map conj) = (star k.val).map conj := by
    ext i j
    rfl
  have hu : star k.val * k.val = 1 := k.property.1.1
  have hv : k.val * star k.val = 1 := k.property.1.2
  refine ⟨⟨k.val.map conj, ⟨?_, ?_⟩, det_conj _ k.property.2⟩, ?_⟩
  · rw [he, ← Matrix.map_mul, hu, Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [he, ← Matrix.map_mul, hv, Matrix.map_one _ (map_zero _) (map_one _)]
  · apply Subtype.ext
    apply Units.ext
    rw [conjugate_val, compactBlock_val, compactBlock_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [negativeBlock, map_ofNat]

theorem conjugate_upper (x : ℂ × ℝ) :
    conjugate (upperMatrix x) = upperMatrix (conj x.1, -x.2) := by
  apply Subtype.ext
  apply Units.ext
  rw [conjugate_val, upperMatrix, upperMatrix, n_entries, n_entries]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pivot, skewCoord, real_conjugation, map_ofNat]

theorem conjugate_lower (x : ℂ × ℝ) :
    conjugate (lowerMatrix x) = lowerMatrix (conj x.1, -x.2) := by
  have hw : conjugate (w ℝ ℂ) = w ℝ ℂ := Subtype.ext (Units.ext gram_conj)
  rw [lowerMatrix, lowerMatrix, map_mul, map_mul, hw, conjugate_upper]

private theorem conjugate_m (a b : ℂˣ) (h : conj (a : ℂ) = (b : ℂ)) :
    conjugate (m ℝ ℂ a) = m ℝ ℂ b := by
  apply Subtype.ext
  apply Units.ext
  rw [conjugate_val]
  change (diagonal ι a : Mat₃).map conj = (diagonal ι b : Mat₃)
  rw [diagonal_val, diagonal_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [barUnit_val, real_conjugation, Units.val_inv_eq_inv_val, ← h]

theorem conjugate_split (s : ℝ) : conjugate (splitMatrix s) = splitMatrix s :=
  conjugate_m _ _ (Complex.conj_ofReal _)

theorem conjugate_phase (δ : ℝ) : conjugate (phaseMatrix δ) = phaseMatrix (-δ) := by
  apply conjugate_m
  simp [expMode, ← Complex.exp_conj]

open Langlands.RealReductive Langlands.LinearLieGroup WeylLift Module

universe u v d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S : ParabolicPair R} {w : WeylLift P Q} {J : P.splitPart}
  {B : RootBases S} {a : WeylLift S P} {b : WeylLift S Q}
  {σ : HilbertRepresentation.{v,d} P.zeroLeviSubgroup} {m : ℤ}

namespace Frame

variable (c : Frame w)

/-- Reflect each orthonormal basis, retaining the ordering of the inversion basis. -/
def reflected : Frame w where
  plane := c.plane.map Complex.conjLIE
  axis := c.axis.map (LinearIsometryEquiv.neg ℝ)
  order := c.order

theorem reflected_rep (B : RootBases S) (b : WeylLift S Q) (x : ℂ × ℝ) :
    c.reflected.rep B b x = c.rep B b (conj x.1, -x.2) := by
  let T := Complex.conjLIE.toLinearEquiv.prodCongr (LinearEquiv.neg ℝ (M := ℝ))
  let u := c.plane.toBasis.prod c.axis.toBasis
  let v := c.reflected.plane.toBasis.prod c.reflected.axis.toBasis
  have ht (i : Fin 2 ⊕ Unit) : T (v i) = u i := by
    cases i <;> ext <;> simp [T, u, v, reflected]
  have he : c.reflected.linear B b = T.trans (c.linear B b) := by
    apply v.ext'
    intro i
    rw [LinearEquiv.trans_apply, ht]
    exact (Basis.equiv_apply v i (B.inversionBasis b w) c.order).trans
      (Basis.equiv_apply u i (B.inversionBasis b w) c.order).symm
  rw [rep, he]
  rfl

end Frame

/-- The same geometric data with the sign of the phase weight reversed. -/
def Realization.reflected (c : Realization w B a b σ J m) : Realization w B a b σ J (-m) where
  rep := c.rep
  hom := c.hom.comp conjugate
  compact k := by
    obtain ⟨k',hk⟩ := conjugate_compact k
    rw [ContinuousMonoidHom.coe_comp, Function.comp_apply, hk]
    exact c.compact k'
  lower := c.lower.reflected
  upper := c.upper.reflected
  lower_eq x := by
    rw [ContinuousMonoidHom.coe_comp, Function.comp_apply, conjugate_lower, c.lower_eq,
      Frame.reflected_rep]
  upper_eq x := by
    rw [ContinuousMonoidHom.coe_comp, Function.comp_apply, conjugate_upper, c.upper_eq,
      Frame.reflected_rep]
  split t := by rw [ContinuousMonoidHom.coe_comp, Function.comp_apply, conjugate_split, c.split]
  phase δ := by
    rw [ContinuousMonoidHom.coe_comp, Function.comp_apply, conjugate_phase]
    have he : expMode (-m) δ = expMode m (-δ) := by simp [expMode]
    rw [he]
    exact c.phase (-δ)

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg
