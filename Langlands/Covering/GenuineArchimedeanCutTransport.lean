import Langlands.Covering.GenuineBlockAverageCalculus
import Langlands.Covering.GenuineCutLocalFactors
import Langlands.Global.ArchimedeanBlockCutContraction
import Langlands.Group.GL.TriangularParabolic

/-! # Transport of a lifted archimedean cut -/

noncomputable section

set_option autoImplicit false

open Langlands.GeneralLinear Langlands.Global Multiplicative NumberField

namespace Langlands.Covering.GenuineAutomorphic

variable {K : Type*} [Field K] [NumberField K] {r a b : ℕ}
  {E : Type*} [Group E] [TopologicalSpace E]
  {p : E →* AdelicGL K r} {s : RationalGL K r →* E}

local notation "Mi" => Matrix (Fin a) (Fin b) (mixedEmbedding.mixedSpace K)
local notation "Ma" => Matrix (Fin a) (Fin b) (Adeles K)

/-- Multiply a mixed-coordinate cut on the left by the upper-left block of the
inverse archimedean matrix and on the right by the lower-right block of the
archimedean matrix. -/
def archimedeanCutTransport (h : a + b = r) (l : E) (X : Mi) : Mi :=
  let g := archimedeanGLCoordinates K r (AdelicGL.infinite K r (p l))
  upperLeftBlock h g⁻¹.val * X * lowerRightBlock h g.val

theorem continuous_archimedeanCutTransport (hp : Continuous p) (h : a + b = r) :
    Continuous (fun z : E × Mi => archimedeanCutTransport (p := p) h z.1 z.2) := by
  have hg : Continuous fun z : E × Mi =>
      archimedeanGLCoordinates K r (AdelicGL.infinite K r (p z.1)) :=
    (archimedeanGLCoordinates K r).continuous.comp
      ((AdelicGL.infinite K r).continuous.comp (hp.comp continuous_fst))
  let i := fun j : Fin a => blockEquiv h (Sum.inl j)
  let k := fun j : Fin b => blockEquiv h (Sum.inr j)
  exact (((Units.continuous_val.comp hg.inv).matrix_submatrix i i).matrix_mul
    continuous_snd).matrix_mul ((Units.continuous_val.comp hg).matrix_submatrix k k)

omit [NumberField K] in
private theorem upperLeftBlock_mul_inv_eq_one (h : a + b = r)
    (g : ArchimedeanGL K r) (hg : g ∈ upperTriangularSubgroup r (mixedEmbedding.mixedSpace K)) :
    upperLeftBlock h g.val * upperLeftBlock h g⁻¹.val = 1 := by
  have hmul : g.val * g⁻¹.val = 1 := g.val_inv
  have hblock := congrArg (fun M : Matrix (Fin r) (Fin r) (mixedEmbedding.mixedSpace K) =>
    M.submatrix (blockEquiv h) (blockEquiv h)) hmul
  rw [← Matrix.submatrix_mul_equiv _ _ _ (blockEquiv h),
    submatrix_blockEquiv_eq_fromBlocks h (hasZeroLowerLeftBlock_of_isUpperTriangular hg a),
    submatrix_blockEquiv_eq_fromBlocks h
      (hasZeroLowerLeftBlock_of_isUpperTriangular ((upperTriangularSubgroup _ _).inv_mem hg) a),
    Matrix.fromBlocks_multiply, Matrix.submatrix_one_equiv] at hblock
  apply Matrix.ext
  intro i j
  simpa only [Matrix.mul_zero, add_zero, Matrix.fromBlocks_apply₁₁, Matrix.one_apply,
    Sum.inl.injEq] using
    congrArg (fun M => M (Sum.inl i) (Sum.inl j)) hblock

/-- Transport a pure archimedean cut across a lift of an upper triangular adelic matrix. -/
theorem cutArchimedeanLift_mul_upperTriangular (U : UnipotentLiftFamily p s)
    (hcent : ∀ x, p x = 1 → ∀ y, x * y = y * x) {m : ℕ} (hm : 0 < m)
    (hker : ∀ x, p x = 1 → x ^ m = 1) (h : a + b = r) (l : E)
    (hl : p l ∈ upperTriangularSubgroup r (Adeles K)) (X : Mi) :
    cutArchimedeanLift U h (ofAdd X) * l =
      l * cutArchimedeanLift U h (ofAdd (archimedeanCutTransport (p := p) h l X)) := by
  let g := archimedeanGLCoordinates K r (AdelicGL.infinite K r (p l))
  have hg : g ∈ upperTriangularSubgroup r (mixedEmbedding.mixedSpace K) := by
    intro i j hji
    change InfiniteAdeleRing.ringEquiv_mixedSpace K ((p l) i j).1 = 0
    rw [hl hji]
    exact map_zero (InfiniteAdeleRing.ringEquiv_mixedSpace K)
  let L : Mi →+ Mi :=
    { toFun := archimedeanCutTransport (p := p) h l
      map_zero' := by simp [archimedeanCutTransport]
      map_add' := fun Y Z => by simp [archimedeanCutTransport, Matrix.mul_add, Matrix.add_mul] }
  let cut := (cutArchimedeanLift U h).toMonoidHom
  have hproj (Y : Mi) :
      p (cut (ofAdd Y) * l) = p (l * cut (ofAdd (L Y))) := by
    apply (AdelicGL.split K r).injective
    apply Prod.ext
    · apply (archimedeanGLCoordinates K r).injective
      change archimedeanGLCoordinates K r
        (AdelicGL.infinite K r (p (cutArchimedeanLift U h (ofAdd Y) * l))) =
        archimedeanGLCoordinates K r
          (AdelicGL.infinite K r (p (l * cutArchimedeanLift U h (ofAdd (L Y)))))
      simp only [map_mul, infinite_coordinates_projection_cutArchimedeanLift]
      exact blockUnipotent_mul_eq_mul_blockUnipotent h g
        (hasZeroLowerLeftBlock_of_isUpperTriangular hg a) _
        (upperLeftBlock_mul_inv_eq_one h g hg) Y
    · change AdelicGL.finite K r (p (cut (ofAdd Y) * l)) =
        AdelicGL.finite K r (p (l * cut (ofAdd (L Y))))
      simp [cut]
  let f := cut.comp (cutArchimedeanPart (K := K) (a := a) (b := b)).toAddMonoidHom.toMultiplicative
  let q := (MulAut.conj l).toMonoidHom.comp
    (cut.comp (L.comp (cutArchimedeanPart (K := K)).toAddMonoidHom).toMultiplicative)
  have hfq : f = q := by
    apply eq_of_comp_eq_on_divisible hcent hm hker
    intro Y
    have hpY := hproj (cutArchimedeanPart Y.toAdd)
    change p (cut (ofAdd (cutArchimedeanPart Y.toAdd))) =
      p (l * cut (ofAdd (L (cutArchimedeanPart Y.toAdd))) * l⁻¹)
    rw [map_mul, map_inv, ← hpY, map_mul, mul_inv_cancel_right]
  let A : Ma := X.map (fun x => ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm x, 0))
  have hA : cutArchimedeanPart A = X :=
    Matrix.ext fun i j => (InfiniteAdeleRing.ringEquiv_mixedSpace K).apply_symm_apply (X i j)
  have he := DFunLike.congr_fun hfq (ofAdd A)
  change cut (ofAdd (cutArchimedeanPart A)) = l * cut (ofAdd (L (cutArchimedeanPart A))) * l⁻¹ at he
  rw [hA, eq_mul_inv_iff_mul_eq] at he
  exact he

/-- After transport through the triangular lift, left invariance along lifted radical
elements removes the cut entries joining different blocks. -/
theorem apply_cutArchimedeanLift_mul_eq_sameBlockCut (U : UnipotentLiftFamily p s)
    (hcent : ∀ x, p x = 1 → ∀ y, x * y = y * x) {m : ℕ} (hm : 0 < m)
    (hker : ∀ x, p x = 1 → x ^ m = 1) (P : BlockShape r) (h : a + b = r)
    {φ : E → ℂ}
    (hfix : ∀ A : Ma, p (U.lift h (ofAdd A)) ∈ P.unipotentSubgroup (Adeles K) →
      ∀ g, φ (U.lift h (ofAdd A) * g) = φ g)
    (l : E) (hl : p l ∈ upperTriangularSubgroup r (Adeles K)) (X : Mi) (g : E) :
    φ (cutArchimedeanLift U h (ofAdd X) * (l * g)) =
      φ (l * (cutArchimedeanLift U h (ofAdd
        (sameBlockCut P h (archimedeanCutTransport (p := p) h l X))) * g)) := by
  let cut := cutArchimedeanLift U h
  let Y := archimedeanCutTransport (p := p) h l X
  let S := sameBlockCut P h Y
  let R := Y - S
  let Z := archimedeanCutTransport (p := p) h l⁻¹ R
  let ins : Mi → Ma := fun A => A.map (fun x => ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm x, 0))
  have hR : p (cut (ofAdd R)) ∈ P.unipotentSubgroup (Adeles K) := by
    change p (U.lift h (ofAdd (ins R))) ∈ _
    rw [U.isUnipotentLift h]
    suffices he : ins R = ins Y - sameBlockCut P h (ins Y) by
      rw [he]
      exact blockUnipotent_sub_sameBlockCut_mem P h (ins Y)
    ext i j
    simp only [ins, R, S, Matrix.map_apply, Matrix.sub_apply, sameBlockCut, Matrix.of_apply]
    split_ifs
    · simp only [sub_self, map_zero]
      rfl
    · simp only [sub_zero]
  have hl' : p l⁻¹ ∈ upperTriangularSubgroup r (Adeles K) := by
    rw [map_inv]
    exact (upperTriangularSubgroup _ _).inv_mem hl
  have hback : cut (ofAdd R) * l⁻¹ = l⁻¹ * cut (ofAdd Z) :=
    cutArchimedeanLift_mul_upperTriangular U hcent hm hker h l⁻¹ hl' R
  have hconj : l * cut (ofAdd R) * l⁻¹ = cut (ofAdd Z) := by
    rw [mul_assoc, hback, mul_inv_cancel_left]
  have hZ : p (cut (ofAdd Z)) ∈ P.unipotentSubgroup (Adeles K) := by
    rw [← hconj, map_mul, map_mul, map_inv]
    let L : P.parabolic (Adeles K) := ⟨p l, P.mem_parabolic_of_isUpperTriangular _ hl⟩
    rcases hR with ⟨u, hu, he⟩
    refine ⟨L * u * L⁻¹, (P.unipotentRadicalNormal (Adeles K)).conj_mem u hu L, ?_⟩
    change p l * u.val * (p l)⁻¹ = _
    rw [show u.val = p (cut (ofAdd R)) from he]
  have hsum : cut (ofAdd Y) = cut (ofAdd R) * cut (ofAdd S) := by
    rw [← map_mul, ← ofAdd_add, sub_add_cancel]
  calc
    φ (cut (ofAdd X) * (l * g)) = φ (l * (cut (ofAdd Y) * g)) := by
      rw [← mul_assoc, cutArchimedeanLift_mul_upperTriangular U hcent hm hker h l hl, mul_assoc]
    _ = φ (cut (ofAdd Z) * (l * (cut (ofAdd S) * g))) := by
      rw [hsum, ← hconj]
      congr 1
      group
    _ = φ (l * (cut (ofAdd S) * g)) := hfix (ins Z) hZ _

end Langlands.Covering.GenuineAutomorphic
