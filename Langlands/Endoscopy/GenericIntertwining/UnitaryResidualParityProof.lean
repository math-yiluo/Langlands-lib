import Langlands.Endoscopy.GenericIntertwining.UnitaryResidualParity
import Langlands.Endoscopy.Parameter.ParityMatrix
import Langlands.Endoscopy.Parameter.ParityChangeBasisProof
import Langlands.Endoscopy.Parameter.ParityChangeLift

/-! # Moving the unitary parity equations to the prescribed Weil lift -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining

open Parameter Weil.Local QuasiSplitUnitary
open _root_.Langlands.Endoscopy.Classification
open _root_.Langlands.LocalFactor.CommonClosure
open _root_.Matrix

universe u

namespace UnitaryBlocks

/-- If an invertible matrix `B` satisfies `Bᵀ = (-1)^(m-1) • (B * A)`, then `det A = 1`:
the determinant introduces the sign `(-1)^(m(m-1)) = 1`. -/
theorem det_eq_one_of_transpose_eq_sign_mul {m : ℕ} (B A : ComplexGL m)
    (h : B.val.transpose = ((-1 : ℂ) ^ (m - 1)) • (B.val * A.val)) : A.val.det = 1 := by
  have he : Even ((m-1)*m) := by
    by_cases hm : Even m
    · exact hm.mul_left _
    · have : Even (m-1) := by rw [Nat.even_iff] at hm ⊢; omega
      exact this.mul_right _
  have hd := congrArg Matrix.det h
  rw [det_transpose,det_smul,Fintype.card_fin,← pow_mul,he.neg_one_pow,one_mul,det_mul] at hd
  exact mul_left_cancel₀ (show B.val.det ≠ 0 from (GeneralLinearGroup.det B).ne_zero)
    (hd.symm.trans (mul_one B.val.det).symm)

variable {W : Type u} [Group W] [TopologicalSpace W] {m : ℕ}

/-- A quadratic character takes the value `-1` outside its kernel. -/
theorem quadratic_eq_neg_one_of_ne_one (q : Quadratic W) (s : W) (hs : q.val s ≠ 1) :
    q.val s = -1 := by
  have h : (q.val s : ℂ) ^ 2 = 1 := by exact congrArg Units.val (q.property.2.2 s)
  apply Units.ext
  exact (sq_eq_one_iff.mp h).resolve_left fun he => hs (Units.ext he)

/-- Conjugate parity of sign `(-1)^(m-1)` for the conjugation data `quadraticAction q`
gives, at any lift `s` outside the kernel of `q`, an invertible Gram matrix pairing
`ρ` with its conjugate by `s` on the Arthur-trivial part, together with the parity
equation at `s ^ 2`. -/
theorem conjugatePairing_of_forUnitary (q : Quadratic W) (ρ : AHom .nonarchimedean q.val.ker m)
    (hρ : ForUnitary (quadraticAction q) m ρ) (s : W) (hs : q.val s ≠ 1) :
    ∃ B : ComplexGL m,
      (∀ x y : q.val.ker, y.val = s⁻¹ * x.val * s → ∀ d : SL₂,
        (ρ ((y,d),1)).val.transpose * B.val * (ρ ((x,d),1)).val = B.val) ∧
      ∀ h₂ : s ^ 2 ∈ q.val.ker,
        B.val.transpose = ((-1 : ℂ) ^ (m - 1)) • (B.val * (ρ ((⟨s ^ 2,h₂⟩,1),1)).val) := by
  let w := q.property.2.1.choose
  have hw : q.val w ≠ 1 := q.property.2.1.choose_spec
  let a : q.val.ker := ⟨w⁻¹ * s,by
    rw [MonoidHom.mem_ker,map_mul,map_inv,quadratic_eq_neg_one_of_ne_one q w hw,
      quadratic_eq_neg_one_of_ne_one q s hs,inv_mul_cancel]⟩
  let u : ASource .nonarchimedean q.val.ker := ((a,1),1)
  let D := (quadraticAction q).changeLift u
  have hp : HasParity D ρ ((-1 : ℂ) ^ (m-1)) :=
    ((parityChangeLift _ (quadraticAction q) _ ρ u).2 _).mpr hρ
  obtain ⟨_,B,hB,hB'⟩ := (parityMatrix _ D m ρ _).mp hp
  refine ⟨B,?_,?_⟩
  · intro x y hy d
    have he : D.c ((x,d),1) = ((y,d),1) := by
      refine Prod.ext (Prod.ext (Subtype.ext ?_) ?_) ?_
      · change (w⁻¹ * s)⁻¹ * (w⁻¹ * x.val * w⁻¹⁻¹) * (w⁻¹ * s)⁻¹⁻¹ = y.val
        rw [hy]; group
      · change (1 : SL₂)⁻¹ * d * (1 : SL₂)⁻¹⁻¹ = d
        simp
      · change (1 : SL₂)⁻¹ * 1 * (1 : SL₂)⁻¹⁻¹ = 1
        simp
    have h := hB ((x,d),1)
    rw [he] at h
    exact h
  · intro h₂
    have he : D.d = ((⟨s ^ 2,h₂⟩,1),1) := by
      refine Prod.ext (Prod.ext (Subtype.ext ?_) ?_) ?_
      · change w ^ 2 * (w⁻¹ * (w⁻¹ * s) * w⁻¹⁻¹) * (w⁻¹ * s) = s ^ 2
        group
        rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl,zpow_natCast,pow_two]
      · change (1 : SL₂) * 1 * 1 = 1
        simp
      · change (1 : SL₂) * 1 * 1 = 1
        simp
    rw [he] at hB'
    exact hB'

end UnitaryBlocks

open UnitaryBlocks in
/-- The residual unitary pairing equations hold at every outside lift, with determinant
one at its square. -/
theorem unitaryResidualParity : UnitaryResidualParityStatement.{u} := by
  intro p hp F D q hq m ψ φ₀ φ hφ he s hs
  obtain ⟨ρ,hρ,hfit⟩ := ψ.property
  obtain ⟨τ,hτ,_,hr⟩ := hφ
  obtain ⟨S,hS⟩ := Quotient.exact (hρ.trans hτ.symm)
  have ht : ForUnitary (quadraticAction q) m τ.val := by
    have eq : τ.val = changeBasis ρ.val S := by
      apply MonoidHom.ext
      intro x
      change τ.val x = S * ρ.val x * S⁻¹
      rw [hS x,mul_inv_cancel_right]
    rw [eq]
    exact ((parityChangeBasis _ (quadraticAction q) m ρ.val S).2.1 _).mpr hfit
  have hs' : q.val s ≠ 1 := by change s ∉ q.val.ker; rwa [hq]
  obtain ⟨B,hB,hB'⟩ := conjugatePairing_of_forUnitary (m := m) q τ.val ht s hs'
  let f : weilSubgroup F D → q.val.ker := fun x => ⟨x.val,hq.symm ▸ x.property⟩
  have hv (x : weilSubgroup F D) (d : SL₂) : τ.val ((f x,d),1) = φ₀.val (x,d) := by
    change restrictHom τ.val (f x,d) = _
    rw [hr]
    exact he (f x) x.property d
  refine ⟨B,?_,?_⟩
  · intro x y hy d
    rw [← hv,← hv]
    exact hB (f x) (f y) hy d
  · intro h₂
    have h := hB' (show s ^ 2 ∈ q.val.ker by rwa [hq])
    have ht' : B.val.transpose = ((-1 : ℂ) ^ (m - 1)) • (B.val * (φ₀.val (⟨s ^ 2,h₂⟩,1)).val) := by
      rw [← hv]
      exact h
    exact ⟨ht',det_eq_one_of_transpose_eq_sign_mul B _ ht'⟩

end Langlands.Endoscopy.GenericIntertwining
