import Langlands.Endoscopy.Generic.SignedFinite
import Langlands.Endoscopy.Generic.SignedTraceProof
import Langlands.Endoscopy.Tempered.UnitaryNilFiniteProof

/-! # Finite paired Gram matrices for the full signed fixed group -/

noncomputable section
open scoped Matrix
namespace Langlands.Endoscopy.Generic
open Shimura.KottwitzDual BaseChange MulAction
universe h

namespace SignedFinite

private theorem roots (E : Type) [Field E] (a : E) : {x : E | x^2 = a}.Finite := by
  by_cases h : ∃ y : E, y^2 = a
  · obtain ⟨y,rfl⟩ := h
    apply ((Set.finite_singleton (-y)).insert y).subset
    intro x hx
    exact eq_or_eq_neg_of_sq_eq_sq x y hx
  · apply Set.finite_empty.subset
    exact fun x hx => (h ⟨x,hx⟩).elim

/-- Norm rescaling on either eigenline of the involution has finitely many
representatives, without choosing coordinates for the fixed field. -/
private theorem entries (E : Type) [Field E] [StarRing E] [CharZero E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] :
    ∃ B : Set E, B.Finite ∧ 0 ∈ B ∧ 1 ∈ B ∧ (∀ x ∈ B, -x ∈ B) ∧
      ∀ c : E, star c = c ∨ star c = -c → c ≠ 0 →
        ∃ t : E, t ≠ 0 ∧ star t * (t * c) ∈ B := by
  obtain ⟨A,hA,h₀,h₁,-,ha⟩ := Tempered.NilFrame.entries E
  let R (a : E) := {x : E | x^2 = star a * a} ∪ {x : E | x^2 = -(star a * a)}
  let B := ⋃ a ∈ A, R a
  have hb (x : E) : x ∈ B ↔ ∃ a ∈ A, x^2 = star a * a ∨ x^2 = -(star a * a) := by
    simp only [B, Set.mem_iUnion, exists_prop, R, Set.mem_union, Set.mem_ofPred_eq]
  refine ⟨B,hA.biUnion (t := R) (fun _ _ => (roots E _).union (roots E _)),
    (hb _).mpr ⟨0,h₀,.inl (by simp)⟩,(hb _).mpr ⟨1,h₁,.inl (by simp)⟩,?_,?_⟩
  · intro x hx
    simpa only [hb, neg_sq] using hx
  · intro c hc hn
    obtain ⟨t,ht,ht'⟩ := ha c hn
    refine ⟨t,ht,(hb _).mpr ⟨_,ht',?_⟩⟩
    rcases hc with hc | hc
    · left; rw [star_mul, star_mul, hc]; ring
    · right; rw [star_mul, star_mul, hc]; ring

end SignedFinite

set_option maxHeartbeats 1200000 in
/-- Equal pairs of Gram matrices give conjugacy by a fixed rational point. -/
theorem signedFinite : SignedFiniteStatement.{h} := by
  classical
  intro F E _ _ _ _ _ _ _ _ _ H _ T _ σ hσ n ι i hfix hi hsk heq
  let _ : StarRing E := {
    star := σ
    star_involutive := by
      intro x
      change (σ * σ) x = x
      rw [hσ]
      rfl
    star_mul := fun x y => (map_mul σ x y).trans (mul_comm _ _)
    star_add := map_add σ }
  let N := Matrix (Fin n) (Fin n) E
  let _ : FiniteDimensional F N := FiniteDimensional.trans F E N
  let J := signedAntidiagonal n E
  let Q := Jᵀ
  let S := signedAdjoint σ n
  have hj : IsUnit J := (signedAntidiagonalUnit n E).isUnit
  have hq : IsUnit Q := ((signedAntidiagonalUnit n E)⁻¹).isUnit
  have hs : Qᴴ = Q ∨ Qᴴ = -Q := by
    have he : Qᴴ = J := by
      ext a b : 1
      simp [Q, J, signedAntidiagonal, apply_ite star]
    rw [he, ← hj.mul_right_inj, ← hj.mul_right_inj (b := J)]
    unfold Q J
    rw [mul_neg, signedAntidiagonal_mul_transpose, signedAntidiagonal_mul_self]
    rcases neg_one_pow_eq_or E (n-1) with e|e
    · left; rw [e, map_one]
    · right; rw [e, map_neg, map_one]
  have hadj (u : N) : Q * S u = uᴴ * Q := by
    change Q * (J * uᴴ * Q) = _
    rw [← mul_assoc, ← mul_assoc, show Q * J = 1 from signedAntidiagonal_transpose_mul n E,
      one_mul]
  have hskew (u : N) (hu : S u * 1 + 1 * u = 0) : uᴴ * Q + Q * u = 0 := by
    rw [mul_one, one_mul] at hu
    rw [← hadj, ← mul_add, hu, mul_zero]
  let tr : N →ₗ[F] F := signedTraceForm F E n 1
  obtain ⟨h1,hm,hI,-,htw,-,hn,-⟩ := signedTrace σ hσ n
  have htr (u : N) : tr u = Algebra.trace F E (Matrix.trace u) := by
    change Algebra.trace F E (Matrix.trace (1 * u)) = _
    rw [one_mul]
  have hc (u v : N) : tr (u * v) = tr (v * u) := by rw [htr, htr, Matrix.trace_mul_comm]
  have hz (u : N) (hu : IsNilpotent u) : tr u = 0 := by
    rw [htr, (Matrix.isNilpotent_trace_of_isNilpotent hu).eq_zero, map_zero]
  have hsep (u : N) (hu : ∀ v, tr (u * v) = 0) : u = 0 := by
    apply hn.1
    intro v
    exact (htr _).symm.trans (hu v)
  let α := {v : T // IsNilpotent (i v)}
  obtain ⟨A,ha,ha₀,ha₁,han,har⟩ := SignedFinite.entries E
  have : Finite A := ha
  have frame (x : α) : ∃ P : Nˣ, ∀ a b, (P.valᴴ * Q * P.val) a b ∈ A ∧
      (P.valᴴ * (Q * i x.val) * P.val) a b ∈ A := by
    have hx : S (i x.val) * 1 + 1 * i x.val = 0 := by
      rw [mul_one, one_mul, show S (i x.val) = _ from hsk _, neg_add_cancel]
    obtain ⟨d,f,hd,hf,hfn,hxf,hdx,hdf⟩ := skewTriple 1 S tr isUnit_one hm hI (.inl h1)
      hc hz hsep (i x.val) x.property hx
    refine UnitaryRegular.NilFrame.frameOfTriple Q (i x.val) d f hq hs x.property hfn
      (hskew _ hx) (hskew _ hd) (hskew _ hf) hxf ?_ ?_ A ha₀ ha₁ han har
    · rw [hdx, two_smul F, two_smul]
    · rw [hdf, two_smul F, two_smul]
  choose P hp using frame
  let c (x : α) (a b : Fin n) : A × A :=
    (⟨_,(hp x a b).1⟩,⟨_,(hp x a b).2⟩)
  apply Tempered.NilFrame.finite_of_code c
  intro x y h
  have h₁ : (P x).valᴴ * Q * (P x).val = (P y).valᴴ * Q * (P y).val := by
    ext a b : 1
    exact congrArg (fun m : Fin n → Fin n → A × A => (m a b).1.val) h
  have h₂ : (P x).valᴴ * (Q * i x.val) * (P x).val =
      (P y).valᴴ * (Q * i y.val) * (P y).val := by
    ext a b : 1
    exact congrArg (fun m : Fin n → Fin n → A × A => (m a b).2.val) h
  let g := P x * (P y)⁻¹
  have hig : g.valᴴ * Q * g.val = Q := UnitaryRegular.NilFrame.remove _ _ _ _ h₁
  have hg : i x.val * g.val = g.val * i y.val := by
    have hgt : IsUnit g.valᴴ := (Matrix.isUnit_conjTranspose _).mpr g.isUnit
    apply (hgt.mul hq).mul_right_inj.mp
    calc
      _ = g.valᴴ * (Q * i x.val) * g.val := by simp only [mul_assoc]
      _ = Q * i y.val := UnitaryRegular.NilFrame.remove (P x) (P y) _ _ h₂
      _ = _ := by rw [← mul_assoc _ g.val (i y.val), hig]
  have hf : signedAdjoint σ n g.val * g.val = 1 := by
    apply hq.mul_right_inj.mp
    rw [← mul_assoc, hadj, hig, mul_one]
  rw [htw, ← Units.val_mul, ← Units.val_one, Units.val_inj, inv_mul_eq_one] at hf
  obtain ⟨j,hj⟩ := hfix g hf
  apply orbit_eq_iff.mpr
  refine ⟨j,hi ?_⟩
  rw [heq, hj, ← hg, mul_assoc, Units.mul_inv, mul_one]

end Langlands.Endoscopy.Generic
