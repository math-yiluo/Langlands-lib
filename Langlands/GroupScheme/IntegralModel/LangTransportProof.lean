import Langlands.GroupScheme.IntegralModel.LangTransport
import Langlands.GroupScheme.Lie.BaseChange

/-! Transfer Lang surjectivity through the coefficient description of integral points. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.IntegralModel

open GaloisPointComparison Langlands.GroupTheory

private lemma reverseLang {P Q : Type*} [Group P] [Group Q] (j : P →* Q)
    (α : Monoid.End P) (β : Q → Q) (h : ∀ x, β (j (α x)) = j x)
    (n : ℕ) (hl : LangSurjective (α ^ n : Monoid.End P)) (x : P) :
    ∃ z : P, j x * β^[n] (j z) = j z := by
  have hi (y : P) (m : ℕ) : β^[m] (j ((α ^ m) y)) = j y := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply, pow_succ']
      change β^[m] (β (j (α ((α ^ m) y)))) = _
      rw [h, ih]
  obtain ⟨y, hy⟩ := hl x⁻¹
  refine ⟨(α ^ n) y⁻¹, ?_⟩
  rw [hi, ← map_mul, map_inv (α ^ n)]
  apply congrArg j
  rw [← inv_inj, mul_inv_rev, inv_inv, inv_inv, ← hy, mul_inv_cancel_left]

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K]
  {G : GroupScheme (Spec (CommRingCat.of K))}
  (M : IntegralModel R K G)
  (A L : Type u) [CommRing A] [IsDomain A] [Field L]
  [Algebra R A] [Algebra A L] [IsFractionRing A L]
  [Algebra K L] [Algebra R L] [IsScalarTower R A L] [IsScalarTower R K L]

private lemma modelPoint_eq (p : G.affinePoints (CommAlgCat.of K L)) :
    M.genericModelPointEquiv L p =
      Lie.affineBaseChangeEquiv R K M.group L
        (G.affinePointsTarget M.genericIso.inv (CommAlgCat.of K L) p) := by
  apply Over.OverMorphism.ext
  rw [genericModelPointEquiv_left, Lie.affineBaseChangeEquiv_left]
  rfl

private def modelPointEquiv :
    rationalPoints (baseChanged K L G) ≃* Lie.AffinePoints M.group L where
  toEquiv := (baseChangeCoeffEquiv K L G).toEquiv.trans (M.genericModelPointEquiv L)
  map_mul' x y := by
    let f : rationalPoints (baseChanged K L G) → Lie.AffinePoints M.group L :=
      fun z => M.genericModelPointEquiv L (baseChangeCoeffEquiv K L G z)
    have hf (z) : f z = Lie.affineBaseChangeEquiv R K M.group L
        (G.affinePointsTarget M.genericIso.inv (CommAlgCat.of K L) (baseChangeCoeffEquiv K L G z)) :=
      modelPoint_eq M L _
    change f (x * y) = f x * f y
    rw [hf, hf, hf, map_mul, map_mul, map_mul]

private lemma modelPointEquiv_action (τ : L ≃ₐ[K] L) (x : rationalPoints (baseChanged K L G)) :
    modelPointEquiv M L (rationalConjugate K L G τ x) =
      Lie.affineMap M.group (τ.toAlgHom.restrictScalars R) (modelPointEquiv M L x) := by
  change M.genericModelPointEquiv L (baseChangeCoeffEquiv K L G
    (rationalConjugate K L G τ x)) = Lie.affineMap M.group _
      (M.genericModelPointEquiv L (baseChangeCoeffEquiv K L G x))
  rw [baseChangeCoeffEquiv_rationalConjugate, modelPoint_eq, modelPoint_eq,
    ← Lie.affineBaseChangeEquiv_naturality]
  apply congrArg (Lie.affineBaseChangeEquiv R K M.group L)
  exact DFunLike.congr_fun (G.affinePointsTarget_naturality M.genericIso.inv
    (CommAlgCat.ofHom τ.toAlgHom)).symm _

private lemma modelPointEquiv_mem (x : rationalPoints (baseChanged K L G)) :
    x ∈ (M.baseChange A L).integralPoints ↔ modelPointEquiv M L x ∈ Set.range
      (Lie.affineMap M.group (IsScalarTower.toAlgHom R A L)) := by
  have h := M.mem_baseChange_coefficientIntegralPoints_iff A L (baseChangeCoeffEquiv K L G x)
  rw [(M.baseChange A L).mem_coefficientIntegralPoints_iff, MulEquiv.symm_apply_apply] at h
  exact h

private lemma affineLang {R A B L : Type u} [CommRing R] [CommRing A] [CommRing B]
    [CommRing L] [Algebra R A] [Algebra R B] [Algebra R L]
    (H : GroupScheme (Spec (CommRingCat.of R)))
    (i : A →ₐ[R] L) (e : B ≃ₐ[R] A) (σ : B ≃ₐ[R] B) (t : L →ₐ[R] L)
    (ht : ∀ b, t (i (e (σ b))) = i (e b))
    (n : ℕ) (hl : LangSurjective ((show Monoid.End (Lie.AffinePoints H B) from
      Lie.affineMap H σ.toAlgHom) ^ n : Monoid.End (Lie.AffinePoints H B)))
    (a : Lie.AffinePoints H A) :
    ∃ b : Lie.AffinePoints H A, Lie.affineMap H i a *
      (Lie.affineMap H t)^[n] (Lie.affineMap H i b) = Lie.affineMap H i b := by
  let j := i.comp e.toAlgHom
  let α : Monoid.End (Lie.AffinePoints H B) := Lie.affineMap H σ.toAlgHom
  have h (x) : Lie.affineMap H t (Lie.affineMap H j (α x)) = Lie.affineMap H j x := by
    have hcomp : (t.comp j).comp σ.toAlgHom = j := AlgHom.ext ht
    change Lie.affineMap H t (Lie.affineMap H j (Lie.affineMap H σ.toAlgHom x)) = _
    rw [← Lie.affineMap_comp, ← Lie.affineMap_comp, hcomp]
  obtain ⟨z, hz⟩ := reverseLang (Lie.affineMap H j) α (Lie.affineMap H t) h n hl
    (Lie.affineMap H e.symm.toAlgHom a)
  have he : e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id R A :=
    AlgHom.ext e.apply_symm_apply
  dsimp only [j] at hz
  rw [Lie.affineMap_comp, ← Lie.affineMap_comp H e.symm.toAlgHom, he, Lie.affineMap_id,
    Lie.affineMap_comp] at hz
  exact ⟨_, hz⟩

/-- The integral subgroup of the extended model satisfies the reverse Lang equation. -/
theorem langTransport : LangTransportStatement.{u} := by
  intro R K _ _ _ _ _ G M A L _ _ _ _ _ _ _ _ _ _ B _ _ e σ τ hτ α n hl a ha
  let E := modelPointEquiv M L
  let β := rationalConjugate K L G τ
  let t := τ.toAlgHom.restrictScalars R
  let i := IsScalarTower.toAlgHom R A L
  obtain ⟨x, hx⟩ := (modelPointEquiv_mem M A L a).mp ha
  obtain ⟨y, hy⟩ := affineLang M.group i e σ t hτ n hl x
  let b := E.symm (Lie.affineMap M.group i y)
  have hb : Lie.affineMap M.group i y = E b := (E.apply_symm_apply _).symm
  refine ⟨b, (modelPointEquiv_mem M A L b).mpr ⟨y, hb⟩, ?_⟩
  have hc : Function.Semiconj E β (Lie.affineMap M.group t) := modelPointEquiv_action M L τ
  apply E.injective
  rw [map_mul, hc.iterate_right n b]
  exact (congrArg₂ (· * ·) hx.symm (congrArg (Lie.affineMap M.group t)^[n] hb.symm)).trans
    (hy.trans hb)

end Langlands.GroupScheme.IntegralModel
