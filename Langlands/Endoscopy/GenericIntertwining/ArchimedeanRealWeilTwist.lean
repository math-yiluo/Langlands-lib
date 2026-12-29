import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRealGLTwist
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRealGLWeil
import Langlands.Endoscopy.GenericIntertwining.ComplexClassicalImaginary

/-! # Permutations and imaginary twists of the real GL Weil matrix -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLFactor

open Langlands.Weil.Archimedean Langlands.Endoscopy.Parameter Langlands.LocalFactor.Archimedean
  Langlands.RealReductive Langlands.Archimedean
open RealComplexTwist
open scoped _root_.Matrix

universe w
variable {n : ℕ} {ds es : List RealBlock}
  {π : HilbertRepresentation.{0,w} (GL (Fin n) ℝ)}
  {φ ψ : LRep .archimedean RealWeil n}

/-- Permuting a list gives an actual linear equivalence of its sum models. -/
theorem realModel_perm (h : ds.Perm es) :
    ∃ T : (realModel ds).val.obj ≃ₗ[ℂ] (realModel es).val.obj,
      ∀ g v, T ((realModel ds).val.representation g v) =
        (realModel es).val.representation g (T v) := by
  induction h with
  | nil => exact ⟨LinearEquiv.refl ℂ _, fun _ _ => rfl⟩
  | cons x _ ih =>
    obtain ⟨T, hT⟩ := ih
    refine ⟨(LinearEquiv.refl ℂ x.representation.val.obj).prodCongr T, fun g v => ?_⟩
    exact Prod.ext rfl (hT g v.2)
  | swap x y ds =>
    let A := x.representation.val.obj
    let B := y.representation.val.obj
    let C := (realModel ds).val.obj
    exact ⟨((LinearEquiv.prodAssoc ℂ B A C).symm.trans
      ((LinearEquiv.prodComm ℂ B A).prodCongr (LinearEquiv.refl ℂ C))).trans
      (LinearEquiv.prodAssoc ℂ A B C), fun _ _ => rfl⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨T, hT⟩ := ih₁
    obtain ⟨S, hS⟩ := ih₂
    exact ⟨T.trans S, fun g v => by rw [LinearEquiv.trans_apply, hT, hS]; rfl⟩

theorem realWeilMatrix_perm (hp : ds.Perm es)
    (e : (realModel ds).val.obj ≃ₗ[ℂ] (Fin n → ℂ))
    (f : (realModel es).val.obj ≃ₗ[ℂ] (Fin n → ℂ)) :
    ∃ a : ComplexGL n, ∀ g, realWeilMatrix es f g = a * realWeilMatrix ds e g * a⁻¹ := by
  obtain ⟨T, hT⟩ := realModel_perm hp
  have he : realWeilMatrix es f = realWeilMatrix ds (T.trans f) := by
    apply MonoidHom.ext
    intro g
    apply Matrix.GeneralLinearGroup.toLin.injective
    apply Units.ext
    apply LinearMap.ext
    intro v
    rw [realWeilMatrix_apply, realWeilMatrix_apply, LinearEquiv.trans_apply, hT,
      LinearEquiv.symm_trans_apply, T.apply_symm_apply]
  rw [he]
  exact realWeilMatrix_conjugate _ _

theorem IsRealMatrixParameter.unique_up_to_conjugacy
    (h : IsRealMatrixParameter π φ) (h' : IsRealMatrixParameter π ψ) :
    ∃ a : ComplexGL n, ∀ g, ψ.val g = a * φ.val g * a⁻¹ := by
  obtain ⟨ds, e, hd, hb, he⟩ := h
  obtain ⟨es, f, hd', _, hf⟩ := h'
  rw [he, hf]
  exact realWeilMatrix_perm (hd.perm hd' hb) e f

/-- The normalized power of the positive Weil norm on both components. -/
def realWeilPower (s : ℂ) (g : RealWeil) : ℂ :=
  (((RealWeil.norm g : ℝˣ) : ℝ) : ℂ) ^ s

theorem realWeilPower_j (s : ℂ) : realWeilPower s RealWeil.j = 1 := by
  simp [realWeilPower]

private theorem twist_line (s : ℂ) (d : RealCharacterData) (g : RealWeil) :
    ((RealJacquetFrobenius.charData d.parity (d.exponent + s)).character
        (RealWeil.abelianCoordinate g) : ℂ) =
      realWeilPower s g * (d.character (RealWeil.abelianCoordinate g) : ℂ) := by
  have hn : |(RealWeil.abelianCoordinate g : ℝ)| = (RealWeil.norm g : ℝ) := by
    change |((if g.parity then -1 else 1 : ℝˣ) : ℝ) * (RealWeil.norm g : ℝ)| = _
    split <;> simp [abs_of_pos (RealWeil.norm_pos g)]
  rw [RealCharacterData.character_eq, d.character_eq, hn]
  simp only [RealJacquetFrobenius.charData, realWeilPower]
  rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (RealWeil.norm_pos g).ne')]
  ring

private theorem twist_char (s : ℂ) (d : ComplexCharacterData) (z : ComplexWeil) :
    ((characterOfParams d.weight (d.exponent + s)).character z : ℂ) =
      (((complexNorm z : ℝˣ) : ℝ) : ℂ) ^ s * (d.character z : ℂ) := by
  rw [ComplexClassical.character_eq_complexNorm, ComplexClassical.character_eq_complexNorm,
    characterOfParams_exponent, characterOfParams_weight,
    Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (complexNorm_pos z).ne')]
  ring

private theorem twist_plane (s : ℂ) (d : ComplexCharacterData) (g : RealWeil) (v : ℂ × ℂ) :
    twoDimensionalAction (characterOfParams d.weight (d.exponent + s)).character g v =
      realWeilPower s g • twoDimensionalAction d.character g v := by
  have hs : (complexNorm (star g.complexPart) : ℝ) = (complexNorm g.complexPart : ℝ) := by
    simp
  have hm : (complexNorm (-1) : ℝ) = 1 := by simp
  rw [twoDimensionalAction_apply, twoDimensionalAction_apply]
  simp only [twist_char, hs, hm, Complex.ofReal_one, Complex.one_cpow, one_mul]
  change _ = ((((complexNorm g.complexPart : ℝˣ) : ℝ) : ℂ) ^ s) • _
  split <;> ext <;> simp [mul_assoc]

theorem realModel_twist (s : ℂ) (ds : List RealBlock) :
    ∃ T : (realModel ds).val.obj ≃ₗ[ℂ] (realModel (ds.map (realBlockComplexTwist s))).val.obj,
      ∀ g v, (realModel (ds.map (realBlockComplexTwist s))).val.representation g (T v) =
        realWeilPower s g • T ((realModel ds).val.representation g v) := by
  induction ds with
  | nil =>
    refine ⟨LinearEquiv.refl ℂ _, fun _ _ => ?_⟩
    exact @Subsingleton.elim (Fin 0 → ℂ) inferInstance _ _
  | cons d ds ih =>
    obtain ⟨T, hT⟩ := ih
    cases d with
    | character c =>
      refine ⟨(LinearEquiv.refl ℂ ℂ).prodCongr T, fun g v => Prod.ext ?_ (hT g v.2)⟩
      let z : ℂ := v.1
      change ((RealJacquetFrobenius.charData c.parity (c.exponent + s)).character
        (RealWeil.abelianCoordinate g) : ℂ) * z =
          realWeilPower s g * ((c.character (RealWeil.abelianCoordinate g) : ℂ) * z)
      rw [twist_line, mul_assoc]
    | induced c =>
      exact ⟨(LinearEquiv.refl ℂ (ℂ × ℂ)).prodCongr T,
        fun g v => Prod.ext (twist_plane s c g v.1) (hT g v.2)⟩

theorem realWeilMatrix_twist (s : ℂ)
    (e : (realModel ds).val.obj ≃ₗ[ℂ] (Fin n → ℂ)) :
    ∃ f : (realModel (ds.map (realBlockComplexTwist s))).val.obj ≃ₗ[ℂ] (Fin n → ℂ),
      ∀ g, (realWeilMatrix (ds.map (realBlockComplexTwist s)) f g).val =
        realWeilPower s g • (realWeilMatrix ds e g).val := by
  obtain ⟨T, hT⟩ := realModel_twist s ds
  let f := T.symm.trans e
  refine ⟨f, fun g => ?_⟩
  apply Matrix.toLin'.injective
  rw [map_smul]
  apply LinearMap.ext
  intro v
  change (Matrix.GeneralLinearGroup.toLin
    (realWeilMatrix (ds.map (realBlockComplexTwist s)) f g)).val v =
    realWeilPower s g • (Matrix.GeneralLinearGroup.toLin (realWeilMatrix ds e g)).val v
  rw [realWeilMatrix_apply, realWeilMatrix_apply]
  change e (T.symm ((realModel (ds.map (realBlockComplexTwist s))).val.representation g
    (T (e.symm v)))) = _
  rw [hT, map_smul, T.symm_apply_apply, map_smul]

/-- The changed parameter exists and every choice differs by a fixed conjugation
from the scalar twist of the original matrix on the whole real Weil group. -/
theorem IsRealMatrixParameter.twist (h : IsRealMatrixParameter π φ)
    (hu : π.IsUnitary) (hi : π.IsIrreducible) (s : ℂ) (hs : s.re = 0) :
    (∃ ψ, IsRealMatrixParameter ((realTwist n s hs).change π) ψ) ∧
    ∀ ψ, IsRealMatrixParameter ((realTwist n s hs).change π) ψ →
      ∃ a : ComplexGL n, ∀ g, (ψ.val g).val =
        realWeilPower s g • (a * φ.val g * a⁻¹).val := by
  obtain ⟨ds, e, hd, hb, he⟩ := h
  have ht := hd.twist hu hi s hs
  have hz := hb.twist s hs
  refine ⟨exists_realMatrixParameter ⟨_, ht, hz⟩, ?_⟩
  rintro ψ ⟨es, f, hd', _, hf⟩
  obtain ⟨E, hE⟩ := realWeilMatrix_twist s e
  obtain ⟨a, ha⟩ := realWeilMatrix_perm (ht.perm hd' hz) E f
  refine ⟨a, fun g => ?_⟩
  rw [hf, he, ha, Units.val_mul, Units.val_mul, hE, mul_smul_comm, smul_mul_assoc]
  rfl

end Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLFactor
