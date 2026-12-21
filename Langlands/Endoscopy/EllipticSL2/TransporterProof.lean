import Langlands.Endoscopy.EllipticSL2.Transporter
import Langlands.Endoscopy.EllipticSL2.ConjugacyProof
import Langlands.Endoscopy.EllipticSL2.Scheme
import Langlands.Endoscopy.LocalDuality.NormBoundaryProof

/-! # The geometric transporter computes the quadratic norm boundary -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Matrix (GeneralLinearGroup SpecialLinearGroup)
open Matrix.SpecialLinearGroup (toGL)
open scoped CategoryTheory.MonObj MatrixGroups TensorProduct QuadraticAlgebra

namespace Langlands.Endoscopy.EllipticSL2

open GroupScheme LocalDuality TwistedConjugacy

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

section Comparison

variable {F : Type u} [Field F] (K : Type u) [Field K] [Algebra F K] (d : F)

local notation "A" => CommRingCat.of F
local notation "R" => CommAlgCat.of F K
local notation "W" => affinePoints (WeilGm.groupScheme A (Extension d)) R
local notation "U" => WeilGm.affineUnitsEquiv A (Extension d) R
local notation "D" => algebraMap F K d

/-- The matrix of multiplication by a geometric quadratic unit. -/
private def weilMatrix : W →* GL (Fin 2) K :=
  (Units.map (matrix D).toMonoidHom).comp
    (((U).trans (Units.mapEquiv (tensorCoordinates d K).toMulEquiv)).toMonoidHom)

private theorem weilMatrix_val (w : W) :
    (weilMatrix K d w).val = matrix D (tensorCoordinates d K (U w).val) := rfl

private theorem weilMatrix_injective : Function.Injective (weilMatrix K d) := by
  intro x y h
  apply (U).injective
  apply Units.ext
  apply (tensorCoordinates d K).injective
  exact matrix_injective D (congrArg Units.val h)

private theorem weilMatrix_det (w : W) :
    GeneralLinearGroup.det (weilMatrix K d w) =
      Langlands.Algebra.tensorNormUnits F (Extension d) K (U w) := by
  apply Units.ext
  exact (det_matrix _).trans (norm_tensorCoordinates d K (U w).val)

private theorem weilMatrix_eq_iff (w : W) (M : Matrix (Fin 2) (Fin 2) K) :
    (weilMatrix K d w).val = M ↔
      M 1 1 = M 0 0 ∧ M 1 0 = D * M 0 1 ∧ (U w).val =
        (1 : Extension d) ⊗ₜ[F] M 0 0 + (ω : Extension d) ⊗ₜ[F] M 0 1 := by
  rw [weilMatrix_val]
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, tensor_expand d K _⟩
  · rintro ⟨hs, hr, hu⟩
    rw [hu, tensorCoordinates_expand]
    ext i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact hs.symm | exact hr.symm

private theorem weilMatrix_smul (σ : K ≃ₐ[F] K) (w : W) :
    weilMatrix K d (σ • w) = GeneralLinearGroup.map σ.toRingEquiv.toRingHom (weilMatrix K d w) := by
  have he : (U (σ • w)).val =
      Algebra.TensorProduct.lTensor (S := Extension d) (Extension d) σ.toAlgHom (U w).val :=
    congrArg Units.val (WeilGm.affineUnitsEquiv_naturality A (Extension d)
      (CommAlgCat.ofHom σ.toAlgHom) w)
  have hc : tensorCoordinates d K (U (σ • w)).val =
      ⟨σ (tensorCoordinates d K (U w).val).re, σ (tensorCoordinates d K (U w).val).im⟩ := by
    rw [he]
    conv => lhs; rw [tensor_expand d K (U w).val]
    rw [map_add]
    simp only [Algebra.TensorProduct.lTensor, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, tensorCoordinates_expand, AlgEquiv.coe_toAlgHom]
  apply Units.ext
  change (weilMatrix K d (σ • w)).val = σ.toRingEquiv.toRingHom.mapMatrix (weilMatrix K d w).val
  rw [weilMatrix_val, weilMatrix_val, hc]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix_apply, σ.commutes]

private theorem map_toGL {B C : Type u} [Field B] [Field C] (f : B →+* C) (g : SL(2, B)) :
    GeneralLinearGroup.map f (toGL g) = toGL (SpecialLinearGroup.map f g) := Units.ext rfl

private theorem commutes_of_transporters {G : Type*} [Group G] {x y g h : G}
    (hg : g * x * g⁻¹ = y) (hh : h * x * h⁻¹ = y) : Commute (g⁻¹ * h) x := by
  rw [mul_inv_eq_iff_eq_mul] at hg hh
  unfold Commute SemiconjBy
  rw [mul_assoc, hh, inv_mul_eq_iff_eq_mul, ← mul_assoc, hg, mul_assoc, mul_inv_cancel_left]

/-- Comparing a rational and a geometric transporter gives a geometric quadratic unit. -/
private theorem transporter_quotient {z : Torus d} (hb : z.val.val.im ≠ 0)
    {δ : SL(2, F)} {g : GL (Fin 2) F} {h : SL(2, K)}
    (hg : g * toGL (embed d z) * g⁻¹ = toGL δ)
    (hh : h * SpecialLinearGroup.map (algebraMap F K) (embed d z) * h⁻¹ =
      SpecialLinearGroup.map (algebraMap F K) δ) :
    ∃ w : W, weilMatrix K d w = (GeneralLinearGroup.map (algebraMap F K) g)⁻¹ * toGL h := by
  have hg' := congrArg (GeneralLinearGroup.map (algebraMap F K)) hg
  rw [map_mul, map_mul, map_inv, map_toGL, map_toGL] at hg'
  have hh' := congrArg toGL hh
  rw [map_mul, map_mul, map_inv] at hh'
  have hc := commutes_of_transporters hg' hh'
  rw [← embed_map] at hc
  have hb' : IsUnit (mapTorus (algebraMap F K) d z).val.val.im :=
    (isUnit_iff_ne_zero.mpr hb).map (algebraMap F K)
  obtain ⟨v, hv, -⟩ := (commute_toGL_embed_iff _ hb' _).mp hc
  obtain ⟨w, rfl⟩ := ((U).trans (Units.mapEquiv (tensorCoordinates d K).toMulEquiv)).surjective v
  exact ⟨w, Units.ext hv⟩

private theorem transporter_norm {w : W} {g : GL (Fin 2) F} {h : SL(2, K)}
    (hw : weilMatrix K d w = (GeneralLinearGroup.map (algebraMap F K) g)⁻¹ * toGL h) :
    Langlands.Algebra.tensorNormUnits F (Extension d) K (U w) =
      Units.map (algebraMap F K).toMonoidHom (GeneralLinearGroup.det g)⁻¹ := by
  rw [← weilMatrix_det, hw, map_mul, map_inv, GeneralLinearGroup.map_det,
    SpecialLinearGroup.coeToGL_det, mul_one, map_inv]
  rfl

private theorem transporter_coboundary {w : W} {g : GL (Fin 2) F} {h : SL(2, K)}
    (hw : weilMatrix K d w = (GeneralLinearGroup.map (algebraMap F K) g)⁻¹ * toGL h)
    (σ : K ≃ₐ[F] K) :
    weilMatrix K d (w⁻¹ * σ • w) = toGL (h⁻¹ * SpecialLinearGroup.map σ.toRingEquiv.toRingHom h) := by
  have hfixed : GeneralLinearGroup.map σ.toRingEquiv.toRingHom
      (GeneralLinearGroup.map (algebraMap F K) g) = GeneralLinearGroup.map (algebraMap F K) g := by
    apply Units.ext
    ext i j
    exact σ.commutes (g.val i j)
  rw [map_mul, map_inv, weilMatrix_smul, hw, map_mul, map_inv, hfixed,
    map_toGL, map_mul, map_inv, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]

private theorem transporter_coordinates {w : W} {g : GL (Fin 2) F} {h : SL(2, K)}
    (hw : weilMatrix K d w = (GeneralLinearGroup.map (algebraMap F K) g)⁻¹ * toGL h)
    (σ : K ≃ₐ[F] K) (x : W) :
    x = w⁻¹ * σ • w ↔
      let M := (h⁻¹ * SpecialLinearGroup.map σ.toRingEquiv.toRingHom h).val
      M 1 1 = M 0 0 ∧ M 1 0 = D * M 0 1 ∧ (U x).val =
        (1 : Extension d) ⊗ₜ[F] M 0 0 + (ω : Extension d) ⊗ₜ[F] M 0 1 := by
  rw [← (weilMatrix_injective K d).eq_iff, transporter_coboundary K d hw,
    ← Units.val_injective.eq_iff]
  exact weilMatrix_eq_iff K d x _

private theorem inv_mod_norm (t : Fˣ) :
    (QuotientGroup.mk t⁻¹ : Fˣ ⧸ (Units.map (Algebra.norm F (S := Extension d))).range) =
      QuotientGroup.mk t := by
  rw [QuotientGroup.eq, inv_inv]
  refine ⟨Units.map (algebraMap F (Extension d)).toMonoidHom t, Units.ext ?_⟩
  change Algebra.norm F (algebraMap F (Extension d) t.val) = t.val * t.val
  rw [norm_eq]
  simp [QuadraticAlgebra.norm_def]

end Comparison

/-- The rational conjugacy label and the geometric transporter give the same norm class. -/
theorem transporter : TransporterStatement.{u} := by
  intro F K _ _ _ _ _ d _ z hb baseMatrix i fibre
  obtain ⟨_, orbit, ⟨label, hsurj, hlabel, hfibres⟩, _⟩ := conjugacy.{u, u} F d z hb
  let := (WeilGm.normOneCommGroupScheme (CommRingCat.of F) (Extension d)).comm
  obtain ⟨e, he, -⟩ := normBoundary F (Extension d) K
  let inv (δ : fibre) := e (label δ)
  have hdet (δ : fibre) (g : GL (Fin 2) F) (hg : g * toGL baseMatrix * g⁻¹ = toGL δ.val) :
      e (QuotientGroup.mk (GeneralLinearGroup.det g)⁻¹) = inv δ := by
    rw [inv_mod_norm, ← hlabel δ g hg]
  refine ⟨inv, e.surjective.comp hsurj, fun δ δ' => e.injective.eq_iff.trans (hfibres δ δ'),
    ?_, ?_⟩
  · intro δ h hh c
    obtain ⟨g, hg⟩ := (orbit δ.val).mp δ.property
    obtain ⟨w, hw⟩ := transporter_quotient K d hb hg hh
    have hn := transporter_norm K d hw
    have hc := transporter_coordinates K d hw
    rw [← hdet δ g hg]
    constructor
    · rintro ⟨a, ha, hclass, hcoords⟩
      exact ((he _ _).mpr ⟨w, hn, a, ha, hclass, fun σ => (hc σ _).mpr (hcoords σ)⟩).symm
    · rintro rfl
      obtain ⟨a, ha, ha'⟩ := NormBoundary.exists_cocycle F (Extension d) K _ w hn
      have heq : lcClass a ha = e (QuotientGroup.mk (GeneralLinearGroup.det g)⁻¹) :=
        ((he _ _).mpr ⟨w, hn, a, ha, rfl, ha'⟩).symm
      exact ⟨a, ha, congrArg Subtype.val heq, fun σ => (hc σ _).mp (ha' σ)⟩
  · intro δ g hg t
    exact ⟨(he _ _).mp (hdet δ g hg), (he _ _).mp (congrArg e (hlabel δ g hg).symm)⟩

end Langlands.Endoscopy.EllipticSL2
