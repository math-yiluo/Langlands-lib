import Langlands.Endoscopy.Weighted.FacetFrobeniusDescent
import Langlands.Endoscopy.Weighted.FacetLiftGradeProof
import Langlands.Endoscopy.Weighted.FacetWeightImageProof
import Langlands.Endoscopy.Weighted.TameFrobenius

/-! # Frobenius-fixed inertia-graded coordinates lie in the common grade: proof -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.LocalGalois.Separable Langlands.Ngo.Counting
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B}

local notation "K" => SeparableClosure F

attribute [local instance] rootsFinite

/-- The reduction of an element at a given depth is unique. -/
theorem HasLead.unique {r : ℚ} {x : B.tameField} {y y' : AlgebraicClosure k}
    (h : HasLead P r x y) (h' : HasLead P r x y') : y = y' :=
  (h.reduce_eq h'.fst).symm.trans (h'.reduce_eq h'.fst)

/-- Geometric vectors with tame coordinates determine their coordinates. -/
theorem Chart.tameVector_injective (C : Chart R P) : Function.Injective C.tameVector := by
  intro w w' h
  have h' : (B.geometricPoint w.1, fun a => (w.2 a).val) =
      (B.geometricPoint w'.1, fun a => (w'.2 a).val) :=
    C.expand.injective (by rwa [Chart.tameVector_apply, Chart.tameVector_apply] at h)
  rw [Prod.mk.injEq] at h'
  refine Prod.ext (LinearMap.ext fun χ => Subtype.val_injective ?_)
    (funext fun a => Subtype.val_injective ?_)
  · exact LinearMap.congr_fun h'.1 χ
  · exact congrFun h'.2 a

namespace FrobeniusGrade

/-- The descent equations of `Transport.grade` for a single tame operator `τ`. -/
def Fixes (t : Transport R k) (v : ToralPoint D ℚ) (d : ℚ) (τ : TameOperator k)
    (z : Residues R k) : Prop :=
  (∀ χ : D.X, z.1 (t.weight τ χ) = τ.onGrade d (z.1 χ)) ∧
    ∀ a : R, z.2 (t.index τ a) =
      (t.residue τ a : AlgebraicClosure k) * τ.onGrade (rootDepth v d a) (z.2 a)

/-- Every element of the inertia-fixed grade has tame coordinates leading with it. -/
theorem exists_leads {t : Transport R k} {v : ToralPoint D ℚ} {d : ℚ} {z : Residues R k}
    (hz : z ∈ t.geometricGrade v d) : ∃ w, Leads P v d z 1 w := by
  obtain ⟨hz₁, hz₂, -, -⟩ := hz
  obtain ⟨w₁, hw₁⟩ := exists_toral_lift (P := P) d z.1 hz₁
  choose w₂ hw₂ using fun a : R => HasLead.exists_lift (P := P) (rootDepth v d a) (z.2 a) (hz₂ a)
  refine ⟨(w₁, w₂), fun χ => ?_, fun a => ?_⟩
  · rw [one_mul]
    exact hw₁ χ
  · rw [one_mul]
    exact hw₂ a

/-- A Galois element realizing `τ` moves a geometric vector whose tame coordinates lead
with `z` to one whose coordinates at `t.weight τ χ` and `t.index τ a` lead with the
right-hand sides of the descent equations of `τ`. -/
theorem transport_leads {C : Chart R P} {t : Transport R k} (hC : C.Realizes t)
    {v : ToralPoint D ℚ} {d : ℚ} (hv : t.Position v) {z : Residues R k}
    {g : Gal(K/F)} {τ : TameOperator k} (hR : τ.RealizedBy B g)
    {w : ToralPoint D B.tameField × (R → B.tameField)} (hw : Leads P v d z 1 w) :
    ∃ w', g • C.tameVector w = C.tameVector w' ∧
      (∀ χ, HasLead P d (w'.1 (t.weight τ χ)) (τ.onGrade d (z.1 χ))) ∧
      ∀ a, HasLead P (rootDepth v d (t.index τ a)) (w'.2 (t.index τ a))
        ((t.residue τ a : AlgebraicClosure k) * τ.onGrade (rootDepth v d a) (z.2 a)) := by
  obtain ⟨σ, hτ, hσ⟩ := hR
  have hR : τ.RealizedBy B g := ⟨σ, hτ, hσ⟩
  choose m hm₁ hm₂ using hC.multiplier τ g hR
  let e := t.index τ
  let w' : ToralPoint D B.tameField × (R → B.tameField) :=
    ((σ.toAlgHom.toLinearMap.restrictScalars ℤ).comp (w.1.comp (t.weight τ).symm.toLinearMap),
      fun b => σ (w.2 (e.symm b)) * (m (e.symm b)).val)
  have h₁ : g • C.expand (B.geometricPoint w.1, 0) = C.expand (B.geometricPoint w'.1, 0) := by
    rw [hC.tangent τ g hR]
    congr 2
    ext χ
    simp only [changePoint_apply, galoisValues_apply, geometricPoint_apply, hσ]
    rfl
  have h₂ : g • C.expand (0, fun a => (w.2 a).val) = C.expand (0, fun b => (w'.2 b).val) := by
    rw [C.expand_zero_left, C.expand_zero_left, coefficient_smul_sum]
    conv_rhs => rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [w', e]
    rw [Equiv.symm_apply_apply, coefficient_smul_smul, hm₂ a, smul_smul, MulMemClass.coe_mul,
      ← hσ]
  refine ⟨w', ?_, fun χ => ?_, fun a => ?_⟩
  · rw [Chart.tameVector_apply, Chart.tameVector_apply, C.expand_split, coefficient_smul_add, h₁,
      h₂, ← C.expand_split]
  · have h := (hw.1 χ).map hτ
    rw [one_mul] at h
    have e₁ : w'.1 (t.weight τ χ) = σ (w.1 χ) := by
      change σ (w.1 ((t.weight τ).symm (t.weight τ χ))) = _
      rw [LinearEquiv.symm_apply_apply]
    rw [e₁]
    exact h
  · have hm : HasLead P (t.shift τ a) (m a).val (t.residue τ a) := ⟨(m a).property, hm₁ a⟩
    have hd : rootDepth v d a + t.shift τ a = rootDepth v d (e a) := by
      unfold rootDepth
      have := hv τ a
      linarith
    have h := (((hw.2 a).map hτ).mul hm).congr_depth hd
    have e₂ : w'.2 (e a) = σ (w.2 a) * (m a).val := by
      change σ (w.2 (e.symm (e a))) * (m (e.symm (e a))).val = _
      rw [Equiv.symm_apply_apply]
    change HasLead P (rootDepth v d (e a)) (w'.2 (e a)) _
    rw [e₂]
    convert h using 1
    rw [one_mul]
    exact mul_comm _ _

/-- If a Galois element realizing `τ` carries a geometric vector whose tame coordinates
lead with `z` to another such vector, then `z` satisfies the descent equations of `τ`. -/
theorem fixes_of_smul {C : Chart R P} {t : Transport R k} (hC : C.Realizes t)
    {v : ToralPoint D ℚ} {d : ℚ} (hv : t.Position v) {z : Residues R k}
    {g : Gal(K/F)} {τ : TameOperator k} (hR : τ.RealizedBy B g)
    {w w' : ToralPoint D B.tameField × (R → B.tameField)} (hw : Leads P v d z 1 w)
    (hw' : Leads P v d z 1 w') (h : g • C.tameVector w = C.tameVector w') :
    Fixes t v d τ z := by
  obtain ⟨w'', hw'', h₁, h₂⟩ := transport_leads hC hv hR hw
  have he : w' = w'' := C.tameVector_injective (h.symm.trans hw'')
  rw [← he] at h₁ h₂
  refine ⟨fun χ => ?_, fun a => ?_⟩
  · have e := (hw'.1 (t.weight τ χ)).unique (h₁ χ)
    rw [one_mul] at e
    exact e
  · have e := (hw'.2 (t.index τ a)).unique (h₂ a)
    rw [one_mul] at e
    exact e

/-- If `z` satisfies the descent equations of `τ`, a Galois element realizing `τ` carries
every geometric vector whose tame coordinates lead with `z` to another such vector. -/
theorem exists_smul_of_fixes {C : Chart R P} {t : Transport R k} (hC : C.Realizes t)
    {v : ToralPoint D ℚ} {d : ℚ} (hv : t.Position v) {z : Residues R k}
    {g : Gal(K/F)} {τ : TameOperator k} (hR : τ.RealizedBy B g) (hz : Fixes t v d τ z)
    {w : ToralPoint D B.tameField × (R → B.tameField)} (hw : Leads P v d z 1 w) :
    ∃ w', Leads P v d z 1 w' ∧ g • C.tameVector w = C.tameVector w' := by
  obtain ⟨w', hw', h₁, h₂⟩ := transport_leads hC hv hR hw
  refine ⟨w', ⟨fun χ => ?_, fun b => ?_⟩, hw'⟩
  · obtain ⟨χ', rfl⟩ := (t.weight τ).surjective χ
    rw [one_mul, hz.1 χ']
    exact h₁ χ'
  · obtain ⟨a, rfl⟩ := (t.index τ).surjective b
    rw [one_mul, hz.2 a]
    exact h₂ a

/-- The Galois elements carrying every geometric vector whose tame coordinates lead with
`z` to another such vector. -/
def liftGroup {C : Chart R P} {t : Transport R k} (hC : C.Realizes t) {v : ToralPoint D ℚ}
    (hv : t.Position v) (d : ℚ) (z : Residues R k) : Subgroup Gal(K/F) where
  carrier := {g | ∀ w, Leads P v d z 1 w →
    ∃ w', Leads P v d z 1 w' ∧ g • C.tameVector w = C.tameVector w'}
  one_mem' := fun w hw => ⟨w, hw, one_smul _ _⟩
  mul_mem' := by
    intro g h hg hh w hw
    obtain ⟨w₁, hw₁, e₁⟩ := hh w hw
    obtain ⟨w₂, hw₂, e₂⟩ := hg w₁ hw₁
    exact ⟨w₂, hw₂, by rw [mul_smul, e₁, e₂]⟩
  inv_mem' := by
    intro g hg w hw
    obtain ⟨τ, hτ⟩ := WeightImage.exists_realizedBy B g⁻¹
    obtain ⟨w₁, hw₁, e₁⟩ := hg w hw
    have hfix : Fixes t v d τ z := fixes_of_smul hC hv hτ hw₁ hw (by rw [← e₁, inv_smul_smul])
    exact exists_smul_of_fixes hC hv hτ hfix hw

/-- A Galois element realizing a tame operator whose descent equations `z` satisfies lies in
`liftGroup`. -/
theorem mem_liftGroup_of_fixes {C : Chart R P} {t : Transport R k} (hC : C.Realizes t)
    {v : ToralPoint D ℚ} {d : ℚ} (hv : t.Position v) {z : Residues R k}
    {g : Gal(K/F)} {τ : TameOperator k} (hR : τ.RealizedBy B g) (hz : Fixes t v d τ z) :
    g ∈ liftGroup hC hv d z :=
  fun _ hw => exists_smul_of_fixes hC hv hR hz hw

end FrobeniusGrade

open FrobeniusGrade in
/-- For a transport realized by a chart at a position, coordinates satisfying the descent
equations of the inertia and fixed by the Frobenius operator lie in the common grade. -/
theorem frobeniusGradeStatement : FrobeniusGradeStatement.{i,x,y,r,u} := by
  intro D R k _ _ F _ _ _ _ A B P C t v hC hv d z hz hFrob
  obtain ⟨w₀, hw₀⟩ := exists_leads (P := P) hz
  obtain ⟨hz₁, hz₂, hz₃, hz₄⟩ := hz
  let S := liftGroup hC hv d z
  have hmem : ∀ g : Gal(SeparableClosure F/F),
      (∃ w', Leads P v d z 1 w' ∧ g • C.tameVector w₀ = C.tameVector w') → g ∈ S := by
    rintro g ⟨w', hw', e⟩
    obtain ⟨τ, hτ⟩ := WeightImage.exists_realizedBy B g
    exact mem_liftGroup_of_fixes hC hv hτ (fixes_of_smul hC hv hτ hw₀ hw' e)
  have hSo : IsOpen (S : Set Gal(SeparableClosure F/F)) :=
    Subgroup.isOpen_mono (fun g hg => hmem g ⟨w₀, hw₀, MulAction.mem_stabilizer_iff.mp hg⟩)
      (isOpen_stabilizer C.G (C.tameVector w₀))
  have hI : ∀ g : Gal(SeparableClosure F/F), B.residueAut g = 1 → g ∈ S := by
    intro g hg
    obtain ⟨τ, σ, hσ, hgσ⟩ := WeightImage.exists_realizedBy B g
    have hγ : τ.gamma = 1 := by
      rw [← ((B.realizes_iff τ σ g (fun x => (hgσ x).symm)).mp hσ).1, hg]
    exact mem_liftGroup_of_fixes hC hv ⟨σ, hσ, hgσ⟩ ⟨hz₃ τ hγ, hz₄ τ hγ⟩
  obtain ⟨Fr, hFr⟩ := WeightImage.exists_realizer B (frobeniusOperator k)
  have hFrS : Fr ∈ S := by
    refine mem_liftGroup_of_fixes hC hv hFr ⟨fun χ => ?_, fun a => ?_⟩
    · have e := LinearMap.congr_fun (congrArg Prod.fst hFrob) (t.weight (frobeniusOperator k) χ)
      rw [← e]
      change (frobeniusOperator k).gamma (z.1 ((t.weight (frobeniusOperator k)).symm
          (t.weight (frobeniusOperator k) χ))) =
        (frobeniusOperator k).multiplier d * (frobeniusOperator k).gamma (z.1 χ)
      rw [LinearEquiv.symm_apply_apply, TameOperator.multiplier_eq_one_of_zeta _ rfl, one_mul]
    · have e := congrFun (congrArg Prod.snd hFrob) (t.index (frobeniusOperator k) a)
      rw [← e]
      change (t.residue (frobeniusOperator k) ((t.index (frobeniusOperator k)).symm
          (t.index (frobeniusOperator k) a)) : AlgebraicClosure k) *
          (frobeniusOperator k).gamma (z.2 ((t.index (frobeniusOperator k)).symm
            (t.index (frobeniusOperator k) a))) =
        (t.residue (frobeniusOperator k) a : AlgebraicClosure k) *
          ((frobeniusOperator k).multiplier (rootDepth v d a) *
            (frobeniusOperator k).gamma (z.2 a))
      rw [Equiv.symm_apply_apply, TameOperator.multiplier_eq_one_of_zeta _ rfl, one_mul]
  have hFrL : IsFrobeniusLift (separableInertia F) Fr := by
    obtain ⟨σ, hσ, hgσ⟩ := hFr
    have h₁ := ((B.realizes_iff _ σ Fr (fun x => (hgσ x).symm)).mp hσ).1
    exact isFrobeniusLift_of_arithmetic F Fr ((B.residueAut_eq_arithmetic_iff_absolute Fr).mp h₁)
  have hsub : {h : Gal(SeparableClosure F/F) | ∃ (n : ℕ) (i : separableInertia F), h = Fr ^ n * i.val} ⊆
      (S : Set Gal(SeparableClosure F/F)) := by
    rintro _ ⟨n, i, rfl⟩
    exact S.mul_mem (S.pow_mem hFrS n) (hI i.val ((B.residueAut_eq_one_iff i.val).mpr i.property))
  have hSc : IsClosed (S : Set Gal(SeparableClosure F/F)) := Subgroup.isClosed_of_isOpen S hSo
  have hall : ∀ g : Gal(SeparableClosure F/F), g ∈ S := by
    intro g
    have h := (hFrL.1.mono hsub).closure_eq
    rw [hSc.closure_eq] at h
    rw [← SetLike.mem_coe, h]
    exact Set.mem_univ g
  refine ⟨hz₁, hz₂, fun τ χ => ?_, fun τ a => ?_⟩
  · obtain ⟨g, hg⟩ := WeightImage.exists_realizer B τ
    obtain ⟨w', hw', e⟩ := hall g w₀ hw₀
    exact (fixes_of_smul hC hv hg hw₀ hw' e).1 χ
  · obtain ⟨g, hg⟩ := WeightImage.exists_realizer B τ
    obtain ⟨w', hw', e⟩ := hall g w₀ hw₀
    exact (fixes_of_smul hC hv hg hw₀ hw' e).2 a

end Langlands.Endoscopy.Weighted.Facet
