import Langlands.Endoscopy.Weighted.TameOperator
import Langlands.Endoscopy.Weighted.TameRootStage
import Langlands.Galois.Local.SpectralProof
import Mathlib.FieldTheory.Galois.Profinite

/-! # Tame Galois action in residue and uniformizer coordinates: proof -/

noncomputable section

namespace Langlands.Endoscopy.Weighted

open IsLocalRing Polynomial
open Langlands.LocalField Langlands.LocalGalois Langlands.LocalGalois.Separable Henniart.Laumon
open scoped ValuativeRel IntermediateField

universe u v

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1000000

section Unramified

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "Ω" => SeparableClosure F
local notation "U" => inertiaFixedField F
local notation "O" => fixedFieldIntegers F

/-- Two unramified integers with the same image in the separable closure are equal. -/
theorem fixedFieldIntegers_ext {x y : O} (h : ((x : U) : Ω) = ((y : U) : Ω)) : x = y :=
  Subtype.ext (Subtype.ext h)

/-- A root of unity of the maximal unramified extension is an unramified integer. -/
theorem mem_fixedFieldIntegers_of_pow_eq_one {x : U} {n : ℕ} (hn : n ≠ 0) (hx : x ^ n = 1) :
    x ∈ O := by
  have h : ((x : Ω)) ^ n = 1 := by
    rw [← IntermediateField.coe_pow, hx, IntermediateField.coe_one]
  exact mem_integers_of_pow_eq_one F hn h

/-- An automorphism of the separable closure maps unramified integers to unramified
integers. -/
def unramifiedIntegerMap (g : Gal(Ω/F)) (x : O) : O :=
  ⟨g.restrictNormal U x, by
    have h : ((g.restrictNormal U (x : U) : U) : Ω) = g ((x : U) : Ω) :=
      AlgEquiv.restrictNormal_apply U g x
    change fixedFieldValuation F _ ≤ 1
    rw [fixedFieldValuation_apply, h,
      Langlands.Geometry.Building.Kottwitz.CompositumUniformizer.sepClosureValuation_map]
    exact x.2⟩

/-- The image of an unramified integer under `unramifiedIntegerMap g` is its image under `g`. -/
theorem coe_unramifiedIntegerMap (g : Gal(Ω/F)) (x : O) :
    ((unramifiedIntegerMap g x : U) : Ω) = g ((x : U) : Ω) :=
  AlgEquiv.restrictNormal_apply U g x

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The set of automorphisms sending `x` to `y` is closed in the Krull topology. -/
theorem isClosed_setOf_apply_eq (x y : Ω) : IsClosed {g : Gal(Ω/F) | g x = y} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro g hg
  refine ⟨(fun h => g⁻¹ * h) ⁻¹' (MulAction.stabilizer Gal(Ω/F) x : Set Gal(Ω/F)), ?_,
    ((stabilizer_isOpen_of_isIntegral x).preimage (continuous_const.mul continuous_id)), ?_⟩
  · intro h hh hhy
    apply hg
    have h₁ : (g⁻¹ * h) • x = x := hh
    rw [AlgEquiv.smul_def, AlgEquiv.mul_apply] at h₁
    have h₂ := congrArg g h₁
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at h₂
    exact h₂.symm.trans hhy
  · change (g⁻¹ * g) • x = x
    rw [inv_mul_cancel, one_smul]

end Unramified

section Frame

variable {k : Type v} [Field k] [Finite k] {F : Type u} [Field F]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F}

local notation "Ω" => SeparableClosure F
local notation "U" => inertiaFixedField F
local notation "O" => fixedFieldIntegers F

/-- The tame field is contained in an intermediate field exactly when the maximal
unramified extension and all chosen roots are. -/
theorem TameFrame.tameField_le_iff (B : TameFrame A) (E : IntermediateField F Ω) :
    B.tameField ≤ E ↔ U ≤ E ∧ ∀ e, B.root e ∈ E := by
  unfold TameFrame.tameField
  rw [sup_le_iff, IntermediateField.adjoin_le_iff]
  exact and_congr Iff.rfl Set.range_subset_iff

/-- An automorphism fixes the tame field exactly when it fixes the maximal unramified
extension and all chosen roots. -/
theorem TameFrame.mem_fixingSubgroup_tameField (B : TameFrame A) (g : Gal(Ω/F)) :
    g ∈ B.tameField.fixingSubgroup ↔
      g ∈ (inertiaFixedField F).fixingSubgroup ∧ ∀ e, g (B.root e) = B.root e := by
  unfold TameFrame.tameField
  rw [IntermediateField.fixingSubgroup_sup, Subgroup.mem_inf]
  refine and_congr Iff.rfl ?_
  have h := IntermediateField.forall_mem_adjoin_smul_eq_self_iff (F := F)
    (S := Set.range B.root) g
  simp only [AlgEquiv.smul_def, Set.forall_mem_range] at h
  rw [← h]
  exact mem_fixingSubgroup_iff Gal(Ω/F)

/-- The ratio `g(ϖ_e) / ϖ_e` is an `e`-th root of unity. -/
theorem TameFrame.galRootRatio_pow_eq_one (B : TameFrame A) (g : Gal(Ω/F))
    (e : TameIndex (ringChar k)) :
    (g (B.root e) / B.root e) ^ e.val = 1 := by
  rw [div_pow, ← map_pow, B.root_pow, AlgEquiv.commutes,
    div_self ((_root_.map_ne_zero _).mpr A.baseUniformizer_ne_zero)]

/-- The ratio `g(ϖ_e) / ϖ_e` as an unramified integer. -/
def TameFrame.galRootRatio (B : TameFrame A) (g : Gal(Ω/F)) (e : TameIndex (ringChar k)) : O :=
  ⟨⟨g (B.root e) / B.root e,
    mem_inertiaFixedField_of_pow_eq_one (A.isUnit_natCast e.prop.2)
      (B.galRootRatio_pow_eq_one g e)⟩,
    mem_fixedFieldIntegers_of_pow_eq_one e.prop.1.ne' (Subtype.ext (by
      rw [IntermediateField.coe_pow, IntermediateField.coe_one]
      exact B.galRootRatio_pow_eq_one g e))⟩

/-- The ratio `B.galRootRatio g e`, viewed in the separable closure. -/
theorem TameFrame.coe_galRootRatio (B : TameFrame A) (g : Gal(Ω/F)) (e : TameIndex (ringChar k)) :
    ((B.galRootRatio g e : U) : Ω) = g (B.root e) / B.root e := rfl

/-- An automorphism `g` multiplies the root `ϖ_e` by the ratio `B.galRootRatio g e`. -/
theorem TameFrame.apply_root_eq_mul (B : TameFrame A) (g : Gal(Ω/F)) (e : TameIndex (ringChar k)) :
    g (B.root e) = ((B.galRootRatio g e : U) : Ω) * B.root e := by
  rw [B.coe_galRootRatio, div_mul_cancel₀ _ (B.tameRoot_ne_zero e)]

/-- The ratio `B.galRootRatio g e` is an `e`-th root of unity among the unramified integers. -/
theorem TameFrame.galRootRatio_pow (B : TameFrame A) (g : Gal(Ω/F)) (e : TameIndex (ringChar k)) :
    B.galRootRatio g e ^ e.val = 1 :=
  fixedFieldIntegers_ext (by
    rw [SubmonoidClass.coe_pow, IntermediateField.coe_pow, B.coe_galRootRatio]
    exact B.galRootRatio_pow_eq_one g e)

/-- The ratio is determined by any unramified integer `u` with `g(ϖ_e) = u ϖ_e`. -/
theorem TameFrame.galRootRatio_eq_of_apply_root (B : TameFrame A) (g : Gal(Ω/F))
    (e : TameIndex (ringChar k)) {u : O} (h : g (B.root e) = ((u : U) : Ω) * B.root e) :
    B.galRootRatio g e = u :=
  fixedFieldIntegers_ext
    (mul_right_cancel₀ (B.tameRoot_ne_zero e) ((B.apply_root_eq_mul g e).symm.trans h))

/-- Compatibility of the ratios with the chosen roots. -/
theorem TameFrame.galRootRatio_pow_div (B : TameFrame A) (g : Gal(Ω/F))
    {e m : TameIndex (ringChar k)} (h : e.val ∣ m.val) :
    B.galRootRatio g m ^ (m.val / e.val) = B.galRootRatio g e := by
  symm
  apply B.galRootRatio_eq_of_apply_root
  rw [← B.compatible e m h, map_pow, B.apply_root_eq_mul g m, mul_pow, SubmonoidClass.coe_pow,
    IntermediateField.coe_pow]

/-- Every automorphism of the separable closure preserves the tame field, which is
therefore normal over `F`. -/
theorem TameFrame.normal_tameField (B : TameFrame A) : Normal F B.tameField := by
  rw [IntermediateField.normal_iff_forall_map_le']
  intro g
  rw [IntermediateField.map_le_iff_le_comap]
  refine (B.tameField_le_iff _).mpr ⟨fun x hx => ?_, fun e => ?_⟩
  · change g x ∈ B.tameField
    have h : g x ∈ U := by
      have h₁ := AlgEquiv.restrictNormal_apply U g ⟨x, hx⟩
      rw [← h₁]
      exact SetLike.coe_mem _
    exact (le_sup_left : U ≤ B.tameField) h
  · change g (B.root e) ∈ B.tameField
    rw [B.apply_root_eq_mul g e]
    exact mul_mem ((le_sup_left : U ≤ B.tameField) (B.galRootRatio g e : U).2)
      (B.root_mem_tameField e)

end Frame

section Residue

variable {k : Type v} [Field k] [Finite k] {F : Type u} [Field F]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F}

local notation "Ω" => SeparableClosure F
local notation "U" => inertiaFixedField F
local notation "O" => fixedFieldIntegers F

private local instance tameOpNormedField : NontriviallyNormedField F := localNormedField F
private local instance tameOpUltrametric : IsUltrametricDist F := localNormedField_ultrametric F
private local instance tameOpComplete : CompleteSpace F := localNormedField_complete F
private local instance tameOpResidueFinite : Finite (ResidueField (baseIntegers F)) :=
  localResidue_finite F

variable (F) in
/-- The residue field of the maximal unramified extension is the full residue field of the
separable closure. -/
theorem fixedFieldResidueInclusion_bijective :
    Function.Bijective (fixedFieldResidueInclusion F) := by
  have : IsAlgClosed (ResidueField O) := (fixedFieldResidueIsAlgClosure F).isAlgClosed
  apply IsAlgClosed.ringHom_bijective_of_isIntegral
  have h : (fixedFieldResidueInclusion F).comp
      ((residueToFixedField F).comp (localResidueEquiv F).toRingHom) =
      algebraMap (ResidueField (baseIntegers F)) (ResidueField (extensionIntegers F Ω)) := by
    ext x
    obtain ⟨x, rfl⟩ := residue_surjective x
    rfl
  intro y
  have hy : IsIntegral (ResidueField (baseIntegers F))
      (show ResidueField (extensionIntegers F Ω) from y) := by
    have := (SepClosed.residue_isAlgClosure F Ω).isAlgebraic
    exact Algebra.IsIntegral.isIntegral _
  apply RingHom.isIntegralElem.of_comp
    ((residueToFixedField F).comp (localResidueEquiv F).toRingHom)
  rw [h]
  exact hy

variable (F) in
/-- The residue field of the unramified integers, identified with that of the separable
closure. -/
def fixedFieldResidueEquiv : ResidueField O ≃+* ResidueField (extensionIntegers F Ω) :=
  RingEquiv.ofBijective
    (fixedFieldResidueInclusion F : ResidueField O →+* ResidueField (extensionIntegers F Ω))
    (fixedFieldResidueInclusion_bijective F)

/-- The residue coordinates of the frame on the residue field of the separable closure. -/
def TameFrame.extensionIntegersResidue (B : TameFrame A) :
    ResidueField (extensionIntegers F Ω) ≃+* AlgebraicClosure k :=
  (fixedFieldResidueEquiv F).symm.trans B.residue

/-- The residue coordinates of the base frame on the spectral residue field. -/
def FieldFrame.baseIntegersResidue (A : FieldFrame k F) : ResidueField (baseIntegers F) ≃+* k :=
  (localResidueEquiv F).trans A.residue

/-- The residue coordinates of the frame extend those of the base frame. -/
theorem TameFrame.extensionIntegersResidue_algebraMap (B : TameFrame A)
    (x : ResidueField (baseIntegers F)) :
    B.extensionIntegersResidue (algebraMap _ (ResidueField (extensionIntegers F Ω)) x) =
      algebraMap k (AlgebraicClosure k) (A.baseIntegersResidue x) := by
  have h : algebraMap (ResidueField (baseIntegers F)) (ResidueField (extensionIntegers F Ω)) x =
      fixedFieldResidueEquiv F (residueToFixedField F (localResidueEquiv F x)) := by
    obtain ⟨x, rfl⟩ := residue_surjective x
    rfl
  rw [TameFrame.extensionIntegersResidue, RingEquiv.trans_apply, h, RingEquiv.symm_apply_apply,
    B.residue_base]
  rfl

/-- Galois groups of residue fields, in the coordinates of the frame. -/
def TameFrame.residueGalEquiv (B : TameFrame A) :
    Gal(ResidueField (extensionIntegers F Ω)/ResidueField (baseIntegers F)) ≃*
      Gal(AlgebraicClosure k/k) :=
  semilinearAutCongr A.baseIntegersResidue B.extensionIntegersResidue
    B.extensionIntegersResidue_algebraMap

/-- The action on residue fields, in the coordinates of the frame. -/
def TameFrame.residueAut (B : TameFrame A) : Gal(Ω/F) →* Gal(AlgebraicClosure k/k) :=
  B.residueGalEquiv.toMonoidHom.comp (residueHom F Ω)

/-- The residue action computed on an unramified integer and its image. -/
theorem TameFrame.residueAut_apply (B : TameFrame A) (g : Gal(Ω/F)) {x y : O}
    (h : ((y : U) : Ω) = g ((x : U) : Ω)) :
    B.residueAut g (B.residue (IsLocalRing.residue O x)) =
      B.residue (IsLocalRing.residue O y) := by
  have h₁ : B.extensionIntegersResidue.symm (B.residue (IsLocalRing.residue O x)) =
      IsLocalRing.residue (extensionIntegers F Ω) (fixedFieldIntegerInclusion F x) := by
    rw [TameFrame.extensionIntegersResidue, RingEquiv.symm_trans_apply, RingEquiv.symm_symm,
      RingEquiv.symm_apply_apply]
    rfl
  have h₂ : integerAut F Ω g (fixedFieldIntegerInclusion F x) = fixedFieldIntegerInclusion F y :=
    Subtype.ext h.symm
  change B.extensionIntegersResidue (residueHom F Ω g
    (B.extensionIntegersResidue.symm (B.residue (IsLocalRing.residue O x)))) = _
  rw [h₁]
  change B.extensionIntegersResidue (IsLocalRing.residue (extensionIntegers F Ω)
    (integerAut F Ω g (fixedFieldIntegerInclusion F x))) = _
  rw [h₂]
  change B.residue ((fixedFieldResidueEquiv F).symm
    (fixedFieldResidueEquiv F (IsLocalRing.residue O y))) = _
  rw [RingEquiv.symm_apply_apply]

/-- The residue action of `g` is trivial exactly when `g` lies in the inertia subgroup. -/
theorem TameFrame.residueAut_eq_one_iff (B : TameFrame A) (g : Gal(Ω/F)) :
    B.residueAut g = 1 ↔ g ∈ separableInertia F := by
  rw [separableInertia_eq_ker, MonoidHom.mem_ker]
  change B.residueGalEquiv (residueHom F Ω g) = 1 ↔ residueHom F Ω g = 1
  exact MulEquiv.map_eq_one_iff _

/-- Every automorphism of `k̄` over `k` is the residue action of an automorphism of the
separable closure. -/
theorem TameFrame.residueAut_surjective (B : TameFrame A) :
    Function.Surjective B.residueAut := by
  intro γ
  obtain ⟨ρ, rfl⟩ := B.residueGalEquiv.surjective γ
  obtain ⟨g, rfl⟩ := residueHom_surjective F Ω ρ
  exact ⟨g, rfl⟩

end Residue

section TameRootsHelpers

variable {L : Type*} [Field L] {p : ℕ}

/-- The `e`-th component of a compatible family of roots of unity is an `e`-th root of unity. -/
theorem tameRoots_component_pow (ζ : TameRoots L p) (e : TameIndex p) :
    ζ.component e ^ e.val = 1 := by
  have h := (Subtype.property (p := fun x => x ∈ tameRootsSubgroup L p) ζ).1 e
  rw [TameRoots.component, ← Units.val_pow_eq_pow_val, h, Units.val_one]

/-- The components of a compatible family of roots of unity are compatible under powers. -/
theorem tameRoots_component_pow_div (ζ : TameRoots L p) {e m : TameIndex p}
    (h : e.val ∣ m.val) : ζ.component m ^ (m.val / e.val) = ζ.component e := by
  have h' := (Subtype.property (p := fun x => x ∈ tameRootsSubgroup L p) ζ).2 e m h
  rw [TameRoots.component, TameRoots.component, ← Units.val_pow_eq_pow_val, h']

/-- Compatible families of roots of unity with the same components are equal. -/
theorem tameRoots_ext {ζ ζ' : TameRoots L p} (h : ∀ e, ζ.component e = ζ'.component e) :
    ζ = ζ' :=
  Subtype.ext (p := fun x => x ∈ tameRootsSubgroup L p) (funext fun e => Units.ext (h e))

/-- A compatible family of roots of unity given by its components. -/
def mkTameRoots (z : TameIndex p → L) (hz : ∀ e, z e ^ e.val = 1)
    (hc : ∀ e m : TameIndex p, e.val ∣ m.val → z m ^ (m.val / e.val) = z e) : TameRoots L p :=
  (⟨fun e => Units.mk0 (z e) (fun h0 => by
      have h := hz e
      rw [h0, zero_pow e.2.1.ne'] at h
      exact zero_ne_one h),
    fun e => Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_mk0, hz e, Units.val_one]),
    fun e m h => Units.ext (by
      rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_mk0, hc e m h])⟩ :
    tameRootsSubgroup L p)

/-- The components of `mkTameRoots z hz hc` are the values of `z`. -/
theorem mkTameRoots_component (z : TameIndex p → L) (hz : ∀ e, z e ^ e.val = 1)
    (hc : ∀ e m : TameIndex p, e.val ∣ m.val → z m ^ (m.val / e.val) = z e) (e : TameIndex p) :
    (mkTameRoots z hz hc).component e = z e := rfl

end TameRootsHelpers

section Coordinates

variable {k : Type v} [Field k] [Finite k] {F : Type u} [Field F]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F}

local notation "Ω" => SeparableClosure F
local notation "U" => inertiaFixedField F
local notation "O" => fixedFieldIntegers F

/-- Two `e`-th roots of unity among the unramified integers with the same residue
coordinate are equal. -/
theorem TameFrame.eq_of_residue_eq (B : TameFrame A) {e : TameIndex (ringChar k)} {u w : O}
    (hu : u ^ e.val = 1) (hw : w ^ e.val = 1)
    (h : B.residue (IsLocalRing.residue O u) = B.residue (IsLocalRing.residue O w)) : u = w :=
  fixedFieldIntegers_eq_of_pow_eq_one_of_residue_eq (A.isUnit_natCast e.prop.2) hu hw
    (B.residue.injective h)

/-- Every `e`-th root of unity of the residue coordinates lifts to an `e`-th root of unity
among the unramified integers. -/
theorem TameFrame.exists_rootOfUnity_lift (B : TameFrame A) {e : TameIndex (ringChar k)}
    {z : AlgebraicClosure k} (hz : z ^ e.val = 1) :
    ∃ u : O, u ^ e.val = 1 ∧ B.residue (IsLocalRing.residue O u) = z := by
  obtain ⟨u, hu, hres⟩ := exists_pow_eq_one_residue_eq (A.isUnit_natCast e.prop.2)
    (z := B.residue.symm z) (by rw [← map_pow, hz, map_one])
  exact ⟨u, hu, by rw [hres, RingEquiv.apply_symm_apply]⟩

/-- The coordinate description of an automorphism of the tame field, read off from any
automorphism of the separable closure extending it. -/
theorem TameFrame.realizes_iff (B : TameFrame A) (τ : TameOperator k)
    (σ : Gal(B.tameField/F)) (g : Gal(Ω/F))
    (hg : ∀ x : B.tameField, ((σ x : B.tameField) : Ω) = g x) :
    τ.Realizes B σ ↔ B.residueAut g = τ.gamma ∧
      ∀ e, B.residue (IsLocalRing.residue O (B.galRootRatio g e)) = τ.zeta.component e := by
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨AlgEquiv.ext fun z => ?_, fun e => ?_⟩
    · obtain ⟨r, rfl⟩ := B.residue.surjective z
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
      obtain ⟨y, hy, hres⟩ := h₁ x
      rw [← hres]
      apply B.residueAut_apply g
      have h := congrArg (fun w : B.tameField => (w : Ω)) hy
      simp only [hg] at h
      exact h.symm
    · obtain ⟨u, hu, hres⟩ := h₂ e
      rw [← hres, B.galRootRatio_eq_of_apply_root g e (u := u)]
      have h := congrArg (fun w : B.tameField => (w : Ω)) hu
      simp only [hg] at h
      exact h
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun x => ⟨unramifiedIntegerMap g x, ?_, ?_⟩, fun e => ⟨B.galRootRatio g e, ?_, h₂ e⟩⟩
    · apply Subtype.ext
      rw [hg]
      exact (coe_unramifiedIntegerMap g x).symm
    · rw [← h₁]
      exact (B.residueAut_apply g (coe_unramifiedIntegerMap g x)).symm
    · apply Subtype.ext
      rw [hg]
      exact B.apply_root_eq_mul g e

/-- At most one automorphism of the tame field has given coordinates. -/
theorem TameFrame.realizes_unique (B : TameFrame A) (τ : TameOperator k)
    {σ₁ σ₂ : Gal(B.tameField/F)} (h₁ : τ.Realizes B σ₁) (h₂ : τ.Realizes B σ₂) : σ₁ = σ₂ := by
  have hg₁ : ∀ x : B.tameField, ((σ₁ x : B.tameField) : Ω) = σ₁.liftNormal Ω x :=
    fun x => (AlgEquiv.liftNormal_commutes σ₁ Ω x).symm
  have hg₂ : ∀ x : B.tameField, ((σ₂ x : B.tameField) : Ω) = σ₂.liftNormal Ω x :=
    fun x => (AlgEquiv.liftNormal_commutes σ₂ Ω x).symm
  rw [B.realizes_iff τ σ₁ _ hg₁] at h₁
  rw [B.realizes_iff τ σ₂ _ hg₂] at h₂
  set g₁ := σ₁.liftNormal Ω
  set g₂ := σ₂.liftNormal Ω
  have hI : g₂⁻¹ * g₁ ∈ B.tameField.fixingSubgroup := by
    rw [B.mem_fixingSubgroup_tameField]
    refine ⟨?_, fun e => ?_⟩
    · rw [fixingSubgroup_inertiaFixedField, ← B.residueAut_eq_one_iff, map_mul, map_inv,
        h₁.1, h₂.1, inv_mul_cancel]
    · have hr : B.galRootRatio g₁ e = B.galRootRatio g₂ e :=
        B.eq_of_residue_eq (B.galRootRatio_pow g₁ e) (B.galRootRatio_pow g₂ e)
          ((h₁.2 e).trans (h₂.2 e).symm)
      rw [AlgEquiv.mul_apply, B.apply_root_eq_mul g₁ e, hr, ← B.apply_root_eq_mul g₂ e,
        ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  refine AlgEquiv.ext fun x => Subtype.ext ?_
  have h := (mem_fixingSubgroup_iff Gal(Ω/F)).mp hI (x : Ω) x.2
  rw [AlgEquiv.smul_def, AlgEquiv.mul_apply] at h
  have h' := congrArg g₂ h
  rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at h'
  rw [hg₁, hg₂, h']

/-- Every pair of tame coordinates is realized by an automorphism of the tame field. -/
theorem TameFrame.exists_realizes (B : TameFrame A) (τ : TameOperator k) :
    ∃ σ : Gal(B.tameField/F), τ.Realizes B σ := by
  have hp : (ringChar k).Prime := CharP.char_is_prime k (ringChar k)
  have hlift : ∀ e : TameIndex (ringChar k), ∃ u : O, u ^ e.val = 1 ∧
      B.residue (IsLocalRing.residue O u) = τ.zeta.component e :=
    fun e => B.exists_rootOfUnity_lift (tameRoots_component_pow τ.zeta e)
  choose u hu hres using hlift
  obtain ⟨g₀, hg₀⟩ := B.residueAut_surjective τ.gamma
  let T : TameIndex (ringChar k) → Set Gal(Ω/F) := fun e =>
    {g | B.residueAut g = τ.gamma} ∩ {g | g (B.root e) = ((u e : U) : Ω) * B.root e}
  have hclosed₀ : IsClosed {g : Gal(Ω/F) | B.residueAut g = τ.gamma} := by
    have h : {g : Gal(Ω/F) | B.residueAut g = τ.gamma} =
        (fun g => g₀⁻¹ * g) ⁻¹' (separableInertia F : Set Gal(Ω/F)) := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe,
        ← B.residueAut_eq_one_iff, map_mul, map_inv, hg₀]
      rw [inv_mul_eq_one, eq_comm]
    rw [h]
    exact (separableInertia_isClosed F).preimage (continuous_const.mul continuous_id)
  have hclosed : ∀ e, IsClosed (T e) := fun e => hclosed₀.inter (isClosed_setOf_apply_eq _ _)
  have hsub : ∀ e m : TameIndex (ringChar k), e.val ∣ m.val → T m ⊆ T e := by
    rintro e m hem g ⟨hg₁, hg₂⟩
    refine ⟨hg₁, ?_⟩
    have hrm : B.galRootRatio g m = u m := B.galRootRatio_eq_of_apply_root g m hg₂
    have hre : B.galRootRatio g e = u e := by
      rw [← B.galRootRatio_pow_div g hem, hrm]
      apply B.eq_of_residue_eq (e := e)
      · rw [← pow_mul, Nat.div_mul_cancel hem, hu m]
      · exact hu e
      · rw [map_pow, map_pow, hres m, hres e, tameRoots_component_pow_div τ.zeta hem]
    show g (B.root e) = _
    rw [B.apply_root_eq_mul g e, hre]
  have hne : ∀ e, (T e).Nonempty := by
    intro e
    have hu' : ((u e : U) : Ω) ^ e.val = 1 := by
      have h := congrArg (fun w : O => ((w : U) : Ω)) (hu e)
      simpa using h
    have hc' : ((B.galRootRatio g₀ e : U) : Ω) ^ e.val = 1 := by
      rw [B.coe_galRootRatio]
      exact B.galRootRatio_pow_eq_one g₀ e
    have hc0 : ((B.galRootRatio g₀ e : U) : Ω) ≠ 0 := by
      intro h0
      rw [h0, zero_pow e.2.1.ne'] at hc'
      exact zero_ne_one hc'
    have hroot : aeval ((((u e : U) : Ω) / ((B.galRootRatio g₀ e : U) : Ω)) * B.root e)
        (minpoly U (B.root e)) = 0 := by
      rw [B.minpoly_root e, map_sub, map_pow, aeval_X, aeval_C, mul_pow, div_pow, hu', hc',
        div_one, one_mul, B.root_pow, ← IsScalarTower.algebraMap_apply, sub_self]
    obtain ⟨s, hs⟩ := minpoly.exists_algEquiv_of_root'
      (Algebra.IsAlgebraic.isAlgebraic (B.root e)) hroot
    let s' : Gal(Ω/F) := s.restrictScalars F
    have hs'I : s' ∈ separableInertia F := by
      rw [← fixingSubgroup_inertiaFixedField]
      exact (mem_fixingSubgroup_iff Gal(Ω/F)).mpr fun y hy => s.commutes ⟨y, hy⟩
    refine ⟨s' * g₀, ?_, ?_⟩
    · show B.residueAut (s' * g₀) = τ.gamma
      rw [map_mul, (B.residueAut_eq_one_iff s').mpr hs'I, one_mul, hg₀]
    · show (s' * g₀) (B.root e) = _
      rw [AlgEquiv.mul_apply, B.apply_root_eq_mul g₀ e, map_mul]
      have hsc : s' ((B.galRootRatio g₀ e : U) : Ω) = ((B.galRootRatio g₀ e : U) : Ω) :=
        s.commutes (B.galRootRatio g₀ e : U)
      have hsr : s' (B.root e) =
          (((u e : U) : Ω) / ((B.galRootRatio g₀ e : U) : Ω)) * B.root e := hs
      rw [hsc, hsr, ← mul_assoc, mul_div_cancel₀ _ hc0]
  have hdir : Directed (· ⊇ ·) T := by
    intro e e'
    let m : TameIndex (ringChar k) := ⟨e.val * e'.val, Nat.mul_pos e.2.1 e'.2.1,
      fun h => (hp.dvd_mul.mp h).elim e.2.2 e'.2.2⟩
    exact ⟨m, hsub e m (Dvd.intro _ rfl), hsub e' m (Dvd.intro_left _ rfl)⟩
  have : Nonempty (TameIndex (ringChar k)) :=
    ⟨⟨1, one_pos, fun h => hp.one_lt.ne' (Nat.dvd_one.mp h)⟩⟩
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed T hdir hne
    (fun e => (hclosed e).isCompact) hclosed
  rw [Set.mem_iInter] at hg
  have := B.normal_tameField
  refine ⟨g.restrictNormal B.tameField, (B.realizes_iff τ _ g
    (fun x => AlgEquiv.restrictNormal_apply _ g x)).mpr
      ⟨(hg (Classical.arbitrary _)).1, fun e => ?_⟩⟩
  rw [B.galRootRatio_eq_of_apply_root g e (hg e).2, hres e]

/-- Every automorphism of the tame field has exactly one pair of tame coordinates. -/
theorem TameFrame.existsUnique_operator (B : TameFrame A) (σ : Gal(B.tameField/F)) :
    ∃! τ : TameOperator k, τ.Realizes B σ := by
  set g := σ.liftNormal Ω
  have hg : ∀ x : B.tameField, ((σ x : B.tameField) : Ω) = g x :=
    fun x => (AlgEquiv.liftNormal_commutes σ Ω x).symm
  let z : TameIndex (ringChar k) → AlgebraicClosure k :=
    fun e => B.residue (IsLocalRing.residue O (B.galRootRatio g e))
  have hz : ∀ e, z e ^ e.val = 1 := fun e => by
    show B.residue (IsLocalRing.residue O (B.galRootRatio g e)) ^ e.val = 1
    rw [← map_pow, ← map_pow, B.galRootRatio_pow, map_one, map_one]
  have hc : ∀ e m : TameIndex (ringChar k), e.val ∣ m.val → z m ^ (m.val / e.val) = z e :=
    fun e m h => by
      show B.residue (IsLocalRing.residue O (B.galRootRatio g m)) ^ (m.val / e.val) =
        B.residue (IsLocalRing.residue O (B.galRootRatio g e))
      rw [← map_pow, ← map_pow, B.galRootRatio_pow_div g h]
  let τ : TameOperator k := ⟨B.residueAut g, mkTameRoots z hz hc⟩
  refine ⟨τ, (B.realizes_iff τ σ g hg).mpr ⟨rfl, fun e => rfl⟩, fun τ' hτ' => ?_⟩
  change τ'.Realizes B σ at hτ'
  rw [B.realizes_iff τ' σ g hg] at hτ'
  apply TameOperator.ext
  · exact hτ'.1.symm
  · exact tameRoots_ext fun e => (hτ'.2 e).symm

end Coordinates

/-- Normality of the tame field and the two directions of the correspondence between tame
coordinates and its automorphisms. -/
theorem tameOperatorStatement : TameOperatorStatement.{u, v} := by
  intro k _ _ F _ _ _ _ A B
  refine ⟨B.normal_tameField, fun τ => ?_, fun σ => B.existsUnique_operator σ⟩
  obtain ⟨σ, hσ⟩ := B.exists_realizes τ
  exact ⟨σ, hσ, fun σ' hσ' => B.realizes_unique τ hσ' hσ⟩

end Langlands.Endoscopy.Weighted
