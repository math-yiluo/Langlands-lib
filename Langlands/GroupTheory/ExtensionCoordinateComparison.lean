import Langlands.GroupTheory.ExtensionBaerSum
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.GroupExtension.Basic
import Mathlib.GroupTheory.NoncommPiCoprod

/-! # Comparison of central extensions over a finite product -/

noncomputable section

open scoped commutatorElement

namespace Langlands.GroupTheory.ExtensionCoordinateComparison

variable {A E₁ E₂ B : Type*} [CommGroup A] [Group E₁] [Group E₂] [Group B]
variable (S₁ : GroupExtension A E₁ B) (S₂ : GroupExtension A E₂ B)
variable (h₁ : S₁.inl.range ≤ Subgroup.center E₁) (h₂ : S₂.inl.range ≤ Subgroup.center E₂)

private def inverseKernel (S : GroupExtension A E₂ B) : GroupExtension A E₂ B where
  inl := S.inl.comp invMonoidHom
  rightHom := S.rightHom
  inl_injective := S.inl_injective.comp inv_injective
  range_inl_eq_ker_rightHom := by
    rw [← S.range_inl_eq_ker_rightHom]
    ext x
    exact ⟨fun ⟨a, ha⟩ => ⟨a⁻¹, ha⟩, fun ⟨a, ha⟩ => ⟨a⁻¹, by simpa using ha⟩⟩
  rightHom_surjective := S.rightHom_surjective

include h₂ in
private theorem inverseKernel_central :
    (inverseKernel S₂).inl.range ≤ Subgroup.center E₂ := by
  rintro _ ⟨a, rfl⟩
  exact h₂ ⟨a⁻¹, rfl⟩

private abbrev Paired := Pullback S₁.rightHom S₂.rightHom

private abbrev Difference := BaerSum S₁ (inverseKernel S₂) h₁ (inverseKernel_central S₂ h₂)

private abbrev quotient : Paired S₁ S₂ →* Difference S₁ S₂ h₁ h₂ :=
  baerSumQuotient S₁ (inverseKernel S₂) h₁ (inverseKernel_central S₂ h₂)

private abbrev projection : Difference S₁ S₂ h₁ h₂ →* B :=
  baerSumProjection S₁ (inverseKernel S₂) h₁ (inverseKernel_central S₂ h₂)

private theorem quotient_eq_one_iff (z : Paired S₁ S₂) :
    quotient S₁ S₂ h₁ h₂ z = 1 ↔ ∃ a : A, (S₁.inl a, S₂.inl a) = z.val := by
  let R := baerSumRelation S₁ (inverseKernel S₂) h₁ (inverseKernel_central S₂ h₂)
  have : R.Normal := baerSumRelation_normal S₁ (inverseKernel S₂) h₁ (inverseKernel_central S₂ h₂)
  refine (QuotientGroup.eq_one_iff (N := R) z).trans ?_
  refine (mem_baerSumRelation S₁ (inverseKernel S₂) h₁ (inverseKernel_central S₂ h₂) z).trans ?_
  simp only [inverseKernel, MonoidHom.comp_apply, invMonoidHom_apply, map_inv, inv_inv]

private def diagonal (a : A) : Paired S₁ S₂ :=
  ⟨(S₁.inl a, S₂.inl a), (S₁.rightHom_inl a).trans (S₂.rightHom_inl a).symm⟩

section SectionGraph

variable (σ : B →* Difference S₁ S₂ h₁ h₂)
variable (hσ : ∀ b, projection S₁ S₂ h₁ h₂ (σ b) = b)

private def graph : Subgroup (Paired S₁ S₂) :=
  let q := quotient S₁ S₂ h₁ h₂
  q.eqLocus (σ.comp ((projection S₁ S₂ h₁ h₂).comp q))

private def graphFst : graph S₁ S₂ h₁ h₂ σ →* E₁ :=
  (pullbackFst S₁.rightHom S₂.rightHom).comp (graph S₁ S₂ h₁ h₂ σ).subtype

private def graphFstEquiv : graph S₁ S₂ h₁ h₂ σ ≃* E₁ :=
  MulEquiv.ofBijective (graphFst S₁ S₂ h₁ h₂ σ) (by
    constructor
    · apply (injective_iff_map_eq_one _).mpr
      intro z hz
      change z.val.val.1 = 1 at hz
      have hq : quotient S₁ S₂ h₁ h₂ z.val = σ (S₁.rightHom z.val.val.1) :=
        z.property
      rw [hz, map_one, map_one] at hq
      obtain ⟨a, ha⟩ := (quotient_eq_one_iff S₁ S₂ h₁ h₂ z.val).mp hq
      have ha₁ : a = 1 := S₁.inl_injective
        ((congrArg Prod.fst ha).trans (hz.trans (map_one S₁.inl).symm))
      subst a
      have hpair : z.val.val = (1 : graph S₁ S₂ h₁ h₂ σ).val.val := by
        change z.val.val = (1, 1)
        simpa only [map_one] using ha.symm
      exact Subtype.ext (Subtype.ext hpair)
    · intro x
      obtain ⟨z, hz⟩ : ∃ z : Paired S₁ S₂,
          quotient S₁ S₂ h₁ h₂ z = σ (S₁.rightHom x) := QuotientGroup.mk'_surjective _
        (σ (S₁.rightHom x))
      have hbase : S₁.rightHom z.val.1 = S₁.rightHom x := by
        change projection S₁ S₂ h₁ h₂ (quotient S₁ S₂ h₁ h₂ z) = S₁.rightHom x
        exact (congrArg (projection S₁ S₂ h₁ h₂) hz).trans (hσ _)
      obtain ⟨a, ha⟩ : x / z.val.1 ∈ S₁.inl.range := by
        rw [S₁.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_div, hbase, div_self']
      let w := diagonal S₁ S₂ a * z
      have hw : w.val.1 = x := by
        change S₁.inl a * z.val.1 = x
        rw [ha, div_mul_cancel]
      have hqw : quotient S₁ S₂ h₁ h₂ w = σ (S₁.rightHom w.val.1) := by
        change quotient S₁ S₂ h₁ h₂ (diagonal S₁ S₂ a * z) = _
        have hd := (quotient_eq_one_iff S₁ S₂ h₁ h₂ (diagonal S₁ S₂ a)).mpr ⟨a, rfl⟩
        rw [map_mul, hd, one_mul, hw]
        exact hz
      exact ⟨⟨w, hqw⟩, hw⟩)

private def graphHom : E₁ →* E₂ :=
  ((pullbackSnd S₁.rightHom S₂.rightHom).comp (graph S₁ S₂ h₁ h₂ σ).subtype).comp
    (graphFstEquiv S₁ S₂ h₁ h₂ σ hσ).symm.toMonoidHom

private theorem graphHom_apply (z : Paired S₁ S₂)
    (hz : quotient S₁ S₂ h₁ h₂ z = σ (S₁.rightHom z.val.1)) :
    graphHom S₁ S₂ h₁ h₂ σ hσ z.val.1 = z.val.2 := by
  let w : graph S₁ S₂ h₁ h₂ σ := ⟨z, hz⟩
  exact congrArg (fun y : graph S₁ S₂ h₁ h₂ σ => y.val.val.2)
    ((graphFstEquiv S₁ S₂ h₁ h₂ σ hσ).symm_apply_apply w)

private def equivOfSection : S₁.Equiv S₂ :=
  GroupExtension.Equiv.ofMonoidHom (graphHom S₁ S₂ h₁ h₂ σ hσ)
    (MonoidHom.ext fun a => graphHom_apply S₁ S₂ h₁ h₂ σ hσ (diagonal S₁ S₂ a) (by
      change quotient S₁ S₂ h₁ h₂ (diagonal S₁ S₂ a) = σ (S₁.rightHom (S₁.inl a))
      rw [S₁.rightHom_inl, map_one]
      exact (quotient_eq_one_iff S₁ S₂ h₁ h₂ _).mpr ⟨a, rfl⟩))
    (MonoidHom.ext fun x => by
      let w := (graphFstEquiv S₁ S₂ h₁ h₂ σ hσ).symm x
      have hw : w.val.val.1 = x := (graphFstEquiv S₁ S₂ h₁ h₂ σ hσ).apply_symm_apply x
      change S₂.rightHom w.val.val.2 = S₁.rightHom x
      exact w.val.property.symm.trans (congrArg S₁.rightHom hw))

end SectionGraph

section Coordinates

variable {ι : Type*} [DecidableEq ι] {C : ι → Type*} [∀ i, Group (C i)]
variable (e : B ≃* (∀ i, C i))
variable (lift₁ : ∀ i, C i → E₁) (lift₂ : ∀ i, C i → E₂)
variable (base₁ : ∀ i x, S₁.rightHom (lift₁ i x) = e.symm (Pi.mulSingle i x))
variable (base₂ : ∀ i x, S₂.rightHom (lift₂ i x) = e.symm (Pi.mulSingle i x))
variable (defect : ∀ i x y, ∃ a : A,
  lift₁ i x * lift₁ i y / lift₁ i (x * y) = S₁.inl a ∧
  lift₂ i x * lift₂ i y / lift₂ i (x * y) = S₂.inl a)
variable (cross : ∀ ⦃i j⦄, i ≠ j → ∀ x y, ∃ a : A,
  ⁅lift₁ i x, lift₁ j y⁆ = S₁.inl a ∧ ⁅lift₂ i x, lift₂ j y⁆ = S₂.inl a)

private def pairedLift (i : ι) (x : C i) : Paired S₁ S₂ :=
  ⟨(lift₁ i x, lift₂ i x), (base₁ i x).trans (base₂ i x).symm⟩

private def coordinateHom (i : ι) : C i →* Difference S₁ S₂ h₁ h₂ :=
  MonoidHom.mk' (fun x => quotient S₁ S₂ h₁ h₂ (pairedLift S₁ S₂ e lift₁ lift₂ base₁ base₂ i x))
    (fun x y => by
      obtain ⟨a, ha₁, ha₂⟩ := defect i x y
      let l := pairedLift S₁ S₂ e lift₁ lift₂ base₁ base₂ i
      change quotient S₁ S₂ h₁ h₂ (l (x * y)) =
        quotient S₁ S₂ h₁ h₂ (l x) * quotient S₁ S₂ h₁ h₂ (l y)
      symm
      apply div_eq_one.mp
      rw [← map_mul, ← map_div]
      exact (quotient_eq_one_iff S₁ S₂ h₁ h₂ _).mpr ⟨a, Prod.ext ha₁.symm ha₂.symm⟩)

include cross in
private theorem coordinateHom_commute :
    Pairwise fun i j => ∀ x y,
      Commute (coordinateHom S₁ S₂ h₁ h₂ e lift₁ lift₂ base₁ base₂ defect i x)
        (coordinateHom S₁ S₂ h₁ h₂ e lift₁ lift₂ base₁ base₂ defect j y) := by
  intro i j hij x y
  obtain ⟨a, ha₁, ha₂⟩ := cross hij x y
  apply commutatorElement_eq_one_iff_commute.mp
  let l := pairedLift S₁ S₂ e lift₁ lift₂ base₁ base₂
  change ⁅quotient S₁ S₂ h₁ h₂ (l i x), quotient S₁ S₂ h₁ h₂ (l j y)⁆ = 1
  rw [← map_commutatorElement]
  apply (quotient_eq_one_iff S₁ S₂ h₁ h₂ _).mpr
  exact ⟨a, Prod.ext ha₁.symm ha₂.symm⟩

variable [Fintype ι]

private def sectionHom : B →* Difference S₁ S₂ h₁ h₂ :=
  (MonoidHom.noncommPiCoprod (coordinateHom S₁ S₂ h₁ h₂ e lift₁ lift₂ base₁ base₂ defect)
    (coordinateHom_commute S₁ S₂ h₁ h₂ e lift₁ lift₂ base₁ base₂ defect cross)).comp e.toMonoidHom

private theorem sectionHom_coordinate (i : ι) (x : C i) :
    sectionHom S₁ S₂ h₁ h₂ e lift₁ lift₂ base₁ base₂ defect cross
      (e.symm (Pi.mulSingle i x)) =
      quotient S₁ S₂ h₁ h₂ (pairedLift S₁ S₂ e lift₁ lift₂ base₁ base₂ i x) := by
  simp only [sectionHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.apply_symm_apply, MonoidHom.noncommPiCoprod_mulSingle]
  rfl

private theorem projection_sectionHom (b : B) :
    projection S₁ S₂ h₁ h₂ (sectionHom S₁ S₂ h₁ h₂ e lift₁ lift₂ base₁ base₂ defect cross b) = b := by
  let σ := sectionHom S₁ S₂ h₁ h₂ e lift₁ lift₂ base₁ base₂ defect cross
  have h : ((projection S₁ S₂ h₁ h₂).comp σ).comp e.symm.toMonoidHom = e.symm.toMonoidHom := by
    apply MonoidHom.pi_ext
    intro i x
    change projection S₁ S₂ h₁ h₂ (σ (e.symm (Pi.mulSingle i x))) = e.symm (Pi.mulSingle i x)
    rw [sectionHom_coordinate]
    exact base₁ i x
  simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using
    DFunLike.congr_fun h (e b)

/-- Coordinate lifts with matching multiplication defects and commutators determine
an equivalence of the two central extensions over a finite product. -/
def equiv : S₁.Equiv S₂ :=
  equivOfSection S₁ S₂ h₁ h₂ (sectionHom S₁ S₂ h₁ h₂ e lift₁ lift₂ base₁ base₂ defect cross)
    (projection_sectionHom S₁ S₂ h₁ h₂ e lift₁ lift₂ base₁ base₂ defect cross)

@[simp] theorem equiv_apply_lift (i : ι) (x : C i) :
    equiv S₁ S₂ h₁ h₂ e lift₁ lift₂ base₁ base₂ defect cross (lift₁ i x) = lift₂ i x := by
  let z := pairedLift S₁ S₂ e lift₁ lift₂ base₁ base₂ i x
  apply graphHom_apply S₁ S₂ h₁ h₂ _ _ z
  change quotient S₁ S₂ h₁ h₂ z =
    sectionHom S₁ S₂ h₁ h₂ e lift₁ lift₂ base₁ base₂ defect cross (S₁.rightHom (lift₁ i x))
  rw [base₁, sectionHom_coordinate]

end Coordinates

/-- Homomorphisms from an extension over a finite product agree if they agree on the
kernel and on one lift of each element of each coordinate subgroup. -/
theorem hom_ext {ι D : Type*} [Fintype ι] [DecidableEq ι] [Monoid D]
    {C : ι → Type*} [∀ i, Group (C i)]
    (e : B ≃* (∀ i, C i)) (lift : ∀ i, C i → E₁)
    (base : ∀ i x, S₁.rightHom (lift i x) = e.symm (Pi.mulSingle i x))
    {f g : E₁ →* D} (hkernel : ∀ a, f (S₁.inl a) = g (S₁.inl a))
    (hlift : ∀ i x, f (lift i x) = g (lift i x)) : f = g := by
  let K := f.eqLocus g
  let p := e.toMonoidHom.comp S₁.rightHom
  let product := MonoidHom.noncommPiCoprod (MonoidHom.mulSingle C) Pi.mulSingle_commute
  have hproduct : product = MonoidHom.id _ := by
    apply MonoidHom.pi_ext
    intro i x
    exact MonoidHom.noncommPiCoprod_mulSingle _ i x
  have hsurj : K.map p = ⊤ := by
    have hrange : product.range ≤ K.map p := by
      rw [show product.range = ⨆ i, (MonoidHom.mulSingle C i).range from
        MonoidHom.noncommPiCoprod_range _]
      apply iSup_le
      intro i y hy
      obtain ⟨x, hx⟩ := hy
      refine ⟨lift i x, hlift i x, ?_⟩
      change e (S₁.rightHom (lift i x)) = y
      rw [base, e.apply_symm_apply]
      exact hx
    have htop : (MonoidHom.id (∀ i, C i)).range = ⊤ :=
      MonoidHom.range_eq_top.mpr Function.surjective_id
    rw [hproduct, htop] at hrange
    exact top_unique hrange
  have hker : p.ker ≤ K := by
    intro x hx
    have hx' : S₁.rightHom x = 1 := e.injective ((MonoidHom.mem_ker.mp hx).trans e.map_one.symm)
    obtain ⟨a, rfl⟩ : x ∈ S₁.inl.range := by
      rwa [S₁.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
    exact hkernel a
  have hK := Subgroup.comap_map_eq_self hker
  rw [hsurj, Subgroup.comap_top] at hK
  exact MonoidHom.eq_of_eqOn_top fun x hx => show x ∈ K from hK ▸ hx

end Langlands.GroupTheory.ExtensionCoordinateComparison
