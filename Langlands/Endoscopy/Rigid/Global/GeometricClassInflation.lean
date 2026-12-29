import Langlands.Endoscopy.Rigid.Global.GeometricClassDescent

/-! # Inflation into geometric idèle classes -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.GeometricAdeles

open Galois NumberField Langlands.Global.AdelicFunctoriality
open Langlands.ClassFieldTheory.Global
open scoped NumberField

universe u

variable {F : Type u} [Field F] [NumberField F]

local notation "Γ" => Gal(AlgebraicClosure F/F)

theorem actCl_mul (g h : Γ) (a : ClassGroup F) : actCl (g * h) a = actCl g (actCl h a) := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
  exact congrArg cl (actUnits_mul g h x)

theorem actCl_one (a : ClassGroup F) : actCl 1 a = a := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
  exact congrArg cl (actUnits_one x)

section Subgroup

variable (H : Subgroup Gal(AlgebraicClosure F/F)) (z : Gal(AlgebraicClosure F/F) → ClassGroup F)
  (hz : ∀ g ∈ H, ∀ h ∈ H, z (g * h) = z g * actCl g (z h))
  (E : IntermediateField F (AlgebraicClosure F)) [IsGalois F E]
  (hE : E.fixingSubgroup ≤ H) (h1 : ∀ g ∈ E.fixingSubgroup, z g = 1)

include hz hE h1 in
private theorem class_fibres {g h : Γ} (hg : g ∈ H)
    (e : g.restrictNormal E = h.restrictNormal E) : z g = z h := by
  have hk : g⁻¹ * h ∈ E.fixingSubgroup := by
    rw [← E.restrictNormalHom_ker, MonoidHom.mem_ker, map_mul, map_inv]
    exact inv_mul_eq_one.mpr e
  have he := hz g hg _ (hE hk)
  rw [mul_inv_cancel_left, h1 _ hk, map_one] at he
  exact (he.trans (mul_one (z g))).symm

variable [NumberField E]

include hz hE h1 in
private theorem class_value (g : Γ) (hg : g ∈ H) : ∃ y, upClass E y = z g := by
  apply exists_upClass
  intro n hn
  have e : (n * g).restrictNormal E = g.restrictNormal E := by
    rw [← E.restrictNormalHom_ker, MonoidHom.mem_ker] at hn
    change AlgEquiv.restrictNormalHom E (n * g) = _
    rw [map_mul, hn, one_mul]
    rfl
  have eq := class_fibres H z hz E hE h1 (H.mul_mem (hE hn) hg) e
  rw [hz n (hE hn) g hg, h1 n hn] at eq
  exact (one_mul (actCl n (z g))).symm.trans eq

set_option maxHeartbeats 800000 in
include hz hE h1 in
private theorem class_coboundary_finite : ∃ a, ∀ g ∈ H, z g = actCl g a / a := by
  let ρ : Γ →* Gal(E/F) := AlgEquiv.restrictNormalHom E
  let K := IntermediateField.fixedField (H.map ρ)
  have hK : K.fixingSubgroup = H.map ρ := IntermediateField.fixingSubgroup_fixedField _
  have : IsGalois K E := IsGalois.tower_top_of_isGalois F K E
  have : NumberField K := NumberField.of_module_finite F K
  have hs (τ : Gal(E/K)) : ∃ σ ∈ H, ρ σ = τ.restrictScalars F := by
    change τ.restrictScalars F ∈ H.map ρ
    rw [← hK]
    exact (K.fixingSubgroupEquiv.symm τ).property
  choose s hs he using hs
  choose w hw using fun τ => class_value H z hz E hE h1 (s τ) (hs τ)
  have equiv (τ : Gal(E/K)) (b : IdeleClassGroup (𝓞 E) E) :
      upClass E (relativeIdeleClassAut K E τ b) = actCl (s τ) (upClass E b) := by
    rw [← upClass_equivariant]
    change _ = upClass E (relativeIdeleClassAut F E (ρ (s τ)) b)
    rw [he]
    rfl
  have hw' (τ ν : Gal(E/K)) : w (τ * ν) = w τ * relativeIdeleClassAut K E τ (w ν) := by
    apply upClass_injective E
    rw [hw, map_mul, equiv, hw, hw, ← hz _ (hs τ) _ (hs ν)]
    apply class_fibres H z hz E hE h1 (hs _)
    change ρ _ = ρ _
    rw [map_mul, he, he, he]
    rfl
  obtain ⟨b, hb⟩ := RelativeWeilGroup.exists_eq_div_of_cocycle w hw'
  refine ⟨upClass E b, fun g hg => ?_⟩
  have hg' : ρ g ∈ K.fixingSubgroup := hK.symm ▸ Subgroup.mem_map_of_mem ρ hg
  let τ := K.fixingSubgroupEquiv ⟨ρ g, hg'⟩
  have et : ρ g = τ.restrictScalars F := rfl
  have eg : z g = z (s τ) := class_fibres H z hz E hE h1 hg (et.trans (he τ).symm)
  rw [eg, ← hw, hb, map_div, equiv, ← upClass_equivariant, ← upClass_equivariant]
  change upClass E (relativeIdeleClassAut F E (ρ (s τ)) b) / _ =
    upClass E (relativeIdeleClassAut F E (ρ g) b) / _
  rw [he, et]

private theorem idempotent_one {A : Type*} [Group A] (a : A) (e : a = a * a) : a = 1 :=
  left_eq_mul.mp e

include hz in
/-- A locally constant crossed homomorphism on an open subgroup with values in
geometric idèle classes is principal. Only its restriction to the subgroup matters. -/
theorem exists_class_coboundary (ho : IsOpen (H : Set Γ)) (hc : IsLocallyConstant z) :
    ∃ a, ∀ g ∈ H, z g = actCl g a / a := by
  have hz1 := hz 1 H.one_mem 1 H.one_mem
  rw [one_mul, actCl_one] at hz1
  let V : Set Γ := (H : Set Γ) ∩ z ⁻¹' {1}
  have hV : IsOpen V := ho.inter (hc {1})
  have hm : (1 : Γ) ∈ V := ⟨H.one_mem, idempotent_one (z 1) hz1⟩
  obtain ⟨L, hfin, hnormal, he⟩ :=
    (krullTopology_mem_nhds_one_iff_of_normal F (AlgebraicClosure F) V).mp (hV.mem_nhds hm)
  have : NumberField L := NumberField.of_module_finite F L
  have : IsGalois F L := {}
  exact class_coboundary_finite H z hz L (fun _ hg => (he hg).1) (fun _ hg => (he hg).2)

end Subgroup

private theorem divide_principal {A : Type*} [CommGroup A] (a b c x y z : A) :
    (a / (y / x)) * (b / (z / y)) / (c / (z / x)) = a * b / c := by
  rw [div_mul_div_comm, mul_comm (y / x), div_mul_div_cancel, div_div_div_cancel_right]

variable (E : IntermediateField F (AlgebraicClosure F)) [NumberField E] [IsGalois F E]

local notation "ρ" => AlgEquiv.restrictNormalHom (F := F) (K₁ := AlgebraicClosure F) E

/-- The multiplicative two-coboundary condition over a finite Galois extension. -/
def IsClassCoboundary (w : Gal(E/F) → Gal(E/F) → IdeleClassGroup (𝓞 E) E) : Prop :=
  ∃ a : Gal(E/F) → IdeleClassGroup (𝓞 E) E,
    ∀ g h, w g h = a g * relativeIdeleClassAut F E g (a h) / a (g * h)

set_option maxHeartbeats 800000 in
/-- If a normalized finite factor set becomes a continuous coboundary in
geometric classes, it is a coboundary in the original idèle classes. -/
theorem descend_class_change (w : Gal(E/F) → Gal(E/F) → IdeleClassGroup (𝓞 E) E)
    (hl : ∀ g, w 1 g = 1) (hr : ∀ g, w g 1 = 1)
    (z : Γ → ClassGroup F) (hc : IsLocallyConstant z)
    (hz : ∀ g h : Γ, upClass E (w (ρ g) (ρ h)) = z g * actCl g (z h) / z (g * h)) :
    IsClassCoboundary E w := by
  have hk (g : Γ) : g ∈ E.fixingSubgroup ↔ ρ g = 1 := by
    rw [← E.restrictNormalHom_ker, MonoidHom.mem_ker]
  have hx (g h : Γ) (e : w (ρ g) (ρ h) = 1) : z (g * h) = z g * actCl g (z h) := by
    have t := hz g h
    rw [e, map_one] at t
    exact (div_eq_one.mp t.symm).symm
  obtain ⟨c, hc⟩ := exists_class_coboundary E.fixingSubgroup z
    (fun g hg h _ => hx g h (by rw [(hk g).mp hg, hl])) E.fixingSubgroup_isOpen hc
  let b (g : Γ) := z g / (actCl g c / c)
  have h1 (g : Γ) (hg : ρ g = 1) : b g = 1 := div_eq_one.mpr (hc g ((hk g).mpr hg))
  have hb (g h : Γ) : upClass E (w (ρ g) (ρ h)) = b g * actCl g (b h) / b (g * h) := by
    dsimp only [b]
    rw [hz, map_div, map_div, actCl_mul]
    exact (divide_principal (z g) (actCl g (z h)) (z (g * h)) c (actCl g c)
      (actCl g (actCl h c))).symm
  have hf (g h : Γ) (e : ρ g = ρ h) : b g = b h := by
    have hk' : ρ (g⁻¹ * h) = 1 := by rw [map_mul, map_inv, inv_mul_eq_one, e]
    have t := hb g (g⁻¹ * h)
    rw [hk', hr, map_one, h1 _ hk', map_one, mul_inv_cancel_left] at t
    exact (mul_one (b g)).symm.trans (div_eq_one.mp t.symm)
  have hv (g : Γ) : ∃ a, upClass E a = b g := by
    apply exists_upClass
    intro n hn
    have hn' := (hk n).mp hn
    have t := hb n g
    rw [hn', hl, map_one, h1 n hn', hf (n * g) g (by rw [map_mul, hn', one_mul])] at t
    exact (one_mul (actCl n (b g))).symm.trans (div_eq_one.mp t.symm)
  choose s hs using (AlgEquiv.restrictNormalHom_surjective (K₁ := E) (AlgebraicClosure F)
    (F := F))
  choose a ha using fun g => hv (s g)
  have e (g : Γ) : upClass E (a (ρ g)) = b g := (ha _).trans (hf _ g (hs _))
  refine ⟨a, fun g h => ?_⟩
  obtain ⟨g, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (K₁ := E) (AlgebraicClosure F) g
  obtain ⟨h, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (K₁ := E) (AlgebraicClosure F) h
  apply upClass_injective E
  rw [hb, map_div (upClass E), map_mul (upClass E), ← map_mul ρ, e, e]
  exact congrArg (fun x => b g * x / b (g * h))
    (((congrArg (actCl g) (e h)).symm).trans (upClass_equivariant E g (a (ρ h))).symm)

end Langlands.Endoscopy.Rigid.Global.GeometricAdeles
