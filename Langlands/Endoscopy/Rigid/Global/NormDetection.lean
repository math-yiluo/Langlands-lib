import Langlands.Endoscopy.Rigid.Global.NormLocalization
import Langlands.Endoscopy.Rigid.Global.LocalVanishingLevels
import Langlands.Endoscopy.Rigid.PairingKernelProof

/-! # Detecting a divisor norm by localization -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open Galois CocharacterData Finsupp

universe u t

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] [NumberField F] (ι : PlaceEmbeddings F (AlgebraicClosure F))
  {Y : Type t} [AddCommGroup Y] {C : CocharacterData Gal(AlgebraicClosure F/F) Y}
  {i : Index F} (hi : i.Splits C)

local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "P" => i.placeSystem ι
local notation "Q" => absoluteSystem ι

namespace Index

private theorem translate_coeff (σ : Γ) (f : i.PlacesAbove ι →₀ Y) (x : i.PlacesAbove ι) :
    C.translate σ f (σ • x) = C.act σ (f x) := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => simp only [map_zero, Finsupp.zero_apply]
  | add f g hf hg => rw [map_add, Finsupp.add_apply, Finsupp.add_apply, map_add, hf, hg]
  | single z y =>
    rw [translate_single]
    by_cases h : x = z
    · subst z
      rw [single_eq_same, single_eq_same]
    · have hσ : σ • x ≠ σ • z := fun he => h (MulAction.injective σ he)
      rw [single_eq_of_ne h, single_eq_of_ne hσ, map_zero]

include hi in
theorem translate_norm (σ : Γ) (f : i.PlacesAbove ι →₀ Y) :
    C.translate σ (divisorNorm ι i C f) = divisorNorm ι i C f := by
  rw [divisorNorm_apply, map_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft (i.quotient σ)) _ _
    fun t => (hi.translate_out σ t f).symm

include hi in
theorem divisorNorm_zero_of_dot (f : i.PlacesAbove ι →₀ Y)
    (hz : ∀ v : ↥i.places, divisorNorm ι i C f ((P).dot v) = 0) :
    divisorNorm ι i C f = 0 := by
  ext x
  obtain ⟨σ, hσ⟩ := (P).transitive x
  have ht := translate_coeff ι (C := C) σ (divisorNorm ι i C f) ((P).dot ((P).base x))
  rw [translate_norm ι hi, hσ, hz, map_zero] at ht
  exact ht

/-- If the local norm kills every representative of the localization
at each place in the level, the global class has norm zero. -/
theorem classNorm_zero_of_local (z : C.plus (P).chosen)
    (hz : ∀ v : ↥i.places, ∀ y,
      (C.augmentationAt ((Q).dot v.val)).mkQ y =
        C.localize (Q).chosen (Transporters.choose Γ ((Q).dot v.val)) (toAbsolute ι hi z) →
      placeNorm ι i C v.val y = 0) :
    classNorm ι hi z = 0 := by
  rcases z with ⟨_, f, hf, rfl⟩
  apply divisorNorm_zero_of_dot ι hi f
  intro v
  let r := Transporters.choose Γ ((P).dot v)
  rw [divisorNorm_at_dot ι hi v r]
  apply hz v
  let H := (hi.absolute ι).isLift
  have hh := H.localize_at Subtype.val_injective v (H.dot v)
    (augmentationAt_eq ι hi v) r (Transporters.choose _ _) (C.divisorClass (P).chosen f hf)
  rw [← mk_transported ι v r f hf] at hh
  exact hh.symm

end Index

/-- Simultaneously refine the field at finitely many places, leaving
the set of places and the exponent of the global index unchanged. -/
theorem refine_at_places (i : Index F)
    (J : ∀ v : Place F, Level (Completion v) (AlgebraicClosure (Completion v))) :
    ∃ j : Index F, i ≤ j ∧ j.places = i.places ∧
      ∀ v ∈ i.places, ((j.atPlace ι v).subgroup :
        Subgroup Gal(AlgebraicClosure (Completion v)/Completion v)) ≤ (J v).subgroup := by
  classical
  have h (S : Finset (Place F)) : ∀ U : OpenNormalSubgroup Γ,
      ∃ V : OpenNormalSubgroup Γ, V ≤ U ∧
        ∀ v ∈ S, ∀ σ, decomp ι v σ ∈ V → σ ∈ (J v).subgroup := by
    induction S using Finset.induction_on with
    | empty => exact fun U => ⟨U, le_rfl, fun _ hv => (Finset.notMem_empty _ hv).elim⟩
    | insert w S _ ih =>
      intro U
      obtain ⟨R, hR, hw⟩ := exists_openNormalSubgroup_comap_le ι w
        (J w).subgroup (J w).subgroup.toOpenSubgroup.isOpen (one_mem _) U
      obtain ⟨V, hV, hs⟩ := ih R
      refine ⟨V, hV.trans hR, fun v hv σ hσ => ?_⟩
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact hw σ (hV hσ)
      · exact hs v hv σ hσ
  obtain ⟨V, hV, hs⟩ := h i.places i.level.subgroup
  exact ⟨⟨⟨V, i.level.order⟩, i.places⟩, ⟨⟨hV, dvd_refl _⟩, Finset.Subset.refl _⟩,
    rfl, fun v hv _ => hs v hv _⟩

/-- A uniform formulation of the local tests. Each place may prescribe
its own threshold subgroup for the norm to vanish on all representatives. -/
def EventuallyLocalNormZero (C : CocharacterData Γ Y) (v : Place F)
    (x : C.LocalPlus ((Q).dot v)) : Prop :=
  ∃ J : Level (Completion v) (AlgebraicClosure (Completion v)),
    ∀ i : Index F, ((i.atPlace ι v).subgroup :
      Subgroup Gal(AlgebraicClosure (Completion v)/Completion v)) ≤ J.subgroup →
      ∀ y, (C.augmentationAt ((Q).dot v)).mkQ y = x → Index.placeNorm ι i C v y = 0

open PairingKernel

/-- Restriction of the coefficient action to a decomposition group. -/
def placeAction (C : CocharacterData Γ Y) (v : Place F) :
    Representation ℤ Gal(AlgebraicClosure (Completion v)/Completion v) Y :=
  C.act.comp (decomp ι v).toMonoidHom

theorem eventuallyLocalNormZero_of_level (v : Place F) (y : Y)
    (J : Level (Completion v) (AlgebraicClosure (Completion v)))
    (hs : ∀ σ ∈ (J.subgroup : Subgroup Gal(AlgebraicClosure (Completion v)/Completion v)),
      ∀ z, placeAction ι C v σ z = z)
    (hz : levelNorm (placeAction ι C v) J y = 0) :
    EventuallyLocalNormZero ι C v ((C.augmentationAt ((Q).dot v)).mkQ y) := by
  let r := placeAction ι C v
  have ha : C.augmentationAt ((Q).dot v) ≤ LinearMap.ker (levelNorm r J) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨σ, x, hσ, _, rfl⟩
    obtain ⟨τ, rfl⟩ := (absoluteSystem_stabilizer ι v σ).mp hσ
    apply LinearMap.mem_ker.mpr
    change levelNorm r J (r τ x - x) = 0
    rw [map_sub, levelNorm_invariant r J hs, sub_self]
  refine ⟨J, fun j hj z he => ?_⟩
  have hd := LinearMap.mem_ker.mp (ha ((Submodule.Quotient.eq _).mp he))
  rw [map_sub, show levelNorm r J y = 0 from hz, sub_zero] at hd
  change levelNorm r (j.atPlace ι v) z = 0
  rw [levelNorm_of_le r J _ hj z (fun σ hσ => hs σ hσ z), hd, smul_zero]

theorem globalNorm_eventuallyLocalNormZero {hc : ∃ i : Index F, i.Splits C}
    (x : globalNorm ι hc) (v : Place F) :
    EventuallyLocalNormZero ι C v
      (C.localize (Q).chosen (Transporters.choose Γ ((Q).dot v)) x.val) := by
  obtain ⟨i, hs, h⟩ := globalNorm_local_representatives ι x
  obtain ⟨y, hy, he⟩ := h v
  rw [← he]
  apply eventuallyLocalNormZero_of_level ι v y (i.atPlace ι v) _ hy
  intro σ hσ z
  have hq : i.quotient (decomp ι v σ) = i.quotient 1 := by
    rw [map_one]
    exact (QuotientGroup.eq_one_iff (decomp ι v σ)).mpr hσ
  change C.act (decomp ι v σ) z = z
  rw [hs _ _ hq, map_one]
  rfl

theorem mem_globalNorm_of_local {B : Tower F} (hB : B.Admissible ι)
    (hc : ∃ i : Index F, i.Splits C) (x : C.plus (Q).chosen)
    (hx : ∀ v : Place F, EventuallyLocalNormZero ι C v
      (C.localize (Q).chosen (Transporters.choose Γ ((Q).dot v)) x)) :
    x ∈ globalNorm ι hc := by
  obtain ⟨i, hs⟩ := hc
  obtain ⟨m, hm⟩ := B.exists_splitting_tail hs
  obtain ⟨n, z, rfl⟩ := (hB.fromStage m).exists_toAbsolute hm x
  choose J hJ using hx
  obtain ⟨j, hij, he, hj⟩ := refine_at_places ι ((B.fromStage m).stage n) J
  have ht := DFunLike.congr_fun (Index.toAbsolute_transition ι (hm n) hij) z
  refine ⟨j, (hm n).mono hij, Index.transition ι (hm n) hij z, ?_, ht⟩
  apply LinearMap.mem_ker.mpr
  apply Index.classNorm_zero_of_local
  intro v y hy
  rw [LinearMap.comp_apply] at ht
  rw [ht] at hy
  exact hJ v.val j (hj v.val (he ▸ v.property)) y hy

theorem mem_globalNorm_iff {B : Tower F} (hB : B.Admissible ι)
    (hc : ∃ i : Index F, i.Splits C) (x : C.plus (Q).chosen) :
    x ∈ globalNorm ι hc ↔ ∀ v : Place F, EventuallyLocalNormZero ι C v
      (C.localize (Q).chosen (Transporters.choose Γ ((Q).dot v)) x) :=
  ⟨fun hx => globalNorm_eventuallyLocalNormZero ι (hc := hc) ⟨x, hx⟩,
    mem_globalNorm_of_local ι hB hc x⟩

end Langlands.Endoscopy.Rigid.Global
