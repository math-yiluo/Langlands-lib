import Langlands.Endoscopy.Weighted.TameRepresentative
import Langlands.Endoscopy.Weighted.ToralCentralizersProof

/-! # The inertia homomorphism and descent through tame values -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard LocalGalois.Separable

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {k : Type v} [Field k] [Finite k] {C : FieldFrame k F}
  {D : BasedDatum} {S : Set D.I}

theorem TameFrame.geometricPoint_injective (E : TameFrame C) :
    Function.Injective (E.geometricPoint (D := D)) := by
  intro X Y h
  apply LinearMap.ext
  intro x
  exact Subtype.ext (DFunLike.congr_fun h x)

theorem TameFrame.geometricOrbit_injective (E : TameFrame C) :
    Function.Injective (E.geometricOrbit (S := S)) := by
  intro o p h
  obtain ⟨X, rfl⟩ := toralOrbit_surjective S o
  obtain ⟨Y, rfl⟩ := toralOrbit_surjective S p
  change toralOrbit S (E.geometricPoint X) = toralOrbit S (E.geometricPoint Y) at h
  obtain ⟨w, hw, he⟩ := toralOrbit_eq_iff.mp h
  exact toralOrbit_eq_iff.mpr ⟨w, hw, E.geometricPoint_injective he⟩

private theorem inertia_unique {K : Type*} [Field K] (X : ToralPoint D K)
    (hW : IsUnit (Nat.card D.datum.weylGroup : K)) (hX : ToralRegular X)
    (a b : leviWeyl D S) (h : ∀ x, X (a.val x) = X (b.val x)) : a = b := by
  apply Subtype.ext
  apply mul_inv_eq_one.mp
  apply toralRegular_free X hX hW _ (mul_mem a.property (inv_mem b.property))
  intro x
  have hx := h (b.val.symm x)
  rw [LinearEquiv.apply_symm_apply] at hx
  exact hx

variable {Γ : Type*} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut}

theorem RegularParameter.inertiaHom (b : RegularParameter π ρ S)
    (hW : IsUnit (Nat.card D.datum.weylGroup : SeparableClosure F))
    (X : ToralPoint D (SeparableClosure F)) (hx : toralOrbit S X = b.val) (hX : ToralRegular X) :
    ∃! r : separableInertia F →* leviWeyl D S, ∀ g x, X ((r g).val x) = g.val (X x) := by
  have hex (g : separableInertia F) : ∃ w : leviWeyl D S, ∀ x, X (w.val x) = g.val (X x) := by
    have he := (b.property.2 g.val X hx).trans hx.symm
    have hg : π.proj g.val = 1 := π.inertia g.property
    rw [hg, map_one, show (1 : D.datum.Aut).weightEquiv = 1 from
      (RootPairing.Equiv.weightHom D.datum).map_one] at he
    obtain ⟨w, hw, hwX⟩ := toralOrbit_eq_iff.mp he
    refine ⟨⟨w, hw⟩, fun x => ?_⟩
    have hv := DFunLike.congr_fun hwX (w x)
    change g.val (X (w.symm (w x))) = X (w x) at hv
    rw [LinearEquiv.symm_apply_apply] at hv
    exact hv.symm
  choose r hr using hex
  let R : separableInertia F →* leviWeyl D S :=
    { toFun := r
      map_one' := inertia_unique X hW hX _ _ (hr 1)
      map_mul' := fun g h => inertia_unique X hW hX _ _ (fun x => by
        change X ((r (g * h)).val x) = X ((r g).val ((r h).val x))
        rw [hr, hr, hr]
        rfl) }
  refine ⟨R, hr, fun R' hR' => ?_⟩
  apply MonoidHom.ext
  intro g
  exact inertia_unique X hW hX _ _ fun x => (hR' g x).trans (hr g x).symm

theorem RegularParameter.inertia_dvd (b : RegularParameter π ρ S)
    (hW : IsUnit (Nat.card D.datum.weylGroup : SeparableClosure F))
    (X : ToralPoint D (SeparableClosure F)) (hx : toralOrbit S X = b.val) (x : D.X) :
    Nat.card (MulAction.orbit (separableInertia F) (X x)) ∣ Nat.card D.datum.weylGroup := by
  obtain ⟨Z, hz, hZ⟩ := b.property.1
  obtain ⟨w, _, rfl⟩ := toralOrbit_eq_iff.mp (hz.trans hx.symm)
  obtain ⟨r, hr, _⟩ := b.inertiaHom hW Z hz hZ
  let y := w.symm x
  have hle : r.ker ≤ MulAction.stabilizer (separableInertia F) (Z y) := by
    intro g hg
    change g.val (Z y) = Z y
    rw [← hr, show r g = 1 from hg]
    rfl
  change Nat.card (MulAction.orbit (separableInertia F) (Z y)) ∣ _
  rw [Nat.card_coe_set_eq, ← MulAction.index_stabilizer]
  apply (Subgroup.index_dvd_of_le hle).trans
  rw [Subgroup.index_ker]
  apply (Subgroup.card_subgroup_dvd_card r.range).trans
  apply (Subgroup.card_dvd_of_le (leviWeyl_le S)).trans
  rw [leviWeyl_univ]
  exact Subgroup.card_range_dvd _

theorem TameFrame.liftPoint (E : TameFrame C) (X : ToralPoint D (SeparableClosure F))
    (h : ∀ x, X x ∈ E.tameField) : ∃! Y, E.geometricPoint Y = X := by
  let Y : ToralPoint D E.tameField :=
    { toFun := fun x => ⟨X x, h x⟩
      map_add' := fun x y => Subtype.ext (map_add X x y)
      map_smul' := fun a x => Subtype.ext (map_smul X a x) }
  exact ⟨Y, rfl, fun _ hZ => E.geometricPoint_injective hZ⟩

theorem tameRepresentative {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {k : Type v} [Field k] [Finite k] {C : FieldFrame k F}
    (E : TameFrame C) {Γ : Type*} [Group Γ] [Finite Γ] (π : UnramifiedQuotient F Γ)
    {D : BasedDatum} (ρ : Γ →* D.datum.Aut) (S : Set D.I) :
    TameRepresentativeStatement E π ρ S := by
  refine ⟨E.geometricOrbit_injective, fun hW b =>
    ⟨b.inertiaHom hW, b.inertia_dvd hW, fun hp ht => ?_⟩⟩
  have h (X : ToralPoint D (SeparableClosure F)) (hx : toralOrbit S X = b.val) :
      ∃! Y, E.geometricPoint Y = X :=
    E.liftPoint X fun x => ht _ fun hd => hp (hd.trans (b.inertia_dvd hW X hx x))
  refine ⟨h, ?_⟩
  obtain ⟨X, hx, hX⟩ := b.property.1
  obtain ⟨Y, rfl, _⟩ := h X hx
  refine ⟨toralOrbit S Y, ⟨hx, Y, rfl, ?_⟩,
    fun o ho => E.geometricOrbit_injective (ho.1.trans hx.symm)⟩
  intro i hi
  apply hX i
  change E.tameField.val (Y (D.datum.root i)) = 0
  rw [hi, map_zero]

end Langlands.Endoscopy.Weighted
