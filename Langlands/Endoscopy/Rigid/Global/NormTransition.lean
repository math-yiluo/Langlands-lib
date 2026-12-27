import Langlands.Endoscopy.Rigid.Global.ReductiveNorm

/-! # Norm kernels under enlargement of a splitting level -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.Index

open Galois CocharacterData Finsupp

universe u t

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] [NumberField F] (ι : PlaceEmbeddings F (AlgebraicClosure F))
  {Y : Type t} [AddCommGroup Y] {i j : Index F} (hij : i ≤ j)
  {C : CocharacterData Gal(AlgebraicClosure F/F) Y} (hs : i.Splits C)

local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "P" => i.placeSystem ι
local notation "Q" => j.placeSystem ι
local notation "s" => PlaceSystem.lift (i.placeSystem ι) (j.placeSystem ι) (baseIncl hij)

/-- The chosen lift of positions intertwines translation after adjusting
the translating element within its fiber over the smaller Galois group. -/
theorem lift_translate (x : i.PlacesAbove ι) (σ : Γ) :
    ∃ τ : Γ, i.quotient τ = i.quotient σ ∧ τ • (s x) = s (σ • x) := by
  let a := (P).representative x
  let b := (P).representative (σ • x)
  have h : (b⁻¹ * (σ * a)) • (P).dot ((P).base x) = (P).dot ((P).base x) := by
    have hb := (P).representative_spec (σ • x)
    rw [PlaceSystem.base_smul] at hb
    rw [mul_smul, mul_smul, show a • _ = x from (P).representative_spec x, ← hb]
    exact inv_smul_smul _ _
  obtain ⟨q, he⟩ := (i.placeSystem_stabilizer ι _ _).mp h
  obtain ⟨δ, rfl⟩ := QuotientGroup.mk_surjective q
  let d := decomp ι ((P).base x).val δ
  have hd : i.quotient d = i.quotient (b⁻¹ * (σ * a)) := he
  refine ⟨b * d * a⁻¹, ?_, ?_⟩
  · rw [map_mul, map_mul, hd, ← map_mul, mul_inv_cancel_left, ← map_mul, mul_inv_cancel_right]
  · unfold PlaceSystem.lift
    rw [PlaceSystem.base_smul]
    change (b * d * a⁻¹) • a • (Q).dot (baseIncl hij ((P).base x)) = b • _
    rw [mul_smul, inv_smul_smul, mul_smul]
    exact congrArg (b • ·) (j.placeSystem_decomp ι (baseIncl hij ((P).base x)) δ)

private def sectionEquiv {A B : Type*} [Group A] [Group B] (p : A →* B)
    (r : B → A) (hr : ∀ b, p (r b) = b) : B × p.ker ≃ A where
  toFun x := x.2.val * r x.1
  invFun x := ⟨p x, x * (r (p x))⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, hr,
    mul_inv_cancel]⟩
  left_inv := by
    rintro ⟨b, k⟩
    have hk : p k.val = 1 := k.property
    simp only [map_mul, hk, hr, one_mul]
    exact Prod.ext rfl (Subtype.ext (mul_inv_cancel_right _ _))
  right_inv x := inv_mul_cancel_right _ _

open scoped Classical in
/-- Lift a divisor and sum its translates by the kernel of the map of
finite Galois groups. -/
def fiberNorm (C : CocharacterData Γ Y) :
    (i.PlacesAbove ι →₀ Y) →ₗ[ℤ] (j.PlacesAbove ι →₀ Y) :=
  ∑ k : (quotMap hij.1).ker,
    (C.translate (Quotient.out k.val)).comp (lmapDomain Y ℤ s)

include hs in
theorem divisorNorm_lift_single (x : i.PlacesAbove ι) (y : Y) :
    divisorNorm ι j C (single (s x) y) =
      fiberNorm ι hij C (divisorNorm ι i C (single x y)) := by
  classical
  choose τ he ht using fun q : i.level.Quot => lift_translate ι hij x (Quotient.out q)
  have hr (q : i.level.Quot) : quotMap hij.1 (j.quotient (τ q)) = q :=
    (he q).trans (Quotient.out_eq q)
  let e := sectionEquiv (quotMap hij.1) (fun q => j.quotient (τ q)) hr
  rw [divisorNorm_apply, divisorNorm_apply, map_sum, ← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [fiberNorm, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [LinearMap.comp_apply, translate_single C (Quotient.out q), lmapDomain_apply,
    mapDomain_single, ← ht q, ← hs _ _ (he q), ← translate_single, ← translate_mul]
  apply (hs.mono hij).translate_eq
  rw [map_mul, show j.quotient (Quotient.out k.val) = k.val from Quotient.out_eq _]
  exact Quotient.out_eq _

include hs in
theorem divisorNorm_lift (f : i.PlacesAbove ι →₀ Y) :
    divisorNorm ι j C (mapDomain s f) = fiberNorm ι hij C (divisorNorm ι i C f) := by
  change divisorNorm ι j C (lmapDomain Y ℤ s f) = _
  have he : ∑ x ∈ f.support, single x (f x) = f := f.sum_single
  rw [← he, map_sum, map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun x _ => by
    rw [lmapDomain_apply, mapDomain_single, divisorNorm_lift_single ι hij hs]

theorem classNorm_transition (x : C.plus (P).chosen) :
    classNorm ι (hs.mono hij) (transition ι hs hij x) = fiberNorm ι hij C (classNorm ι hs x) := by
  rcases x with ⟨_, f, hf, rfl⟩
  exact divisorNorm_lift ι hij hs f

theorem transition_mem_ker {x : C.plus (P).chosen} (hx : x ∈ LinearMap.ker (classNorm ι hs)) :
    transition ι hs hij x ∈ LinearMap.ker (classNorm ι (hs.mono hij)) := by
  rw [LinearMap.mem_ker, classNorm_transition, LinearMap.mem_ker.mp hx, map_zero]

end Langlands.Endoscopy.Rigid.Global.Index
