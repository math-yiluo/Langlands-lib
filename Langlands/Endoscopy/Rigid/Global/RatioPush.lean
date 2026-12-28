import Langlands.Endoscopy.Rigid.Global.IdentityPairing

/-! # Pushing place ratios to a smaller index

Kaletha, *Global rigid inner forms*, §3.1, the map `p_{K/E}` of Kottwitz on
divisors, `[w] ↦ ∑_{u | w} |Γ_{K/E,u}| [u]`, dualized to functions on places
modulo constants and restricted to the places over the smaller set.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.Index

open Galois

universe u

variable {F : Type u} [Field F] [NumberField F] {ι : PlaceEmbeddings F (AlgebraicClosure F)}
    {i j : Index F}

local notation "K" => AlgebraicClosure F

/-- The place at the larger index obtained by translating the chosen lift of `v` by `s`. -/
def placeOver (h : i ≤ j) (s : j.level.Quot) (v : ↥i.places) : j.PlacesAbove ι :=
  j.placeAt ι s ⟨v.val, h.2 v.property⟩

variable (ι) in
/-- Multiply the values of a function on the places of the larger index over each
place `w` of the smaller one. The product runs over the fibre of a representative
of `w` in the larger Galois group, so every place over `w` occurs as often as the
order of its stabilizer in the kernel of the projection. -/
def fiberProd (h : i ≤ j) : (j.PlacesAbove ι → Kˣ) →* (i.PlacesAbove ι → Kˣ) where
  toFun f w := ∏ s ∈ fibre h.1 (Quotient.out w.2 : i.level.Quot), f (placeOver h s w.1)
  map_one' := funext fun _ => Finset.prod_eq_one fun _ _ => rfl
  map_mul' _ _ := funext fun _ => Finset.prod_mul_distrib

theorem fiberProd_apply (h : i ≤ j) (f : j.PlacesAbove ι → Kˣ) (w : i.PlacesAbove ι) :
    fiberProd ι h f w =
      ∏ s ∈ fibre h.1 (Quotient.out w.2 : i.level.Quot), f (placeOver h s w.1) := rfl

theorem placeOver_mul_incl (h : i ≤ j) (s : j.level.Quot) (v : ↥i.places)
    (d : (j.atPlace ι v.val).Quot) :
    placeOver (ι := ι) h (s * j.incl ι v.val d) v = placeOver h s v :=
  placeAt_mul_incl (ι := ι) (i := j) s ⟨v.val, h.2 v.property⟩ d

/-- The product over the fibre of any representative of a place gives the same value. -/
theorem fiberProd_eq (h : i ≤ j) (f : j.PlacesAbove ι → Kˣ) (w : i.PlacesAbove ι)
    (q : i.level.Quot) (hq : (QuotientGroup.mk q : i.Above ι w.1.val) = w.2) :
    fiberProd ι h f w = ∏ s ∈ fibre h.1 q, f (placeOver h s w.1) := by
  classical
  rw [fiberProd_apply]
  have hw : (QuotientGroup.mk (Quotient.out w.2 : i.level.Quot) : i.Above ι w.1.val) =
      QuotientGroup.mk q := (QuotientGroup.out_eq' w.2).trans hq.symm
  obtain ⟨d, hd⟩ := QuotientGroup.eq.mp hw
  have hs : Function.Surjective (quotMap (Index.atPlace_le ι h w.1.val)) := by
    intro a
    induction a using QuotientGroup.induction_on with
    | H τ => exact ⟨QuotientGroup.mk τ, rfl⟩
  obtain ⟨d', rfl⟩ := hs d
  have hq' : q = (Quotient.out w.2 : i.level.Quot) * i.incl ι w.1.val
      (quotMap (Index.atPlace_le ι h w.1.val) d') := by
    rw [hd, mul_inv_cancel_left]
  refine Finset.prod_bij' (fun s _ => s * j.incl ι w.1.val d')
    (fun s _ => s * (j.incl ι w.1.val d')⁻¹) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    rw [mem_fibre] at hs ⊢
    rw [map_mul, Index.quotMap_incl ι h, hs, hq']
  · intro s hs
    rw [mem_fibre] at hs ⊢
    rw [map_mul, map_inv, Index.quotMap_incl ι h, hs, hq', mul_inv_cancel_right]
  · intro s _
    exact mul_inv_cancel_right s _
  · intro s _
    exact inv_mul_cancel_right s _
  · intro s _
    rw [placeOver_mul_incl]

/-- Functions differing by a constant have pushed values differing by a constant. -/
theorem ratios_fiberProd_congr (h : i ≤ j) {f g : j.PlacesAbove ι → Kˣ}
    (hfg : j.ratios ι f = j.ratios ι g) :
    i.ratios ι (fiberProd ι h f) = i.ratios ι (fiberProd ι h g) := by
  have hc (x y : j.PlacesAbove ι) : f x / g x = f y / g y := by
    have e := congrFun (congrFun hfg x) y
    change f x / f y = g x / g y at e
    rw [div_eq_div_iff_mul_eq_mul] at e ⊢
    rw [e, mul_comm]
  funext a b
  change fiberProd ι h f a / fiberProd ι h f b = fiberProd ι h g a / fiberProd ι h g b
  rw [div_eq_div_iff_mul_eq_mul]
  set x₀ : j.PlacesAbove ι := placeOver h 1 a.1
  have hq (w : i.PlacesAbove ι) : fiberProd ι h f w =
      fiberProd ι h g w * (f x₀ / g x₀) ^ (fibre h.1 (Quotient.out w.2 : i.level.Quot)).card := by
    rw [fiberProd_apply, fiberProd_apply, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [← hc, mul_div_cancel]
  rw [hq a, hq b, card_fibre h.1 (Quotient.out a.2 : i.level.Quot)
    (Quotient.out b.2 : i.level.Quot)]
  ac_rfl

variable (ι) in
/-- Kottwitz's map `p_{K/E}` on functions on the places modulo constants: the value at
a place of the smaller index is the product of the values at the places above it,
each counted with the order of its stabilizer in the kernel of the projection of
Galois groups. -/
def pushRatios (h : i ≤ j) : j.PlaceRatios ι →* i.PlaceRatios ι where
  toFun y := PlaceRatios.ofFunction (fiberProd ι h (MonoidHom.mem_range.mp y.property).choose)
  map_one' := by
    apply Subtype.ext
    change i.ratios ι (fiberProd ι h _) = 1
    rw [ratios_fiberProd_congr h ((MonoidHom.mem_range.mp (1 : j.PlaceRatios ι).property).choose_spec.trans
      (map_one (j.ratios ι)).symm), map_one, map_one]
  map_mul' x y := by
    apply Subtype.ext
    change i.ratios ι (fiberProd ι h _) =
      i.ratios ι (fiberProd ι h _) * i.ratios ι (fiberProd ι h _)
    rw [← map_mul, ← map_mul]
    apply ratios_fiberProd_congr h
    rw [map_mul, (MonoidHom.mem_range.mp (x * y).property).choose_spec,
      (MonoidHom.mem_range.mp x.property).choose_spec,
      (MonoidHom.mem_range.mp y.property).choose_spec]
    rfl

theorem pushRatios_ofFunction (h : i ≤ j) (f : j.PlacesAbove ι → Kˣ) :
    pushRatios ι h (PlaceRatios.ofFunction f) = PlaceRatios.ofFunction (fiberProd ι h f) := by
  apply Subtype.ext
  exact ratios_fiberProd_congr h
    (MonoidHom.mem_range.mp (PlaceRatios.ofFunction (ι := ι) (i := j) f).property).choose_spec

end Langlands.Endoscopy.Rigid.Global.Index
