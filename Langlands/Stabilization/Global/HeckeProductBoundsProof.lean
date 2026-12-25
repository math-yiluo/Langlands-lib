import Langlands.Stabilization.Global.HeckeProductBounds
import Mathlib.RingTheory.Finiteness.Subalgebra

/-! # Bounding both translations of products -/

noncomputable section
set_option autoImplicit false
open scoped Classical CategoryTheory.MonObj
open CategoryTheory AlgebraicGeometry
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data

namespace Langlands.Stabilization.Global

universe u i r k z j p w t y

private theorem products {idx Z : Type} (s : Finset idx) (V : idx → Submodule ℂ (Z → ℂ))
    (h : ∀ i, (V i).FG) : ∃ P : Submodule ℂ (Z → ℂ), P.FG ∧
      ∀ f : idx → Z → ℂ, (∀ i, f i ∈ V i) → (fun a => ∏ i ∈ s, f i a) ∈ P := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨_, Submodule.fg_span_singleton (1 : Z → ℂ), fun f _ => ?_⟩
    simp only [Finset.prod_empty]
    exact Submodule.subset_span (Set.mem_singleton _)
  | @insert i s hi ih =>
    obtain ⟨P, hP, hmem⟩ := ih
    refine ⟨V i * P, (h i).mul hP, fun f hf => ?_⟩
    simp only [Finset.prod_insert hi]
    exact Submodule.mul_mem_mul (hf i) (hmem f hf)

/-- Only functions in the given space with some level are used. -/
private theorem commonLevel {B : Type} [Group B] [TopologicalSpace B] (L : OpenSubgroup B)
    (V : Submodule ℂ (L → ℂ)) (hv : FiniteDimensional ℂ V) :
    ∃ U : OpenSubgroup B, ∀ f ∈ V, (∃ T : OpenSubgroup B, ∀ k : L, k.val ∈ T → f k = f 1) →
      ∀ k : L, k.val ∈ U → f k = f 1 := by
  let s : Set (L → ℂ) := {f | f ∈ V ∧ ∃ T : OpenSubgroup B, ∀ k : L, k.val ∈ T → f k = f 1}
  have hle : Submodule.span ℂ s ≤ V := Submodule.span_le.mpr fun _ h => h.1
  have hfg : (Submodule.span ℂ s).FG := Module.Finite.iff_fg.mp
    (FiniteDimensional.of_injective _ (Submodule.inclusion_injective hle))
  obtain ⟨t, hts, hst⟩ := (Submodule.fg_span_iff_fg_span_finset_subset s).mp hfg
  choose R hR using (fun f : t => (hts f.property).2)
  refine ⟨Finset.univ.inf R, fun f hf h k hk => ?_⟩
  have hm : f ∈ Submodule.span ℂ (t : Set (L → ℂ)) := hst ▸ Submodule.subset_span
    (show f ∈ s from ⟨hf, h⟩)
  clear hf h
  induction hm using Submodule.span_induction with
  | mem g hg => exact hR ⟨g, hg⟩ k ((Finset.inf_le (f := R) (Finset.mem_univ (⟨g, hg⟩ : t))) hk)
  | zero => rfl
  | add x y _ _ hx hy => simp only [Pi.add_apply, hx, hy]
  | smul a x _ hx => simp only [Pi.smul_apply, hx]

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]

namespace HeckeData

private theorem outside_translate (D : HeckeData F G)
    (L : ∀ p : FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p)))
    (S : Finset (FinitePlace F)) (x c : AdelicGroupPoints F G)
    (hc : ∀ p ∉ S, atPlace F G (.inr p) c ∈ L p) :
    D.outsideValue L S (c⁻¹ * x) = D.outsideValue L S x ∧
    D.outsideValue L S (x * c) = D.outsideValue L S x := by
  have cong (y : AdelicGroupPoints F G)
      (h : ∀ (z : D.X) p, p ∉ S → (atPlace F G (.inr p) (y * z.val⁻¹) ∈ L p ↔
        atPlace F G (.inr p) (x * z.val⁻¹) ∈ L p)) :
      D.outsideValue L S y = D.outsideValue L S x := by
    have he : D.OutsideShift L S y = D.OutsideShift L S x := by
      funext z
      apply propext
      exact and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun p =>
        forall_congr' (h z p)
    unfold outsideValue
    rw [he]
  constructor
  · apply cong
    intro z p hp
    rw [mul_assoc, map_mul, map_inv]
    exact mul_mem_cancel_left ((L p).inv_mem (hc p hp))
  · apply cong
    intro z p hp
    have hz : c * z.val⁻¹ = z.val⁻¹ * c :=
      Subgroup.mem_center_iff.mp (D.central (D.X.inv_mem z.property)) c
    rw [mul_assoc, hz, ← mul_assoc, map_mul]
    exact mul_mem_cancel_right (hc p hp)

end HeckeData

namespace FamilySystem.PositiveExpansion.Localization

variable {W : Type u} [Group W] [TopologicalSpace W]
  {D : HeckeData F G} {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
  {A : FamilySystem.{u,i,r} D L a} {E : PositiveExpansion.{u,i,r,k,z} A}
  {K : Localization.{u,i,r,j,p,w,t,y,k,z} E} {e : K.U} (C : K.CompactCoordinates e)
  (b : ∀ v, (K.system v).Bound)

local notation "G₀" => A.group e.val
local notation "Ad" => AdelicGroupPoints F G₀

include C in
private theorem translated {Z : Type} (idx : Z → Ad)
    (hm : ∀ v k, C.point v (atPlace F G₀ v.val (idx k)) ∈ (K.system v).K (K.loc v e))
    (ho : ∀ k p, p ∉ finitePlacesIn K.S → atPlace F G₀ (.inr p) (idx k) ∈ (K.B.target e).K p) :
    ∃ V : Submodule ℂ (Z → ℂ), FiniteDimensional ℂ V ∧
      ∀ X Y, K.assemble X Y → (∀ v, (b v).Contains (X v)) → ∀ x : Ad,
        (fun k => (A.member e.val Y).val ((idx k)⁻¹ * x)) ∈ V ∧
        (fun k => (A.member e.val Y).val (x * idx k)) ∈ V := by
  let φ (v : K.S) (k : Z) : (K.system v).K (K.loc v e) := ⟨_, hm v k⟩
  let M (v : K.S) := (b v).coeff (K.loc v e)
  let W (v : K.S) := (M v).map (LinearMap.funLeft ℂ ℂ (φ v))
  obtain ⟨V, hV, mul⟩ := products Finset.univ W
    (fun v => (Module.Finite.iff_fg.mp ((b v).finite _)).map _)
  refine ⟨V, Module.Finite.iff_fg.mpr hV, ?_⟩
  intro X Y hXY hb x
  let z v := C.point v (atPlace F G₀ v.val x)
  let f v := ((X v).val (K.loc v e)).val
  have mem (g : ∀ v, (K.system v).K (K.loc v e) → ℂ) (hg : ∀ v, g v ∈ M v) :
      (fun k => (∏ v, C.scale v * g v (φ v k)) *
        (A.H e.val).outsideValue (K.B.target e).K (finitePlacesIn K.S) x) ∈ V := by
    have h := mul (fun v k => C.scale v * g v (φ v k)) fun v =>
      (W v).smul_mem (C.scale v) (show (fun k => g v (φ v k)) ∈ W v from ⟨_, hg v, rfl⟩)
    convert V.smul_mem ((A.H e.val).outsideValue (K.B.target e).K (finitePlacesIn K.S) x) h using 1
    funext k
    exact mul_comm _ _
  have out := fun k => (A.H e.val).outside_translate (K.B.target e).K (finitePlacesIn K.S) x (idx k) (ho k)
  rw [(hXY.active e).value]
  constructor
  · convert mem (fun v u => f v (u.val⁻¹ * z v)) (fun v => (hb v _ (z v)).1) using 1
    funext k
    simp only [HeckeData.ProductAt.tensor, C.pull, map_mul, map_inv, (out k).1, f, z, φ]
  · convert mem (fun v u => f v (z v * u.val)) (fun v => (hb v _ (z v)).2) using 1
    funext k
    simp only [HeckeData.ProductAt.tensor, C.pull, map_mul, (out k).2, f, z, φ]

include C in
private theorem coordinateBound : ∃ d : (A.H e.val).Bound,
    ∀ X Y, K.assemble X Y → (∀ v, (b v).Contains (X v)) → (A.H e.val).HasBound d (A.member e.val Y).val := by
  have ho (k : (A.H e.val).K) (p : FinitePlace F) (_ : p ∉ finitePlacesIn K.S) :
      atPlace F G₀ (.inr p) (ofInfinite F G₀ k.val) ∈ (K.B.target e).K p := by
    have he : atPlace F G₀ (.inr p) (ofInfinite F G₀ k.val) = 1 := by
      change atFinitePlace F G₀ p _ = _
      rw [atFinitePlace_eq_finite, finite_ofInfinite, map_one]
      rfl
    rw [he]
    exact ((K.B.target e).K p).one_mem
  obtain ⟨V, hV, harch⟩ := translated C b (fun k : (A.H e.val).K => ofInfinite F G₀ k.val) C.arch ho
  obtain ⟨P, hP, hfin⟩ := translated C b (fun k : C.level => ofFinite F G₀ k.val) C.finite C.outside
  obtain ⟨U, hu⟩ := commonLevel _ P hP
  refine ⟨⟨V, hV, (C.level ⊓ U) ⊓ (A.H e.val).Kf, inf_le_right⟩, ?_⟩
  intro X Y hXY hb
  obtain ⟨d, hd⟩ := (A.member e.val Y).property.1.2.2.2
  refine ⟨fun x => (harch X Y hXY hb x).1, ?_, ?_, ?_⟩
  · intro x
    simp only [C.ordinary]
    exact (harch X Y hXY hb x).2
  · intro k hk x
    have h := hu _ (hfin X Y hXY hb x).1 ⟨d.level, by
      intro c hc
      simpa only [map_inv, OneMemClass.coe_one, map_one, inv_one, one_mul] using
        hd.2.2.1 c.val⁻¹ (d.level.inv_mem hc) x⟩ ⟨k, hk.1.1⟩⁻¹ (U.inv_mem hk.1.2)
    simpa only [InvMemClass.coe_inv, map_inv, inv_inv, OneMemClass.coe_one, map_one,
      inv_one, one_mul] using h
  · intro k hk x
    have h := hu _ (hfin X Y hXY hb x).2 ⟨d.level, by
      intro c hc
      simpa only [C.ordinary, OneMemClass.coe_one, map_one, mul_one] using
        hd.2.2.2 c.val hc x⟩ ⟨k, hk.1.1⟩ hk.1.2
    rw [C.ordinary]
    simpa only [OneMemClass.coe_one, map_one, mul_one] using h

end FamilySystem.PositiveExpansion.Localization

open FamilySystem.PositiveExpansion.Localization in
theorem heckeProductBounds : HeckeProductBoundsStatement := by
  intro F _ _ G _ W _ _ D L a A E K h b
  choose d hd using fun e => coordinateBound (Classical.choice (h e)) b
  refine ⟨⟨K.U, fun e he => d ⟨e, he⟩⟩, fun X Y hXY hb => ?_⟩
  exact ⟨hXY.inactive, fun e he => hd ⟨e, he⟩ X Y hXY hb⟩

end Langlands.Stabilization.Global
