import Langlands.Endoscopy.GlobalPacket.Exhaustion.LevelSlices
import Langlands.Global.AdelicL2CommonLevel

/-! # Level and common coefficient bound for separated approximants -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Stabilization.Global
open Langlands.Stabilization.Global.HeckeData

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
namespace LevelSlices

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] {H : HeckeData F G} {σ : HeckeData.Symmetries F G}

omit [IsAffine G.X.left] in
private theorem centre_one (hx : H.X = ⊥) (z : H.X) : z.val = 1 := by
  exact Subgroup.mem_bot.mp (show z.val ∈ (⊥ : Subgroup (AdelicGroupPoints F G)) from
    (show H.X ≤ ⊥ by rw [hx]) z.property)

open scoped Classical in
private theorem ordinary_outside (hx : H.X = ⊥)
    (L : ∀ p : FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p)))
    (S : Finset (FinitePlace F)) (x : AdelicGroupPoints F G) :
    H.outsideValue L S x =
      (if ∀ p ∉ S, atPlace F G (.inr p) x ∈ L p then (1 : ℂ) else 0) := by
  classical
  have e : (∃ z, H.OutsideShift L S x z) ↔ ∀ p ∉ S, atPlace F G (.inr p) x ∈ L p := by
    constructor
    · rintro ⟨z, -, -, hz⟩
      simpa only [centre_one hx z, inv_one, mul_one] using hz
    · intro hu
      exact ⟨1, by simpa [HeckeData.OutsideShift] using hu⟩
  unfold HeckeData.outsideValue
  split_ifs with h h' h'
  · have hz : h.choose = 1 := Subtype.ext (centre_one hx h.choose)
    simp [hz]
  · exact (h' (e.mp h)).elim
  · exact (h (e.mpr h')).elim
  · rfl

variable {X : HeckeStage F} {s : Symmetries F X.G} {S : Finset (FinitePlace F)}
  {v : ∀ p : FinitePlace F, X.D.localTests s (.inr p)}
local notation "A" => AdelicGroupPoints F X.G

private theorem sameWeight {x y : A}
    (h : ∀ p ∈ S, atPlace F X.G (.inr p) x = atPlace F X.G (.inr p) y)
    (h' : ∀ p ∉ S, atPlace F X.G (.inr p) x ∈ X.U.K p ↔ atPlace F X.G (.inr p) y ∈ X.U.K p) :
    finiteWeight X s S v x = finiteWeight X s S v y := by
  have he : (∀ p ∉ S, atPlace F X.G (.inr p) x ∈ X.U.K p) ↔
      ∀ p ∉ S, atPlace F X.G (.inr p) y ∈ X.U.K p :=
    ⟨fun hx p hp => (h' p hp).mp (hx p hp), fun hy p hp => (h' p hp).mpr (hy p hp)⟩
  simp only [finiteWeight, he]
  exact congrArg (· * _) (Finset.prod_congr rfl fun p hp => congrArg (v p).val (h p hp))

private theorem spliceWeight (i : NumberField.InfinitePlace F) (x y : A) :
    finiteWeight X s S v (splice (.inl i) x y) = finiteWeight X s S v y := by
  have he (p : FinitePlace F) : atPlace F X.G (.inr p) (splice (.inl i) x y) =
      atPlace F X.G (.inr p) y := by
    simp only [splice, awayPart, map_mul, map_inv,
      atPlace_ofPlace_of_ne F X.G (.inl i) (.inr p) (by simp), inv_one, one_mul]
  exact sameWeight (fun p _ => he p) (fun p _ => by rw [he])

private theorem sameInfinite {x y : A}
    (h : ∀ i, atPlace F X.G (.inl i) x = atPlace F X.G (.inl i) y) :
    infinite F X.G x = infinite F X.G y := by
  have e : ofFinite F X.G (finite F X.G (x * y⁻¹)) = x * y⁻¹ :=
    ofFinite_finite_of_atPlace_inl (fun i => by rw [map_mul, map_inv, h, mul_inv_cancel])
  have h' := congrArg (infinite F X.G) e
  rw [infinite_ofFinite, map_mul, map_inv] at h'
  exact mul_inv_eq_one.mp h'.symm

variable [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]

private theorem atLevel_of_weight (D : HeckeDiscrete X) (f : X.D.symmetric s)
    (a : A → ℂ) (ha : ∀ x y, infinite F X.G x = infinite F X.G y → a x = a y)
    (hf : ∀ x, f.val x = a x * finiteWeight X s S v x) : f.val ∈ X.Level S := by
  refine ⟨f.property.1, ?_⟩
  rintro k ⟨hk, hkS, hk'⟩ x
  rw [D.ordinary]
  change f.val (k * x) = f.val x ∧ f.val (x * k) = f.val x
  simp only [hf, ha (k * x) x (by rw [map_mul, hk, one_mul]),
    ha (x * k) x (by rw [map_mul, hk, mul_one])]
  constructor
  · apply congrArg (a x * ·)
    apply sameWeight
    · intro p hp; rw [map_mul, hkS p hp, one_mul]
    · intro p hp; rw [map_mul]; exact (X.U.K p).toSubgroup.mul_mem_cancel_left (hk' p hp)
  · apply congrArg (a x * ·)
    apply sameWeight
    · intro p hp; rw [map_mul, hkS p hp, mul_one]
    · intro p hp; rw [map_mul]; exact (X.U.K p).toSubgroup.mul_mem_cancel_right (hk' p hp)

end LevelSlices

open LevelSlices in
theorem levelSlices : LevelSlicesStatement := by
  intro h0 h1 h2 hp hs ha F _ _ X _ _ D s hk S v
  have sep : ∀ i, X.D.Separated (.inl i) := by
    intro i
    constructor
    · intro z w
      simp [splice, awayPart, centre_one D.central z, centre_one D.central w]
    · intro x y
      rw [D.ordinary]
      rfl
  constructor
  · rintro d g ⟨_, c, u, hu⟩
    refine atLevel_of_weight D g (fun x => (∏ i, (u i).val (atPlace F X.G (.inl i) x)) * c) ?_ hu
    intro x y h
    apply congrArg (· * c)
    apply Finset.prod_congr rfl
    intro i _
    apply congrArg (u i).val
    change atInfinitePlace F X.G i x = atInfinitePlace F X.G i y
    rw [atInfinitePlace_eq_atPlace_infinite, atInfinitePlace_eq_atPlace_infinite, h]
  rintro f ⟨u, hu⟩
  have hf (x) : f.val x = u.val (infinite F X.G x) * finiteWeight X s S v x := by
    rw [hu]
    simp only [restricted, ordinary_outside D.central, finiteWeight, mul_assoc]
  refine ⟨atLevel_of_weight D f (fun x => u.val (infinite F X.G x))
    (fun _ _ h => congrArg u.val h) hf, ?_⟩
  obtain ⟨b, hb⟩ := f.property.1.2.2.2
  obtain ⟨d, hd, approx⟩ := ha h0 h1 h2 hp hs X.D s D.central sep hk b
  let := b.finite
  let := d.finite
  let e : X.D.Bound := ⟨b.coeff ⊔ d.coeff, inferInstance, b.level, b.le⟩
  refine ⟨e, ⟨fun x => Submodule.mem_sup_left (hb.1 x),
    fun x => Submodule.mem_sup_left (hb.2.1 x), hb.2.2⟩, ?_⟩
  intro ε hε
  obtain ⟨g, hg, herr⟩ := approx (finiteWeight X s S v) spliceWeight f hb
    ⟨_, fun x y h => congrArg u.val (sameInfinite h), hf⟩ ε hε
  refine ⟨g, Submodule.span_mono ?_ hg, herr⟩
  rintro w ⟨hw, hw'⟩
  refine ⟨⟨fun x => Submodule.mem_sup_right (hw.1 x),
    fun x => Submodule.mem_sup_right (hw.2.1 x), ?_⟩, hw'⟩
  have he : e.level = d.level := hd.symm
  rw [he]
  exact hw.2.2

end Langlands.Endoscopy.GlobalPacket.Exhaustion
