import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Relative log volumes of coordinate projections -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Langlands.KazhdanPatterson.ProjectedVolume

open MeasureTheory MeasureTheory.Measure Set
open scoped Classical
variable {ι A : Type*}
local notation "V" => ι → A

/-- Take the coordinates in `s` from `x` and the others from `y`. -/
def splice (s : Set ι) (x y : V) : V := fun i => if i ∈ s then x i else y i

def mix (s : Set ι) (X Y : Set (V)) : Set (V) := Set.image2 (splice s) X Y

def Splits (s : Set ι) (X : Set (V)) : Prop := ∀ x ∈ X, ∀ y ∈ X, splice s x y ∈ X

variable {s t : Set ι} {X Y : Set (ι → A)}

private theorem swap_swap (s : Set ι) (x y : V) : splice s (splice s x y) (splice s y x) = x := by
  ext i; by_cases h : i ∈ s <;> simp [splice,h]

theorem splits_mix (s : Set ι) (X Y : Set (V)) : Splits s (mix s X Y) := by
  rintro _ ⟨x,hx,y,_,rfl⟩ _ ⟨u,_,v,hv,rfl⟩
  exact ⟨x,hx,v,hv,by ext i; by_cases h : i ∈ s <;> simp [splice,h]⟩

theorem Splits.mix (hx : Splits s X) (hy : Splits s Y) (t : Set ι) : Splits s (mix t X Y) := by
  rintro _ ⟨x,hx',y,hy',rfl⟩ _ ⟨u,hu,v,hv,rfl⟩
  refine ⟨_,hx x hx' u hu,_,hy y hy' v hv,?_⟩
  ext i; by_cases h : i ∈ s <;> by_cases h' : i ∈ t <;> simp [splice,h,h']

variable [TopologicalSpace A]

private theorem cont_splice (s : Set ι) : Continuous (fun p : (V) × (V) => splice s p.1 p.2) := by
  apply continuous_pi
  intro i
  by_cases h : i ∈ s <;> simp only [splice,h,↓reduceIte] <;> fun_prop

variable [AddCommGroup A]

private def swap (s : Set ι) : ((V) × (V)) ≃ₜ+ ((V) × (V)) where
  toFun p := (splice s p.1 p.2, splice s p.2 p.1)
  invFun p := (splice s p.1 p.2, splice s p.2 p.1)
  left_inv p := Prod.ext (swap_swap s p.1 p.2) (swap_swap s p.2 p.1)
  right_inv p := Prod.ext (swap_swap s p.1 p.2) (swap_swap s p.2 p.1)
  map_add' x y := by ext i <;> by_cases h : i ∈ s <;> simp [splice,h]
  continuous_toFun := (cont_splice s).prodMk ((cont_splice s).comp continuous_swap)
  continuous_invFun := (cont_splice s).prodMk ((cont_splice s).comp continuous_swap)

/-- Nonempty compact open sets in the coordinate space. -/
def Box (X : Set (V)) : Prop := IsCompact X ∧ IsOpen X ∧ X.Nonempty

theorem Box.mix (hx : Box X) (hy : Box Y) (s : Set ι) : Box (mix s X Y) := by
  rw [ProjectedVolume.mix, ← image_prod]
  refine ⟨(hx.1.prod hy.1).image (cont_splice s), ?_, (hx.2.2.prod hy.2.2).image _⟩
  exact (isOpenMap_fst.comp (swap (A := A) s).toHomeomorph.isOpenMap) _ (hx.2.1.prod hy.2.1)

theorem Box.map (hx : Box X) (e : (V) ≃ₜ+ (V)) : Box (e '' X) :=
  ⟨hx.1.image e.continuous, e.toHomeomorph.isOpenMap _ hx.2.1, hx.2.2.image _⟩

omit [TopologicalSpace A] [AddCommGroup A] in
theorem Splits.map (hx : Splits s X) {e : (V) → (V)}
    (he : ∀ x y, e (splice s x y) = splice s (e x) (e y)) : Splits s (e '' X) := by
  rintro _ ⟨x,hx',rfl⟩ _ ⟨y,hy',rfl⟩
  exact ⟨_,hx x hx' y hy',he x y⟩

private theorem swap_preimage (hx : Splits s X) (hy : Splits s Y) :
    (swap s) ⁻¹' (X ×ˢ Y) = mix s X Y ×ˢ mix s Y X := by
  ext p
  change (splice s p.1 p.2 ∈ X ∧ splice s p.2 p.1 ∈ Y) ↔ _
  constructor
  · rintro ⟨hu,hv⟩
    exact ⟨⟨_,hu,_,hv,swap_swap _ _ _⟩,⟨_,hv,_,hu,swap_swap _ _ _⟩⟩
  · rcases p with ⟨u,v⟩
    rintro ⟨⟨x,hx',y,hy',rfl⟩,⟨z,hz,w,hw,rfl⟩⟩
    convert And.intro (hx _ hx' _ hw) (hy _ hz _ hy') using 2 <;>
      ext i <;> by_cases h : i ∈ s <;> simp [splice,h]

variable [Finite ι] [IsTopologicalAddGroup A] [LocallyCompactSpace A]
  [TopologicalSpace.PseudoMetrizableSpace A] [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]
  (μ : Measure (ι → A)) [IsAddHaarMeasure μ]

omit [Finite ι] [IsTopologicalAddGroup A] [LocallyCompactSpace A]
  [TopologicalSpace.PseudoMetrizableSpace A] [SecondCountableTopology A] [BorelSpace A] in
private theorem Box.mass (hx : Box X) : μ.real X ≠ 0 :=
  (ENNReal.toReal_pos (hx.2.1.measure_pos μ hx.2.2).ne' hx.1.measure_lt_top.ne).ne'

private theorem log_mix (hx : Box X) (hy : Box Y) (h : Splits s X) (k : Splits s Y) :
    Real.log (μ.real X) + Real.log (μ.real Y) =
      Real.log (μ.real (mix s X Y)) + Real.log (μ.real (mix s Y X)) := by
  let e := swap (A := A) s
  have he : e.trans e = ContinuousAddEquiv.refl _ := ContinuousAddEquiv.ext fun p =>
    Prod.ext (swap_swap s p.1 p.2) (swap_swap s p.2 p.1)
  have he' := congrArg addEquivAddHaarChar he
  rw [addEquivAddHaarChar_trans, addEquivAddHaarChar_refl] at he'
  have hc : addEquivAddHaarChar e = 1 := by
    have he'' : (addEquivAddHaarChar e : ℝ) ^ 2 = 1 := by rw [sq]; exact_mod_cast he'
    exact_mod_cast (sq_eq_one_iff.mp he'').resolve_right (by linarith [(addEquivAddHaarChar e).coe_nonneg])
  have hm := addEquivAddHaarChar_smul_preimage (μ.prod μ) (X := X ×ˢ Y) e
  rw [hc, one_smul, show e ⁻¹' (X ×ˢ Y) = _ from swap_preimage h k] at hm
  rw [← Real.log_mul (hx.mass μ) (hy.mass μ),
    ← Real.log_mul ((hx.mix hy s).mass μ) ((hy.mix hx s).mass μ),
    ← measureReal_prod_prod, ← measureReal_prod_prod, Measure.real, Measure.real, hm]

/-- Log volume of the `s`-projection relative to a reference box. -/
def relative (X Y : Set (V)) (s : Set ι) : ℝ :=
  Real.log (μ.real (mix s X Y)) - Real.log (μ.real Y)

omit [TopologicalSpace A] [AddCommGroup A] [Finite ι] [IsTopologicalAddGroup A] [LocallyCompactSpace A]
  [TopologicalSpace.PseudoMetrizableSpace A] [SecondCountableTopology A] [BorelSpace A] [IsAddHaarMeasure μ] in
theorem relative_empty (hx : X.Nonempty) (Y : Set (V)) : relative μ X Y ∅ = 0 := by
  have he : mix ∅ X Y = Y := by
    ext y
    constructor
    · rintro ⟨x,_,z,hz,rfl⟩
      rw [show splice ∅ x z = z by ext; simp [splice]]; exact hz
    · exact fun hy => ⟨_,hx.some_mem,_,hy,by ext; simp [splice]⟩
  rw [relative, he, sub_self]

section Sets
omit [TopologicalSpace A] [AddCommGroup A] [Finite ι] [IsTopologicalAddGroup A] [LocallyCompactSpace A]
   [TopologicalSpace.PseudoMetrizableSpace A] [SecondCountableTopology A]
  [MeasurableSpace A] [BorelSpace A] [IsAddHaarMeasure μ]

private theorem mix_inter (hy : Splits s Y) (X : Set (V)) (t : Set ι) :
    mix s (mix t X Y) Y = mix (t ∩ s) X Y := by
  ext v
  constructor
  · rintro ⟨_,⟨x,hx,y,hy',rfl⟩,z,hz,rfl⟩
    refine ⟨x,hx,_,hy _ hy' _ hz,?_⟩
    ext i; by_cases h : i ∈ s <;> by_cases k : i ∈ t <;> simp [splice,h,k]
  · rintro ⟨x,hx,y,hy',rfl⟩
    refine ⟨_,⟨x,hx,y,hy',rfl⟩,y,hy',?_⟩
    ext i; by_cases h : i ∈ s <;> by_cases k : i ∈ t <;> simp [splice,h,k]

private theorem mix_diff (hy : Splits s Y) (X : Set (V)) (t : Set ι) :
    mix s Y (mix t X Y) = mix (t \ s) X Y := by
  ext v
  constructor
  · rintro ⟨z,hz,_,⟨x,hx,y,hy',rfl⟩,rfl⟩
    refine ⟨x,hx,_,hy _ hz _ hy',?_⟩
    ext i; by_cases h : i ∈ s <;> by_cases k : i ∈ t <;> simp [splice,h,k]
  · rintro ⟨x,hx,y,hy',rfl⟩
    refine ⟨y,hy',_,⟨x,hx,y,hy',rfl⟩,?_⟩
    ext i; by_cases h : i ∈ s <;> by_cases k : i ∈ t <;> simp [splice,h,k]

end Sets

/-- Additivity over a cut respected by both boxes. -/
theorem relative_split (hx : Box X) (hy : Box Y) (h : Splits s X) (k : Splits s Y) (t : Set ι) :
    relative μ X Y t = relative μ X Y (t ∩ s) + relative μ X Y (t \ s) := by
  have he := log_mix μ (hx.mix hy t) hy (h.mix k t) k
  rw [mix_inter k, mix_diff k] at he
  unfold relative
  linarith

variable {Z : Set (ι → A)}

/-- Change the reference box through an intermediate box split along the cut. -/
theorem relative_trans (hx : Box X) (hy : Box Y) (hz : Box Z) (k : Splits s Y) :
    relative μ X Z s = relative μ X Y s + relative μ Y Z s := by
  have he := log_mix μ (hx.mix hz s) hy (splits_mix s X Z) k
  have hl : mix s (mix s X Z) Y = mix s X Y := by
    ext v
    constructor
    · rintro ⟨_,⟨x,hx',z,_,rfl⟩,y,hy',rfl⟩
      exact ⟨x,hx',y,hy',by ext i; by_cases h : i ∈ s <;> simp [splice,h]⟩
    · rintro ⟨x,hx',y,hy',rfl⟩
      exact ⟨_,⟨x,hx',_,hz.2.2.some_mem,rfl⟩,y,hy',by ext i; by_cases h : i ∈ s <;> simp [splice,h]⟩
  have hr : mix s Y (mix s X Z) = mix s Y Z := by
    ext v
    constructor
    · rintro ⟨y,hy',_,⟨x,_,z,hz',rfl⟩,rfl⟩
      exact ⟨y,hy',z,hz',by ext i; by_cases h : i ∈ s <;> simp [splice,h]⟩
    · rintro ⟨y,hy',z,hz',rfl⟩
      exact ⟨y,hy',_,⟨_,hx.2.2.some_mem,z,hz',rfl⟩,by ext i; by_cases h : i ∈ s <;> simp [splice,h]⟩
  rw [hl,hr] at he
  unfold relative
  linarith

/-- A continuous additive automorphism preserving the coordinate decomposition
scales both Haar volumes by the same factor. -/
theorem relative_map (hx : Box X) (hy : Box Y) (e : (V) ≃ₜ+ (V))
    (he : ∀ x y, e (splice s x y) = splice s (e x) (e y)) :
    relative μ (e '' X) (e '' Y) s = relative μ X Y s := by
  have hm : mix s (e '' X) (e '' Y) = e '' mix s X Y := by
    ext v
    constructor
    · rintro ⟨_,⟨x,hx',rfl⟩,_,⟨y,hy',rfl⟩,rfl⟩
      exact ⟨_,⟨x,hx',y,hy',rfl⟩,he x y⟩
    · rintro ⟨_,⟨x,hx',y,hy',rfl⟩,rfl⟩
      exact ⟨_,⟨x,hx',rfl⟩,_,⟨y,hy',rfl⟩,(he x y).symm⟩
  have hlog {U : Set (V)} (hU : Box U) : Real.log (μ.real (e '' U)) =
      Real.log (addEquivAddHaarChar e) + Real.log (μ.real U) := by
    have hmass := addEquivAddHaarChar_smul_preimage μ (X := e '' U) e
    rw [Set.preimage_image_eq _ e.injective] at hmass
    rw [Measure.real, ← hmass, ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.coe_toReal]
    refine Real.log_mul ?_ (hU.mass μ)
    exact_mod_cast (addEquivAddHaarChar_pos e).ne'
  rw [relative, hm, hlog (hx.mix hy s), hlog hy, relative]
  ring

end Langlands.KazhdanPatterson.ProjectedVolume
