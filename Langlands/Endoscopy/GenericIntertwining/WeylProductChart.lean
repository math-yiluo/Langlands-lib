import Langlands.Endoscopy.GenericIntertwining.WeylProductMeasure

/-! # Topological product coordinates on the Weyl quotient -/

noncomputable section
open MeasureTheory

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Langlands.Endoscopy.GenericIntertwining.WeylProductCoordinates

open QuotientIntegration

universe u

variable {G : Type u} [Group G] [TopologicalSpace G]
  {D E F : Parabolic G} {a : Lift D E} {b : Lift E F} {w : Lift D F}
  (c : WeylProductCoordinates a b) (p : LiftProduct a b w) (h : w.kernel ≤ b.kernel)

/-- After taking the second coset, its chosen representative can be
removed on the right. Undoing conjugation gives the first coordinate. -/
def firstRep (n : F.N) : E.N :=
  ⟨b.rep⁻¹ * ((n : G) * (c.v (Quotient.mk _ n) : G)⁻¹) * b.rep, by
    have hh := QuotientGroup.rightRel_apply.mp (Quotient.exact (c.section_v (Quotient.mk _ n)))
    change b.rep⁻¹ * ((n : G) * (c.v (Quotient.mk _ n) : G)⁻¹) * (b.rep⁻¹)⁻¹ ∈ E.N at hh
    rwa [inv_inv] at hh⟩

theorem firstRep_spec (n : F.N) :
    b.rep * (c.firstRep n : G) * b.rep⁻¹ * c.v (Quotient.mk _ n) = n := by
  simp only [firstRep]
  group

def pair (n : F.N) : a.domain × b.domain :=
  (Quotient.mk _ (c.firstRep n), Quotient.mk _ n)

include p h in
theorem pair_eq (m n : F.N) (hmn : QuotientGroup.rightRel w.kernel m n) :
    c.pair m = c.pair n := by
  have hr := QuotientGroup.rightRel_apply.mp hmn
  have he : (Quotient.mk _ m : b.domain) = Quotient.mk _ n :=
    Quotient.sound (QuotientGroup.rightRel_apply.mpr (h hr))
  refine Prod.ext (Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)) he
  change (c.firstRep n : G) * (c.firstRep m : G)⁻¹ ∈ movedRadical D.N a.rep
  apply (p.mem_moved _).mpr
  have heq : b.rep * ((c.firstRep n : G) * (c.firstRep m : G)⁻¹) * b.rep⁻¹ =
      (n : G) * (m : G)⁻¹ := by
    simp only [firstRep, he]
    group
  rw [heq]
  exact hr

include p in
theorem chart_pair (n : F.N) :
    c.chart w (c.pair n) = Quotient.mk _ n := by
  have hh := QuotientGroup.rightRel_apply.mp
    (Quotient.exact (c.section_u (Quotient.mk _ (c.firstRep n))))
  have hr : (c.firstRep n : G) * (c.u (Quotient.mk _ (c.firstRep n)) : G)⁻¹ ∈
      movedRadical D.N a.rep := hh
  apply Quotient.sound
  apply QuotientGroup.rightRel_apply.mpr
  change (n : G) * (b.rep * (c.u (Quotient.mk _ (c.firstRep n)) : G) * b.rep⁻¹ *
    c.v (Quotient.mk _ n))⁻¹ ∈ movedRadical D.N w.rep
  nth_rw 1 [← c.firstRep_spec n]
  convert (p.mem_moved _).mp hr using 1
  group

theorem pair_product (x : a.domain) (y : b.domain) :
    c.pair ⟨_, c.mem x y⟩ = (x,y) := by
  let n : F.N := ⟨_, c.mem x y⟩
  have he : (Quotient.mk _ n : b.domain) = y := by
    refine Eq.trans (b := Quotient.mk _ (c.v y)) ?_ (c.section_v y)
    symm
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    change b.rep⁻¹ * ((b.rep * (c.u x : G) * b.rep⁻¹ * c.v y) * (c.v y : G)⁻¹) *
      (b.rep⁻¹)⁻¹ ∈ E.N
    convert (c.u x).property using 1
    group
  have hx : c.firstRep n = c.u x := by
    apply Subtype.ext
    change b.rep⁻¹ * ((n : G) * (c.v (Quotient.mk _ n) : G)⁻¹) * b.rep = _
    rw [he]
    change b.rep⁻¹ * ((b.rep * (c.u x : G) * b.rep⁻¹ * c.v y) * (c.v y : G)⁻¹) * b.rep = _
    group
  change (Quotient.mk _ (c.firstRep n), (Quotient.mk _ n : b.domain)) = (x,y)
  rw [hx, c.section_u, he]

variable [IsTopologicalGroup G]

/-- Image of the part of a target radical lying in an ambient subgroup. -/
def patch (a : Lift D E) (K : Subgroup G) : Set a.domain :=
  leftQuotientMap a.kernel '' {n : E.N | (n : G) ∈ K}

theorem patch_open (a : Lift D E) (K : Subgroup G) (hK : IsOpen (K : Set G)) :
    IsOpen (patch a K) :=
  (leftQuotient_isOpenQuotientMap a.kernel).isOpenMap _
    (hK.preimage (continuous_subtype_val : Continuous (Subtype.val : E.N → G)))

omit [IsTopologicalGroup G] in
include p in
/-- When the second lift and both representative sections respect an
ambient subgroup, its quotient patch is exactly the image of a box. -/
theorem image_patch (K : Subgroup G) (hb : b.rep ∈ K)
    (hKu : ∀ x ∈ patch a K, (c.u x : G) ∈ K)
    (hKv : ∀ y ∈ patch b K, (c.v y : G) ∈ K) :
    c.chart w '' (patch a K ×ˢ patch b K) = patch w K := by
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨x,y⟩, ⟨hx,hy⟩, rfl⟩
    exact ⟨⟨_, c.mem x y⟩, K.mul_mem (K.mul_mem (K.mul_mem hb (hKu x hx))
      (K.inv_mem hb)) (hKv y hy), rfl⟩
  · rintro _ ⟨n, hn, rfl⟩
    have hy : (Quotient.mk _ n : b.domain) ∈ patch b K := ⟨n, hn, rfl⟩
    have hx : (c.firstRep n : G) ∈ K :=
      K.mul_mem (K.mul_mem (K.inv_mem hb) (K.mul_mem hn (K.inv_mem (hKv _ hy)))) hb
    exact ⟨c.pair n, ⟨⟨c.firstRep n, hx, rfl⟩, hy⟩, c.chart_pair p n⟩

/-- Nesting of the two intersection subgroups and continuous quotient
sections give a product homeomorphism on the single quotient. -/
def homeomorph (p : LiftProduct a b w) (h : w.kernel ≤ b.kernel)
    (hu : Continuous c.u) (hv : Continuous c.v) : a.domain × b.domain ≃ₜ w.domain where
  toFun := c.chart w
  invFun := Quotient.lift c.pair (c.pair_eq p h)
  left_inv := fun t => c.pair_product t.1 t.2
  right_inv := by
    intro z
    induction z using Quotient.inductionOn with
    | h n => exact c.chart_pair p n
  continuous_toFun := by
    apply (leftQuotient_isOpenQuotientMap w.kernel).continuous.comp
      (f := fun t : a.domain × b.domain => (⟨_, c.mem t.1 t.2⟩ : F.N))
    apply Continuous.subtype_mk
    fun_prop
  continuous_invFun := by
    apply Continuous.quotient_lift
    have hq := (leftQuotient_isOpenQuotientMap b.kernel).continuous
    have hf : Continuous c.firstRep := by
      apply Continuous.subtype_mk
      exact (continuous_const.mul (continuous_subtype_val.mul
        (continuous_subtype_val.comp (hv.comp hq)).inv)).mul continuous_const
    exact ((leftQuotient_isOpenQuotientMap a.kernel).continuous.comp hf).prodMk hq

variable [T2Space G] [LocallyCompactSpace G]
  [MeasurableSpace a.domain] [MeasurableSpace b.domain] [MeasurableSpace w.domain]
  [BorelSpace (a.domain × b.domain)] [BorelSpace w.domain]
  [MeasurableSpace F.N] [BorelSpace F.N]
  [MeasurableSpace w.kernel] [BorelSpace w.kernel]
  (μ : Measure a.domain) (ν : Measure b.domain)
  [SFinite μ] [SFinite ν] [(μ.prod ν).Regular]
  (κ : Measure w.kernel) [κ.IsHaarMeasure] [κ.Regular] [κ.IsMulRightInvariant]
  (ξ : Measure w.domain) [ξ.Regular]

include p h κ in
/-- It suffices to match the volume of the image of one box with the
product of its two volumes. -/
theorem measurePreserving_of_box (hu : Continuous c.u) (hv : Continuous c.v)
    (hμ : ∀ g : E.N, MeasurePreserving (rightTranslate a.kernel g) μ μ)
    (hν : ∀ g : F.N, MeasurePreserving (rightTranslate b.kernel g) ν ν)
    (hξ : ∀ g : F.N, MeasurePreserving (rightTranslate w.kernel g) ξ ξ)
    (A : Set a.domain) (B : Set b.domain) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h₀ : μ A * ν B ≠ 0) (hfin : μ A * ν B ≠ ⊤)
    (hvol : ξ (c.chart w '' (A ×ˢ B)) = μ A * ν B) :
    MeasurePreserving (c.chart w) (μ.prod ν) ξ := by
  let e := c.homeomorph p h hu hv
  have : ((μ.prod ν).map (c.chart w)).Regular := Measure.Regular.map e
  have hs : MeasurableSet (c.chart w '' (A ×ˢ B)) :=
    e.toMeasurableEquiv.measurableSet_image.mpr (hA.prod hB)
  refine c.measurePreserving_of_mass p μ ν κ ξ e.continuous.measurable hμ hν hξ _ hs
    (hvol ▸ h₀) (hvol ▸ hfin) ?_
  have hi : Function.Injective (c.chart w) := e.injective
  rw [Set.preimage_image_eq _ hi, Measure.prod_prod, hvol]

include p h κ in
/-- Unit volumes on the three quotient images cut out by one open
subgroup imply the exact product normalization. -/
theorem measurePreserving_of_unit [BorelSpace a.domain] [BorelSpace b.domain]
    (hu : Continuous c.u) (hv : Continuous c.v)
    (hμ : ∀ g : E.N, MeasurePreserving (rightTranslate a.kernel g) μ μ)
    (hν : ∀ g : F.N, MeasurePreserving (rightTranslate b.kernel g) ν ν)
    (hξ : ∀ g : F.N, MeasurePreserving (rightTranslate w.kernel g) ξ ξ)
    (K : Subgroup G) (hK : IsOpen (K : Set G)) (hb : b.rep ∈ K)
    (hKu : ∀ x ∈ patch a K, (c.u x : G) ∈ K)
    (hKv : ∀ y ∈ patch b K, (c.v y : G) ∈ K)
    (hm : μ (patch a K) = 1) (hn : ν (patch b K) = 1) (ht : ξ (patch w K) = 1) :
    MeasurePreserving (c.chart w) (μ.prod ν) ξ := by
  refine c.measurePreserving_of_box p h μ ν κ ξ hu hv hμ hν hξ _ _
    (patch_open a K hK).measurableSet (patch_open b K hK).measurableSet ?_ ?_ ?_
  · simp [hm, hn]
  · simp [hm, hn]
  · rw [c.image_patch p K hb hKu hKv, ht, hm, hn, one_mul]

end Langlands.Endoscopy.GenericIntertwining.WeylProductCoordinates
