import Langlands.Cohomology.KernelCocycleQuotient

/-! # Exactness of the multiplicative cohomology boundary -/

namespace Langlands.Cohomology.KernelCocycle

variable {Γ A B : Type*} [Group Γ] [CommGroup A] [CommGroup B]
  [MulDistribMulAction Γ A] [MulDistribMulAction Γ B]
  (f : A →* B) (hf : ∀ (σ : Γ) (x : A), f (σ • x) = σ • f x)

private theorem fixedImage_mem_range_iff (x : lifts Γ f) :
    fixedImage f x ∈ (mapFixed f hf).range ↔ boundary f hf x ∈ (coboundaries f hf).range := by
  constructor
  · rintro ⟨y, hy⟩
    have hfy : f y.val = f x.val := congrArg Subtype.val hy
    let z : f.ker := ⟨x.val / y.val, by
      change f (x.val / y.val) = 1
      rw [map_div, hfy, div_self']⟩
    refine ⟨z, Subtype.ext (funext fun σ => ?_)⟩
    change (x.val / y.val) / σ • (x.val / y.val) = x.val / σ • x.val
    rw [smul_div', y.property σ, div_div_div_cancel_right]
  · rintro ⟨z, hz⟩
    have hδ (σ : Γ) : z.val / σ • z.val = x.val / σ • x.val :=
      congrArg (fun c : cocycles Γ f => c.val σ) hz
    let y : fixed Γ A := ⟨x.val / z.val, fun σ => by
      rw [smul_div']
      apply div_eq_div_iff_mul_eq_mul.mpr
      simpa only [mul_comm z.val] using div_eq_div_iff_mul_eq_mul.mp (hδ σ)⟩
    refine ⟨y, Subtype.ext ?_⟩
    change f (x.val / z.val) = f x.val
    rw [map_div, show f z.val = 1 from z.property, div_one]

/-- The two quotient maps on the group of primitives are surjective with the same kernel. -/
theorem kernelCocycleQuotient : KernelCocycleQuotient f hf := by
  intro hfSurj h90
  let q := (QuotientGroup.mk' (mapFixed f hf).range).comp (fixedImage (Γ := Γ) f)
  let d := (QuotientGroup.mk' (coboundaries f hf).range).comp (boundary f hf)
  have hq : Function.Surjective q := by
    intro u
    obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective u
    obtain ⟨x, hx⟩ := hfSurj v.val
    refine ⟨⟨x, fun σ => ?_⟩, ?_⟩
    · rw [hx, v.property σ]
    · exact congrArg QuotientGroup.mk (Subtype.ext hx)
  have hd : Function.Surjective d := by
    intro u
    obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective u
    obtain ⟨x, hx⟩ := h90 c
    refine ⟨⟨x, fun σ => ?_⟩, ?_⟩
    · symm
      apply div_eq_one.mp
      rw [← hf σ x, ← map_div, hx σ, c.property.2 σ]
    · exact congrArg QuotientGroup.mk (Subtype.ext (funext hx))
  have hk : q.ker = d.ker := by
    ext x
    exact (QuotientGroup.eq_one_iff _).trans
      ((fixedImage_mem_range_iff f hf x).trans (QuotientGroup.eq_one_iff _).symm)
  let e := QuotientGroup.quotientKerEquivOfSurjective q hq
  let e' := QuotientGroup.quotientKerEquivOfSurjective d hd
  refine ⟨e.symm.trans ((QuotientGroup.quotientMulEquivOfEq hk).trans e'), fun x => ?_⟩
  change e' (QuotientGroup.quotientMulEquivOfEq hk (e.symm (e (QuotientGroup.mk x)))) = _
  rw [MulEquiv.symm_apply_apply, QuotientGroup.quotientMulEquivOfEq_mk]
  rfl

end Langlands.Cohomology.KernelCocycle
