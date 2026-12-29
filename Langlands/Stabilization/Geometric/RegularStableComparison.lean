import Langlands.Stabilization.Geometric.RegularHaarAssembly
import Langlands.Stabilization.Geometric.Descent.OrbitalSemisimple

/-! Detecting common regular orbital ratios from one stable sum. -/

noncomputable section
set_option autoImplicit false
open Langlands.Global
open scoped Classical CategoryTheory.MonObj

universe u
namespace Langlands.Stabilization.Geometric.DistributionBasis
open GeometricTests GlobalCentralTorus.Character
attribute [local instance] Component.pointTopology partTopology

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {V : Finset (Place F)} {ζ : W.Character}
    {T : GeometricTests ζ V} (B : DistributionBasis ζ V T)
    {δ : ζ.RegularStableClass V}

theorem regular_semisimple (c : ↥δ.orbits) {x : M.Points V} (hx : x ∈ c.val.val) :
    x ∈ (B.semisimple (B.orbital c.val)).val := by
  refine (B.orbitalPart c.val).mem_iff.mpr ⟨x.2,hx,?_⟩
  intro i
  refine ⟨(δ.regular c.val c.property x hx i).1.1,1,?_,Commute.one_right _,(mul_one _).symm⟩
  intro n ρ
  rw [map_one,Matrix.GeneralLinearGroup.coe_one,sub_self]
  exact ⟨1,pow_one _⟩

theorem regular_same_part (c d : ↥δ.orbits) : (B.orbital c.val).1 = (B.orbital d.val).1 := by
  obtain ⟨x,hx,h⟩ := HaarFamily.point_at_offset δ 1 c
  obtain ⟨y,hy,h'⟩ := HaarFamily.point_at_offset δ 1 d
  have hr : B.semisimple (B.orbital d.val) ∈ ζ.stablePart V (B.semisimple (B.orbital c.val)) :=
    ⟨x,y,B.regular_semisimple c hx,B.regular_semisimple d hy,
      HaarFamily.stable_at_offset δ c d hx hy (h.trans h'.symm)⟩
  exact (blockOf_eq (B.liesOver (B.orbital c.val))).symm.trans
    (part_eq_of_mem hr (B.liesOver (B.orbital d.val)))

/-- All the ordinary orbital vectors in a regular stable sum are independent. -/
theorem regular_independent (δ : ζ.RegularStableClass V) :
    LinearIndependent ℂ (fun c : ↥δ.orbits => B.invariant (B.orbital c.val)) := by
  obtain ⟨a,ha⟩ := δ.nonempty
  let p := (B.orbital a).1
  have ex (b : ↥δ.orbits) : ∃ j : B.gamma p, B.orbital b.val = ⟨p,j⟩ := by
    have hb : (B.orbital b.val).1 = p := B.regular_same_part b ⟨a,ha⟩
    generalize B.orbital b.val = e at hb ⊢
    obtain ⟨p',j⟩ := e
    change p' = p at hb
    subst p'
    exact ⟨j,rfl⟩
  choose j hj using ex
  have hi : Function.Injective j := by
    intro b c he
    apply Subtype.ext
    apply B.orbital.injective
    rw [hj b,hj c,he]
  have he : (fun c : ↥δ.orbits => B.invariant (B.orbital c.val)) =
      (B.U p).subtype ∘ B.A p ∘ j := by
    funext b
    rw [hj b]
    rfl
  rw [he]
  exact ((B.A p).linearIndependent.comp j hi).map' _ (Submodule.ker_subtype _)

private theorem coefficients {I X : Type*} [Fintype I] [Nonempty I]
    [AddCommGroup X] [Module ℂ X] (d : I → X →ₗ[ℂ] ℂ) (hd : LinearIndependent ℂ d)
    (r : I → ℂˣ) (hk : ∀ x, ∑ i, d i x = 0 → ∑ i, (r i : ℂ) * d i x = 0) :
    ∃ a : ℂˣ, ∀ i, r i = a := by
  let S := ∑ i, d i
  let R := ∑ i, (r i : ℂ) • d i
  have vanish (x : X) (h : S x = 0) : R x = 0 := by
    simp only [S,LinearMap.sum_apply] at h
    simpa only [R,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] using hk x h
  obtain ⟨i⟩ := ‹Nonempty I›
  have hS : ∃ y, S y ≠ 0 := by
    by_contra! he
    have h : ∑ j, (1 : ℂ) • d j = 0 := by
      simpa only [one_smul] using (show S = 0 from LinearMap.ext he)
    exact one_ne_zero (Fintype.linearIndependent_iff.mp hd _ h i)
  obtain ⟨y,hy⟩ := hS
  have hr : R = (R y / S y) • S := by
    apply LinearMap.ext
    intro x
    have h := vanish (x - (S x / S y) • y) (by rw [map_sub,map_smul,smul_eq_mul,
      div_mul_cancel₀ _ hy,sub_self])
    rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at h
    rw [LinearMap.smul_apply,smul_eq_mul,h]
    ring
  have he : (∑ j, ((r j : ℂ) - R y / S y) • d j) = 0 := by
    simp only [sub_smul,Finset.sum_sub_distrib,← Finset.smul_sum]
    exact sub_eq_zero.mpr hr
  have h (j) : (r j : ℂ) = R y / S y := sub_eq_zero.mp
    (Fintype.linearIndependent_iff.mp hd _ he j)
  exact ⟨r i,fun j => Units.ext ((h j).trans (h i).symm)⟩

/-- The measured stable sum vanishes whenever the specified basis sum at
this same regular class vanishes. -/
def RegularKernelAt (B : DistributionBasis ζ V T) (L : RegularLifts δ) : Prop :=
  ∀ f : T.space, B.regularStableSum δ f = 0 → ∑ c : ↥δ.orbits, L.value c f = 0

theorem regularKernelAt_iff (L : RegularLifts δ)
    (ho : ∀ c : ↥δ.orbits, B.HasOrbitalIntegral c.val) :
    B.RegularKernelAt L ↔ ∃ a : ℂˣ, ∀ c : ↥δ.orbits, B.OrbitalRatio c.val (L.measure c) a := by
  have hs (f : T.space) : B.regularStableSum δ f =
      ∑ c : ↥δ.orbits, B.invariant (B.orbital c.val) f := by
    rw [regularStableSum,LinearMap.sum_apply,← Finset.sum_attach δ.orbits]
    rfl
  constructor
  · intro hk
    have hm (c : ↥δ.orbits) : (⟨L.component c,(L.point c).val⟩ : M.Points V) ∈ c.val.val := by
      rw [← L.represents]
      exact W.mem_orbit _ _ _
    choose r hr using fun c => ((ho c).existsUnique (y := L.point c) (hm c) (L.measure c)).exists
    let : Nonempty ↥δ.orbits := ⟨⟨δ.nonempty.choose,δ.nonempty.choose_spec⟩⟩
    obtain ⟨a,ha⟩ := coefficients _ (B.regular_independent δ) r (by
      intro f hf
      have h := hk f ((hs f).trans hf)
      simpa only [RegularLifts.value,fun c => (hr c).value_eq f] using h)
    exact ⟨a,fun c => ha c ▸ hr c⟩
  · rintro ⟨a,ha⟩ f hf
    simp only [RegularLifts.value,fun c => (ha c).value_eq f,← Finset.mul_sum,← hs,hf,mul_zero]

variable {B}

theorem RegularKernelAt.transfer {P : HaarFamily W V} {L L' : RegularLifts δ}
    (hk : B.RegularKernelAt L) (ho : ∀ c : ↥δ.orbits, B.HasOrbitalIntegral c.val)
    (hm : ∀ c, P.At (L.measure c)) (hm' : ∀ c, P.At (L'.measure c)) :
    B.RegularKernelAt L' := by
  obtain ⟨a,ha⟩ := (B.regularKernelAt_iff L ho).mp hk
  exact (B.regularKernelAt_iff L' ho).mpr
    ⟨_,fun c => HaarFamily.ratio_at_offset c (hm c) (hm' c) (ha c)⟩

end Langlands.Stabilization.Geometric.DistributionBasis
