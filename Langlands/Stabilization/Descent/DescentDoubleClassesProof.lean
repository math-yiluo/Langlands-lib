import Langlands.Stabilization.Descent.DescentDoubleClasses

/-! # The boundary invariant of a double class -/

namespace Langlands.Stabilization.Descent

open Endoscopy.TwistedConjugacy Endoscopy.StableOrbit Endoscopy.LocalDuality

namespace DescentInclusion

variable {Γ I G : Type*} [Group Γ] [TopologicalSpace Γ] [Group I] [Group G]
  [MulDistribMulAction Γ I] [MulDistribMulAction Γ G] (D : DescentInclusion Γ I G)

private theorem boundary_val (y : D.Y) (σ : Γ) :
    D.j ((D.cocycle y).val σ) = boundary Γ y.val σ :=
  (y.property σ).choose_spec

private theorem same_class (x y : D.Y) :
    D.invClass x = D.invClass y ↔ D.doubleClass x = D.doubleClass y := by
  rw [Subtype.ext_iff]
  change Quotient.mk (cohomologySetoid Γ I) (D.cocycle x) = Quotient.mk _ (D.cocycle y) ↔
    DoubleCoset.mk D.j.range (fixedGroup Γ G) x.val = DoubleCoset.mk _ _ y.val
  rw [Quotient.eq, DoubleCoset.eq]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨(D.j a)⁻¹, ⟨a⁻¹, map_inv _ _⟩, x.val⁻¹ * D.j a * y.val, ?_, by group⟩
    intro σ
    have h := congrArg D.j (ha σ)
    rw [D.boundary_val, map_mul, map_mul, map_inv, D.boundary_val, D.equivariant] at h
    unfold boundary at h
    calc
      σ • (x.val⁻¹ * D.j a * y.val) =
          x.val⁻¹ * D.j a * ((D.j a)⁻¹ * (x.val * (σ • x.val)⁻¹) * σ • D.j a) *
            (σ • y.val) := by rw [smul_mul', smul_mul', smul_inv']; group
      _ = x.val⁻¹ * D.j a * y.val := by rw [← h]; group
  · rintro ⟨_, ⟨a, rfl⟩, k, hk, hy⟩
    refine ⟨a⁻¹, fun σ => D.inj ?_⟩
    rw [D.boundary_val, map_mul, map_mul, D.boundary_val, D.equivariant, map_inv, map_inv]
    simp only [boundary, hy, smul_mul', hk σ, smul_inv']
    group

private theorem range_class : Set.range D.invClass = D.kernelSet := by
  ext t
  constructor
  · rintro ⟨y, rfl⟩
    change Quotient.mk (cohomologySetoid Γ G) (mapCocycle D.j D.equivariant (D.cocycle y)) =
      neutral Γ G
    apply Quotient.sound
    refine ⟨y.val, fun σ => ?_⟩
    change 1 = y.val⁻¹ * D.j ((D.cocycle y).val σ) * σ • y.val
    rw [D.boundary_val, boundary]
    group
  · intro ht
    obtain ⟨z, _, hz⟩ := t.property
    change mapH1 D.j D.equivariant t.val = neutral Γ G at ht
    rw [← hz] at ht
    change Quotient.mk (cohomologySetoid Γ G) (mapCocycle D.j D.equivariant z) =
      neutral Γ G at ht
    obtain ⟨y, hy⟩ := Quotient.exact ht
    have h (σ : Γ) : D.j (z.val σ) = boundary Γ y σ := by
      have hσ : 1 = y⁻¹ * D.j (z.val σ) * σ • y := hy σ
      calc
        D.j (z.val σ) = y * (y⁻¹ * D.j (z.val σ) * σ • y) * (σ • y)⁻¹ := by group
        _ = boundary Γ y σ := by rw [← hσ, mul_one, boundary]
    let w : D.Y := ⟨y, fun σ => ⟨z.val σ, h σ⟩⟩
    have hw : D.cocycle w = z := by
      apply Subtype.ext
      funext σ
      exact D.inj ((D.boundary_val w σ).trans (h σ).symm)
    refine ⟨w, Subtype.ext ?_⟩
    change Quotient.mk _ (D.cocycle w) = t.val
    rw [hw, hz]

end DescentInclusion

theorem descentDoubleClasses : DescentDoubleClassesStatement := by
  intro Γ I G _ _ _ _ _ _ D
  refine ⟨D.boundary_val, D.same_class, D.range_class, ?_⟩
  let f : Set.range D.doubleClass → D.kernelSet := fun q =>
    ⟨D.invClass q.property.choose, D.range_class ▸ Set.mem_range_self _⟩
  have hf (q : Set.range D.doubleClass) (y : D.Y) (h : D.doubleClass y = q.val) :
      (f q).val = D.invClass y :=
    (D.same_class _ _).mpr (q.property.choose_spec.trans h.symm)
  have hbij : Function.Bijective f := by
    constructor
    · intro p q he
      have h := (D.same_class p.property.choose q.property.choose).mp (congrArg Subtype.val he)
      exact Subtype.ext (p.property.choose_spec.symm.trans (h.trans q.property.choose_spec))
    · intro t
      obtain ⟨y, hy⟩ := show t.val ∈ Set.range D.invClass by rw [D.range_class]; exact t.property
      exact ⟨⟨_, y, rfl⟩, Subtype.ext ((hf _ y rfl).trans hy)⟩
  refine ⟨Equiv.ofBijective f hbij, fun y => hf _ y rfl, ?_⟩
  intro S R hinj himg
  refine ⟨?_, fun _ hx _ hy h => hinj hx hy ((D.same_class _ _).mp h), ?_⟩
  · intro x hx
    obtain ⟨y, hy, he⟩ := show D.doubleClass x ∈ D.doubleClass '' S by
      rw [← himg]
      exact ⟨x, hx, rfl⟩
    exact ⟨y, hy, (D.same_class _ _).mpr he⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, he⟩ := show D.doubleClass x ∈ D.doubleClass '' R by
      rw [himg]
      exact ⟨x, hx, rfl⟩
    exact ⟨y, hy, (D.same_class _ _).mpr he⟩

end Langlands.Stabilization.Descent
