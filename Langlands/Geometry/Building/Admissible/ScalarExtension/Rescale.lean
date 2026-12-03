import Langlands.Geometry.Building.KPBuilding
import Langlands.Geometry.Building.RootDatumValuationGaloisAction

/-! # Positive rescaling of root valuations and apartments -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
open Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

private def scaleDepth (c : ℝ) : WithTop ℝ → WithTop ℝ :=
  WithTop.map (c * ·)

@[simp] private theorem scaleDepth_top (c : ℝ) : scaleDepth c ⊤ = ⊤ := rfl

@[simp] private theorem scaleDepth_coe (c x : ℝ) :
    scaleDepth c (x : WithTop ℝ) = ((c * x : ℝ) : WithTop ℝ) := rfl

private theorem scaleDepth_add (c : ℝ) (x y : WithTop ℝ) :
    scaleDepth c (x + y) = scaleDepth c x + scaleDepth c y := by
  cases x using WithTop.recTopCoe <;> cases y using WithTop.recTopCoe <;>
    simp only [WithTop.top_add, WithTop.add_top, scaleDepth_top, ← WithTop.coe_add,
      scaleDepth_coe, mul_add]

private theorem scaleDepth_le_iff {c : ℝ} (hc : 0 < c) (x y : WithTop ℝ) :
    scaleDepth c x ≤ scaleDepth c y ↔ x ≤ y := by
  cases x using WithTop.recTopCoe <;> cases y using WithTop.recTopCoe <;>
    simp only [scaleDepth_top, scaleDepth_coe, le_top, WithTop.not_top_le_coe,
      WithTop.coe_le_coe, mul_le_mul_iff_right₀ hc]

private theorem scaleDepth_injective {c : ℝ} (hc : 0 < c) :
    Function.Injective (scaleDepth c) := by
  intro x y he
  exact le_antisymm ((scaleDepth_le_iff hc x y).mp he.le)
    ((scaleDepth_le_iff hc y x).mp he.ge)

section

variable {k : Type u} [Field k] {S : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))}
  {i : S.toGrp ⟶ G} {ω : kˣ → ℝ} {φ : RootFunctionFamily S G} {c : ℝ}

/-- Multiply every finite root value by `c`, retaining the value at infinity. -/
def RootFunctionFamily.rescale (c : ℝ) (φ : RootFunctionFamily S G) :
    RootFunctionFamily S G :=
  ⟨fun a g => scaleDepth c (φ a g)⟩

private theorem rescale_apply (c : ℝ) (φ : RootFunctionFamily S G) (a : characterLattice S)
    (g : rationalPoints G) : φ.rescale c a g = scaleDepth c (φ a g) := rfl

theorem RootFunctionFamily.rescale_injective (hc : 0 < c) :
    Function.Injective (RootFunctionFamily.rescale (S := S) (G := G) c) := by
  intro φ ψ h
  ext a g
  exact scaleDepth_injective hc (congrArg (fun f : RootFunctionFamily S G => f a g) h)

theorem RootFunctionFamily.rescale_vadd (c : ℝ) (w : V S) (φ : RootFunctionFamily S G) :
    (w +ᵥ φ).rescale c = (c • w) +ᵥ φ.rescale c := by
  ext a g
  simp only [rescale_apply, RootFunctionFamily.vadd_apply, scaleDepth_add, scaleDepth_coe,
    map_smul, smul_eq_mul]

theorem RootFunctionFamily.rescale_smul [Mono i.hom.hom.left] (c : ℝ) (n : normalizerPoints i)
    (φ : RootFunctionFamily S G) : (n • φ).rescale c = n • φ.rescale c := rfl

private theorem rootFiltration_rescale (hc : 0 < c) (a : characterLattice S) (r : ℝ) :
    rootFiltration i (φ.rescale c) a (c * r) = rootFiltration i φ a r := by
  ext g
  exact and_congr_right (fun _ => scaleDepth_le_iff hc (r : WithTop ℝ) (φ a g))

variable [IsAffineHom G.X.hom]

/-- Rescaling the root function scales the split-torus order by the same factor. -/
theorem IsSplitTorusCompatible.rescale (h : IsSplitTorusCompatible i ω φ) :
    IsSplitTorusCompatible i (fun s => c * ω s) (φ.rescale c) := by
  intro a ha s g hg
  rw [rescale_apply, h a ha s g hg, scaleDepth_add, scaleDepth_coe, rescale_apply, mul_neg]

variable [Mono i.hom.hom.left]

/-- Positive rescaling preserves the valuation axioms. -/
theorem IsRootDatumValuation.rescale (h : IsRootDatumValuation i φ) (hc : 0 < c) :
    IsRootDatumValuation i (φ.rescale c) where
  eq_top_of_not_mem_roots a ha g := by
    rw [rescale_apply, h.eq_top_of_not_mem_roots a ha g, scaleDepth_top]
  eq_top_of_not_mem a ha g hg := by
    rw [rescale_apply, h.eq_top_of_not_mem a ha g hg, scaleDepth_top]
  three_le_encard a ha := by
    change 3 ≤ ((scaleDepth c ∘ φ a) '' rootGroupPoints i a).encard
    rw [Set.image_comp, (scaleDepth_injective hc).encard_image]
    exact h.three_le_encard a ha
  one_mem a ha r := by
    have he : c * (r / c) = r := by field_simp
    rw [← he, rootFiltration_rescale hc]
    exact h.one_mem a ha _
  mul_mem a ha r g g' hg hg' := by
    have he : c * (r / c) = r := by field_simp
    rw [← he, rootFiltration_rescale hc] at hg hg' ⊢
    exact h.mul_mem a ha _ g g' hg hg'
  inv_mem a ha r g hg := by
    have he : c * (r / c) = r := by field_simp
    rw [← he, rootFiltration_rescale hc] at hg ⊢
    exact h.inv_mem a ha _ g hg
  eq_top_iff a ha g hg := by
    rw [rescale_apply, ← scaleDepth_top c, (scaleDepth_injective hc).eq_iff]
    exact h.eq_top_iff a ha g hg
  reflection a ha n hn := by
    obtain ⟨d, hd⟩ := h.reflection a ha n hn
    refine ⟨c * d, fun g hg hg1 => ?_⟩
    rw [rescale_apply, hd g hg hg1, scaleDepth_add, scaleDepth_coe, rescale_apply]
  commutator a ha b hb hab r s := by
    have hr : r = c * (r / c) := by field_simp
    have hs : s = c * (s / c) := by field_simp
    rw [hr, hs, rootFiltration_rescale hc, rootFiltration_rescale hc]
    have he (p q : ℕ) :
        (p : ℝ) * (c * (r / c)) + (q : ℝ) * (c * (s / c)) =
          c * ((p : ℝ) * (r / c) + (q : ℝ) * (s / c)) := by ring
    simp only [he, rootFiltration_rescale hc]
    exact h.commutator a ha b hb hab _ _
  double a ha h2a g hg := by
    rw [rescale_apply, h.double a ha h2a g hg, two_nsmul, two_nsmul, scaleDepth_add,
      rescale_apply]
  opposite a ha g hg hg1 g' hg' g'' hg'' hn := by
    rw [rescale_apply, rescale_apply, ← scaleDepth_add, h.opposite a ha g hg hg1 g' hg' g'' hg'' hn]
    rw [← WithTop.coe_zero, scaleDepth_coe, mul_zero]

namespace KPApartmentData

/-- The apartment class for the scaled order, obtained by rescaling its root values. -/
def rescale (D : KPApartmentData i ω) (c : ℝ) (hc : 0 < c) :
    KPApartmentData i (fun s => c * ω s) where
  carrier := RootFunctionFamily.rescale c '' D.carrier
  exists_eq_orbit := by
    obtain ⟨φ, hφ, hω, hD⟩ := D.exists_eq_orbit
    refine ⟨φ.rescale c, hφ.rescale hc, hω.rescale, ?_⟩
    rw [hD]
    ext ψ
    constructor
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      exact ⟨c • w, (RootFunctionFamily.rescale_vadd c w φ).symm⟩
    · rintro ⟨w, rfl⟩
      refine ⟨(c⁻¹ • w) +ᵥ φ, AddAction.mem_orbit _ _, ?_⟩
      rw [RootFunctionFamily.rescale_vadd, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  smul_mem n _ := by
    rintro ⟨φ, hφ, rfl⟩
    exact ⟨n • φ, D.smul_mem n _ hφ, RootFunctionFamily.rescale_smul c n φ⟩

/-- The apartment point with scaled root values. -/
def rescalePoint {D : KPApartmentData i ω} (hc : 0 < c) (x : D.Apartment) :
    (D.rescale c hc).Apartment :=
  ⟨x.val.rescale c, ⟨x.val, x.mem, rfl⟩⟩

@[simp] theorem rescalePoint_val {D : KPApartmentData i ω} (hc : 0 < c) (x : D.Apartment) :
    (rescalePoint hc x).val = x.val.rescale c := rfl

theorem rescalePoint_injective {D : KPApartmentData i ω} (hc : 0 < c) :
    Function.Injective (rescalePoint (D := D) hc) :=
  fun _ _ h => Apartment.ext (RootFunctionFamily.rescale_injective hc (congrArg Apartment.val h))

theorem rescalePoint_smul {D : KPApartmentData i ω} (hc : 0 < c) (n : normalizerPoints i)
    (x : D.Apartment) : rescalePoint hc (n • x) = n • rescalePoint hc x := by
  apply Apartment.ext
  exact RootFunctionFamily.rescale_smul c n x.val

theorem sharpFixer_rescalePoint (D : KPApartmentData i ω) (hc : 0 < c) (x : D.Apartment) :
    (D.rescale c hc).sharpFixer {rescalePoint hc x} = D.sharpFixer {x} := by
  have hroot (a : relativeRoots i) :
      (D.rescale c hc).rootFixer a {rescalePoint hc x} = D.rootFixer a {x} := by
    rw [rootFixer_singleton, rootFixer_singleton]
    apply Subgroup.ext
    intro g
    change g ∈ rootFiltration i (x.val.rescale c) a 0 ↔ g ∈ rootFiltration i x.val a 0
    simpa only [mul_zero] using Set.ext_iff.mp (rootFiltration_rescale (φ := x.val) hc a 0) g
  simp only [sharpFixer, hroot]

end KPApartmentData

end

theorem RootFunctionFamily.rescale_galoisAction {k ℓ : Type u} [Field k] [Field ℓ] [Algebra k ℓ]
    (T : CommGroupScheme (Spec (CommRingCat.of k)))
    (G : GroupScheme (Spec (CommRingCat.of k))) (σ : ℓ ≃ₐ[k] ℓ)
    (φ : RootFunctionFamily ((CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj T)
      (baseChanged k ℓ G)) (c : ℝ) :
    (RootFunctionFamily.galoisAction k ℓ T G σ φ).rescale c =
      RootFunctionFamily.galoisAction k ℓ T G σ (φ.rescale c) := rfl

end Langlands.Geometry.Building
