import Langlands.Stabilization.Geometric.LocalWeightedLifts

/-! # Compact cuts preserving finitely many orbital values and a product support -/

noncomputable section
set_option autoImplicit false
open Set
open scoped Classical Pointwise
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open Langlands.Stabilization.Local Langlands.Stabilization.Local.HeightChart
open Langlands.TraceFormula.Ordinary

universe u v w s t

namespace Langlands.Stabilization.Geometric

variable {M : Type u} [Group M] [TopologicalSpace M] {Γ : Type t}

/-- Compact approximation at one distinguished place. Require exact agreement
on the indicated translates, no new nonzero values, and agreement on the
specified finite family of orbital arguments, including singular ones. -/
def CompactOrbitalCut {H : Type*} [AddCommGroup H] [Module ℂ H]
    (Z : Subgroup M) (r : H →ₗ[ℂ] (M → ℂ)) (o : H →ₗ[ℂ] (Γ → ℂ))
    (C : Submodule ℂ H) : Prop :=
  ∀ (f : H) (K : Set M), IsCompact K → ∀ T : Set Γ, T.Finite → ∃ g ∈ C,
    EqOn (r g) (r f) ((Z : Set M) * K) ∧ Function.support (r g) ⊆ Function.support (r f) ∧ EqOn (o g) (o f) T

variable [IsTopologicalGroup M] [T2Space M] [LocallyCompactSpace M] [TotallyDisconnectedSpace M]
    {B : Type v} [AddCommGroup B] {D : HeightChart M B} {ι : Type w} {Y : Type s}
    [TopologicalSpace Y] {Z : Subgroup M} {ζ : Z →* Circle}

/-- The compactly supported modulo centre subspace of the almost compact tests. -/
def compactPart (D : HeightChart M B) (Z : Subgroup M) (ζ : Z →* Circle) :
    Submodule ℂ (centralAc D Z ζ) :=
  (centralCompact D Z ζ).comap (centralAc D Z ζ).subtype

/-- Cut to the central saturation of a set of heights. -/
def saturatedCut (D : HeightChart M B) (Z : Subgroup M) (ζ : Z →* Circle) (T : Set B) :
    Module.End ℂ (centralAc D Z ζ) :=
  LinearMap.codRestrict (centralAc D Z ζ)
    ((acCutLinear D ((centralSaturation D Z id T).indicator 1)).comp (centralAc D Z ζ).subtype)
    (fun φ => acCut_mem_centralAc D Z ζ _ (isCentralInvariant_indicator D Z
      (add_mem_centralSaturation_iff D Z id T)) φ.property)

variable (φ : centralAc D Z ζ) {T : Set B}

theorem saturatedCut_apply (T : Set B) (x : M) :
    (saturatedCut D Z ζ T φ).val.val x =
      (centralSaturation D Z id T).indicator (1 : B → ℂ) (D.height x) * φ.val.val x := rfl

theorem saturatedCut_mem (hT : T.Finite) : saturatedCut D Z ζ T φ ∈ compactPart D Z ζ := by
  refine mem_centralCompact.mpr ⟨(saturatedCut D Z ζ T φ).property, ?_⟩
  let K := ⋃ y ∈ T, tsupport φ.val.val ∩ D.height ⁻¹' {y}
  have hK : IsCompact K := hT.isCompact_biUnion fun y _ =>
    isCompact_tsupport_inter_heightFibre D φ.val y
  refine ⟨K, hK, fun x hx => ?_⟩
  have hloc : IsLocallyConstant D.height := D.loc.comp fun a => D.origin + a
  have hs : tsupport (saturatedCut D Z ζ T φ).val.val ⊆
      tsupport φ.val.val ∩ D.height ⁻¹' centralSaturation D Z id T := by
    apply closure_minimal _ ((isClosed_tsupport _).inter
      (show IsClosed (D.height ⁻¹' centralSaturation D Z id T) from
        ⟨hloc (centralSaturation D Z id T)ᶜ⟩))
    intro g hg
    rw [Function.mem_support, saturatedCut_apply] at hg
    exact ⟨subset_tsupport _ (right_ne_zero_of_mul hg),
      show D.height g ∈ centralSaturation D Z id T from
        Set.mem_of_indicator_ne_zero (left_ne_zero_of_mul hg)⟩
  obtain ⟨hx', z, hz⟩ := hs hx
  refine ⟨(z⁻¹ : Z).val, (z⁻¹ : Z).property, z.val * x, Set.mem_iUnion₂.mpr
    ⟨D.height (z.val * x), ?_, mul_mem_tsupport (mem_centralAc.mp φ.property) z hx', rfl⟩, ?_⟩
  · rw [height_mul_left]
    exact hz
  · simp

theorem centralCut_saturatedCut {y : B} (hy : y ∈ T) :
    centralCut D Z ζ y (saturatedCut D Z ζ T φ) = centralCut D Z ζ y φ := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change (centralSaturation D Z id {y}).indicator (1 : B → ℂ) (D.height x) *
    (saturatedCut D Z ζ T φ).val.val x =
    (centralSaturation D Z id {y}).indicator (1 : B → ℂ) (D.height x) * φ.val.val x
  by_cases h : D.height x ∈ centralSaturation D Z id {y}
  · obtain ⟨z, hz⟩ := h
    have ht : D.height x ∈ centralSaturation D Z id T := ⟨z, (show
      id (D.height x + D.linear (Additive.ofMul z.val)) = y from hz).symm ▸ hy⟩
    rw [saturatedCut_apply, Set.indicator_of_mem ht, Pi.one_apply, one_mul]
  · rw [Set.indicator_of_notMem h, zero_mul]
    exact (zero_mul _).symm

variable (O : OrbitalChart D ι) (S : Set ι) (p : S → Y) (hY : Y → B) (pt : Γ → Y)
    (dual : ∀ γ, geometricAt (centralCompactTests O Z ζ S) (classFilter p (pt γ)))

theorem acOrbital_saturatedCut {γ : Γ} (hγ : hY (pt γ) ∈ T) :
    acOrbital O Z ζ S p hY pt dual (saturatedCut D Z ζ T φ) γ =
      acOrbital O Z ζ S p hY pt dual φ γ := by
  exact congrArg (fun f => (dual γ).val ((centralCompactTests O Z ζ S).classOf f))
    (centralCut_saturatedCut φ hγ)

theorem compactOrbitalCut_ac : CompactOrbitalCut (H := ↥(centralAc D Z ζ)) (Γ := Γ)
    Z (D.ac.subtype.comp (centralAc D Z ζ).subtype)
    (acOrbital O Z ζ S p hY pt dual) (compactPart D Z ζ) := by
  intro f K hK U hU
  let A := D.height '' K ∪ (hY ∘ pt) '' U
  have hA : A.Finite := (finite_height_image D hK).union (hU.image _)
  refine ⟨saturatedCut D Z ζ A f, saturatedCut_mem f hA, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, x, hx, rfl⟩
    have h : D.height (z * x) ∈ centralSaturation D Z id A := by
      rw [height_mul_left, add_mem_centralSaturation_iff D Z id A (⟨z, hz⟩ : Z)]
      refine ⟨1, ?_⟩
      simpa using (show D.height x ∈ A from Or.inl ⟨x, hx, rfl⟩)
    change (saturatedCut D Z ζ A f).val.val (z * x) = f.val.val (z * x)
    rw [saturatedCut_apply, Set.indicator_of_mem h, Pi.one_apply, one_mul]
  · intro x hx
    exact right_ne_zero_of_mul (show (centralSaturation D Z id A).indicator (1 : B → ℂ)
      (D.height x) * f.val.val x ≠ 0 from hx)
  · intro γ hγ
    exact acOrbital_saturatedCut f O S p hY pt dual (Or.inr ⟨γ, hγ, rfl⟩)

end Langlands.Stabilization.Geometric
