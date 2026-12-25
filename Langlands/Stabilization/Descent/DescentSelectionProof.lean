import Langlands.Stabilization.Descent.DescentSelection
import Langlands.Stabilization.Descent.DescentDoubleClassesProof

/-! # Restricting the boundary to the selected double classes -/

namespace Langlands.Stabilization.Descent

open Endoscopy.TwistedConjugacy Endoscopy.StableOrbit Endoscopy.LocalDuality

universe u

namespace DescentInclusion

variable {Γ Δ I J G H : Type u} [Group Γ] [Group Δ] [TopologicalSpace Γ]
  [TopologicalSpace Δ] [Group I] [Group J] [Group G] [Group H]
  [MulDistribMulAction Γ I] [MulDistribMulAction Δ J]
  [MulDistribMulAction Γ G] [MulDistribMulAction Δ H]
  {D : DescentInclusion Γ I G} {E : DescentInclusion Δ J H} (r : D.Localization E)

private theorem Localization.on_boundary (y : D.Y) :
    r.locI (D.invClass y) = E.invClass (r.localize y) := by
  apply Subtype.ext
  change Quotient.mk (cohomologySetoid Δ J) (restrictCocycle r.ρ r.i r.hi (D.cocycle y)) =
    Quotient.mk _ (E.cocycle (r.localize y))
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  funext σ
  apply E.inj
  change E.j (r.i ((D.cocycle y).val (r.ρ σ))) = E.j ((E.cocycle (r.localize y)).val σ)
  rw [r.square, (descentDoubleClasses Γ I G D).1, (descentDoubleClasses Δ J H E).1,
    boundary, map_mul, map_inv, r.hg]
  rfl

private theorem Localization.on_class (x : LocallyConstantH1 Γ I) :
    r.locG (mapContinuousH1 D.j D.equivariant x) =
      mapContinuousH1 E.j E.equivariant (r.locI x) := by
  obtain ⟨z, hz, he⟩ := x.property
  rw [show x = lcClass z hz from Subtype.ext he.symm]
  apply Subtype.ext
  change Quotient.mk (cohomologySetoid Δ H)
      (restrictCocycle r.ρ r.g r.hg (mapCocycle D.j D.equivariant z)) =
    Quotient.mk _ (mapCocycle E.j E.equivariant (restrictCocycle r.ρ r.i r.hi z))
  exact congrArg (Quotient.mk _) (Subtype.ext (funext fun σ => (r.square (z.val (r.ρ σ))).symm))

private theorem Localization.meets_iff (K : Set E.Y) (y : D.Y) :
    r.meets K y ↔ r.locI (D.invClass y) ∈ E.invClass '' K := by
  rw [r.on_boundary]
  have he := (descentDoubleClasses Δ J H E).2.1
  constructor
  · rintro ⟨k, hk, a, b, hb, h⟩
    exact ⟨k, hk, (he _ _).mpr (DoubleCoset.eq.mpr ⟨_, ⟨a, rfl⟩, b, hb, h⟩)⟩
  · rintro ⟨k, hk, h⟩
    obtain ⟨_, ⟨a, rfl⟩, b, hb, hy⟩ := DoubleCoset.eq.mp ((he _ _).mp h)
    exact ⟨k, hk, a, b, hb, hy⟩

private theorem base_neutral (E : DescentInclusion Δ J H) :
    (E.invClass E.base).val = neutral Δ J := by
  change Quotient.mk (cohomologySetoid Δ J) (E.cocycle E.base) = neutral Δ J
  apply Quotient.sound
  refine ⟨1, fun σ => ?_⟩
  change 1 = (1 : J)⁻¹ * (E.cocycle E.base).val σ * σ • (1 : J)
  apply E.inj
  simp [(descentDoubleClasses Δ J H E).1, boundary, base]

end DescentInclusion

theorem descentSelection : DescentSelectionStatement := by
  intro Γ I G _ _ _ _ _ _ D W Δ J H _ _ _ _ _ _ E r K inc S T
  obtain ⟨_, _, hrange, _, _, hreps⟩ := descentDoubleClasses Γ I G D
  have ht (x) (hx : x ∈ T) (v : W) :
      ((r v).locG (inc x)).val = neutral (Δ v) (H v) := by
    unfold inc
    rw [(r v).on_class]
    change (r v).locI x ∈ (E v).kernelSet
    rw [← (descentDoubleClasses (Δ v) (J v) (H v) (E v)).2.2.1]
    obtain ⟨k, _, h⟩ := hx v
    exact ⟨k, h⟩
  have hST (y : D.Y) : y ∈ S ↔ D.invClass y ∈ T :=
    forall_congr' fun v => (r v).meets_iff (K v) y
  have himage : D.invClass '' S = D.kernelSet ∩ T := by
    rw [← hrange]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, rfl⟩, (hST y).mp hy⟩
    · rintro ⟨⟨y, rfl⟩, hy⟩
      exact ⟨y, (hST y).mpr hy, rfl⟩
  refine ⟨fun v => (r v).on_boundary, fun v => (r v).meets_iff (K v), ht, himage, ?_⟩
  intro V A _ α B _ β P hα hG hV hinj hP C U
  have hTC : T = C := by
    ext x
    constructor
    · intro hx
      constructor
      · intro v hv
        have h := hx v
        rw [hV v hv, Set.image_singleton, Set.mem_singleton_iff] at h
        rw [h]
        exact DescentInclusion.base_neutral (E v)
      · intro v hv
        change β v ((r v).locI x) ∈ (P v : Set _)
        rw [← hP v hv]
        obtain ⟨k, hk, he⟩ := hx v
        exact ⟨k, hk, congrArg (β v) he⟩
    · intro hx v
      by_cases hv : v ∈ V
      · rw [hV v hv, Set.image_singleton, Set.mem_singleton_iff]
        exact Subtype.ext ((hx.1 v hv).trans (DescentInclusion.base_neutral (E v)).symm)
      · have h : β v ((r v).locI x) ∈ (P v : Set _) := hx.2 v hv
        rw [← hP v hv] at h
        obtain ⟨k, hk, he⟩ := h
        exact ⟨k, hk, hinj v hv he⟩
  have hcrit (x) (hx : x ∈ C) : (inc x).val = neutral Γ G ↔ α (inc x) = 1 :=
    ⟨hα _, fun h => hG _ h (ht x (hTC.symm ▸ hx))⟩
  have hU : D.invClass '' S = U := by
    rw [himage, hTC]
    ext x
    exact ⟨fun h => ⟨(hcrit x h.2).mp h.1, h.2⟩, fun h => ⟨(hcrit x h.2).mpr h.1, h.2⟩⟩
  exact ⟨hTC, hcrit, hU, fun R hi he => hU ▸ hreps S R hi he⟩

end Langlands.Stabilization.Descent
