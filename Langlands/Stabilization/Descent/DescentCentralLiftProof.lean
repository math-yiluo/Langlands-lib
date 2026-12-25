import Langlands.Stabilization.Descent.DescentCentralLift
import Langlands.Stabilization.Descent.DescentSelectionProof

/-! # Killing the adjoint cocycle by a change of representative -/

namespace Langlands.Stabilization.Descent

open Endoscopy.TwistedConjugacy Endoscopy.StableOrbit Endoscopy.LocalDuality DescentInclusion

universe u

namespace DescentInclusion

variable {Γ I G Z A : Type u} [Group Γ] [TopologicalSpace Γ] [Group I] [Group G]
  [MulDistribMulAction Γ I] [MulDistribMulAction Γ G] (D : DescentInclusion Γ I G)
  [CommGroup Z] [Group A] [MulDistribMulAction Γ Z] [MulDistribMulAction Γ A]

private theorem kill_adjoint (p : I →* A) (hp : ∀ (σ : Γ) (i : I), p (σ • i) = σ • p i)
    (hs : Function.Surjective p) (y : D.Y)
    (hy : mapH1 p hp (D.invClass y).val = neutral Γ A) :
    ∃ (a : I) (w : D.Y), w.val = D.j a * y.val ∧ D.doubleClass w = D.doubleClass y ∧
      ∀ σ, (D.cocycle w).val σ ∈ p.ker := by
  change Quotient.mk (cohomologySetoid Γ A) (mapCocycle p hp (D.cocycle y)) = neutral Γ A at hy
  obtain ⟨b, hb⟩ := Quotient.exact hy
  obtain ⟨i, rfl⟩ := hs b
  have h (σ : Γ) : D.j (i⁻¹ * (D.cocycle y).val σ * σ • i) =
      boundary Γ (D.j i⁻¹ * y.val) σ := by
    rw [map_mul, map_mul, D.equivariant, (descentDoubleClasses Γ I G D).1]
    simp only [map_inv, boundary, smul_inv', smul_mul']
    group
  let w : D.Y := ⟨D.j i⁻¹ * y.val, fun σ => ⟨_, h σ⟩⟩
  refine ⟨i⁻¹, w, rfl, ?_, ?_⟩
  · symm
    exact DoubleCoset.eq.mpr ⟨_, ⟨i⁻¹, rfl⟩, 1, (fixedGroup Γ G).one_mem,
      show w.val = D.j i⁻¹ * y.val * 1 from (mul_one _).symm⟩
  · intro σ
    have hw : (D.cocycle w).val σ = i⁻¹ * (D.cocycle y).val σ * σ • i :=
      D.inj (((descentDoubleClasses Γ I G D).1 w σ).trans (h σ).symm)
    change p ((D.cocycle w).val σ) = 1
    rw [hw, map_mul, map_mul, map_inv, hp]
    exact (hb σ).symm

private theorem central_equivariance (w : D.Y)
    (hc : ∀ σ, (D.cocycle w).val σ ∈ Subgroup.center I) (σ : Γ) (i : I) :
    σ • (w.val⁻¹ * D.j i * w.val) = w.val⁻¹ * D.j (σ • i) * w.val := by
  have he := congrArg D.j ((Subgroup.mem_center_iff.mp (hc σ)) (σ • i))
  rw [map_mul, map_mul, (descentDoubleClasses Γ I G D).1, boundary] at he
  calc
    _ = w.val⁻¹ * (w.val * (σ • w.val)⁻¹ * D.j (σ • i)) * (σ • w.val) := by
      rw [smul_mul', smul_mul', smul_inv', D.equivariant]
      group
    _ = _ := by rw [← he]; group

private theorem lift_cocycle (j : Z →* I) (hj : ∀ (σ : Γ) (z : Z), j (σ • z) = σ • j z)
    (hi : Function.Injective j) (w : D.Y) (hw : ∀ σ, (D.cocycle w).val σ ∈ j.range) :
    ∃ z : Cocycle Γ Z, IsLocallyConstant z.val ∧ ∀ σ, j (z.val σ) = (D.cocycle w).val σ := by
  choose f hf using hw
  have h (σ τ : Γ) : f (σ * τ) = f σ * σ • f τ := by
    apply hi
    rw [map_mul, hj, hf, hf, hf, (D.cocycle w).property]
  refine ⟨⟨f, h⟩, ?_, hf⟩
  apply IsLocallyConstant.desc f (D.j ∘ j) _ (D.inj.comp hi)
  have he : (D.j ∘ j) ∘ f = boundary Γ w.val := by
    funext σ
    exact (congrArg D.j (hf σ)).trans ((descentDoubleClasses Γ I G D).1 w σ)
  rw [he]
  exact (D.lc w.val).comp (fun g => w.val * g⁻¹)

end DescentInclusion

theorem descentCentralLift : DescentCentralLiftStatement := by
  intro Γ I G _ _ _ _ _ _ D W Δ J H _ _ _ _ _ _ E r K Z A _ _ _ _ j hj p hp
    hi hs hker hc B _ _ q l hl hq hsq hK hHasse S
  have hmeets := (descentSelection Γ I G D W Δ J H E r K).2.1
  have he := (descentDoubleClasses Γ I G D).2.1
  have hneut (y : D.Y) (hy : y ∈ S) : mapH1 p hp (D.invClass y).val = neutral Γ A := by
    apply hHasse (mapContinuousH1 p hp (D.invClass y))
    intro v
    have h : restrictClass (r v).ρ (r v).continuous (l v) (hl v)
        (mapContinuousH1 p hp (D.invClass y)) =
        mapContinuousH1 (q v) (hq v) ((r v).locI (D.invClass y)) := by
      apply Subtype.ext
      change Quotient.mk (cohomologySetoid (Δ v) (B v))
          (restrictCocycle (r v).ρ (l v) (hl v) (mapCocycle p hp (D.cocycle y))) =
        Quotient.mk _ (mapCocycle (q v) (hq v)
          (restrictCocycle (r v).ρ (r v).i (r v).hi (D.cocycle y)))
      exact congrArg (Quotient.mk _) (Subtype.ext (funext fun σ =>
        (hsq v ((D.cocycle y).val ((r v).ρ σ))).symm))
    obtain ⟨k, hk, hky⟩ := (hmeets v y).mp (hy v)
    rw [h, ← hky]
    change Quotient.mk (cohomologySetoid (Δ v) (B v))
      (mapCocycle (q v) (hq v) ((E v).cocycle k)) = neutral (Δ v) (B v)
    exact congrArg (Quotient.mk _) (Subtype.ext (funext (hK v k hk)))
  suffices h : ∀ y ∈ S, ∃ (a : I) (w : D.Y), w.val = D.j a * y.val ∧ w ∈ S ∧
      D.doubleClass w = D.doubleClass y ∧
      (∀ σ, (D.cocycle w).val σ ∈ Subgroup.center I) ∧
      ∃ z : Cocycle Γ Z, IsLocallyConstant z.val ∧
        ∀ σ, j (z.val σ) = (D.cocycle w).val σ by
    constructor
    · intro y hy
      obtain ⟨a, w, hw, hwS, hwy, hwc, hz⟩ := h y hy
      exact ⟨a, w, hw, hwS, hwy, hwc, D.central_equivariance w hwc, hz⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨_, w, _, _, hwy, _, z, hz, hjz⟩ := h y hy
      refine ⟨lcClass z hz, Eq.trans ?_ ((he w y).mpr hwy)⟩
      exact Subtype.ext (congrArg (Quotient.mk (cohomologySetoid Γ I))
        (show mapCocycle j hj z = D.cocycle w from Subtype.ext (funext hjz)))
  intro y hy
  obtain ⟨a, w, hw, hwy, hwk⟩ := D.kill_adjoint p hp hs y (hneut y hy)
  rw [hker] at hwk
  refine ⟨a, w, hw, ?_, hwy, fun σ => hc (hwk σ), D.lift_cocycle j hj hi w hwk⟩
  intro v
  rw [hmeets, (he w y).mpr hwy]
  exact (hmeets v y).mp (hy v)

end Langlands.Stabilization.Descent
