import Langlands.Endoscopy.SimultaneousTransfer.Elliptic

noncomputable section
namespace Langlands.Endoscopy.SimultaneousTransfer.Diagram

universe u v w z
variable (D : Diagram.{u,v,w}) (T : D.source.Q →ₗ[ℂ] D.Elliptic)

/-- Linear data in the descent argument at one elliptic semisimple class.
The operators on the source include restriction back to the descent neighborhoods.
The Fourier comparison is imposed only after passing to target germs. -/
structure FourierDescent where
  Y : Type w
  I : Type w
  [sourceFinite : Fintype Y]
  [targetFinite : Fintype I]
  A : Y → Type z
  B : I → Type z
  G : I → Type z
  [addA : ∀ y, AddCommGroup (A y)]
  [modA : ∀ y, Module ℂ (A y)]
  [addB : ∀ i, AddCommGroup (B i)]
  [modB : ∀ i, Module ℂ (B i)]
  [addG : ∀ i, AddCommGroup (G i)]
  [modG : ∀ i, Module ℂ (G i)]
  source : Submodule ℂ D.source.Q
  cusp : source ≤ D.cuspidal
  down : source →ₗ[ℂ] (∀ y, A y)
  admissible : Submodule ℂ (∀ y, A y)
  image : LinearMap.range down = admissible
  stable : ∀ i, D.Elliptic →ₗ[ℂ] B i
  germ : ∀ i, B i →ₗ[ℂ] G i
  transfer : ∀ i y, A y →ₗ[ℂ] B i
  coeff : I → Y → ℂˣ
  descent : ∀ (x : source) i, stable i (T x.val) =
    ∑ y, (coeff i y : ℂ) • transfer i y (down x y)
  hatA : ∀ y, A y →ₗ[ℂ] A y
  hatB : ∀ i, B i →ₗ[ℂ] B i
  gammaA : Y → ℂˣ
  gammaB : I → ℂˣ
  preserve : ∀ a ∈ admissible, (fun y => (gammaA y : ℂ) • hatA y (a y)) ∈ admissible
  fourier : ∀ i y a, germ i (transfer i y ((gammaA y : ℂ) • hatA y a)) =
    (gammaB i : ℂ) • germ i (hatB i (transfer i y a))
  regular : ∀ i, Submodule ℂ (B i)
  approximation : ∀ z ∈ D.cuspidalTarget, ∀ i, ∃ b ∈ regular i,
    germ i (hatB i b) = germ i (stable i z)
  elliptic : Submodule ℂ D.Elliptic
  extend : ∀ i, ∀ b ∈ regular i, ∃ z ∈ elliptic, stable i z = b ∧
    ∀ j, j ≠ i → stable j z = 0
  regularTransfer : ∀ z ∈ elliptic, ∃ x : source, T x.val = z

attribute [instance] FourierDescent.sourceFinite FourierDescent.targetFinite
  FourierDescent.addA FourierDescent.modA FourierDescent.addB FourierDescent.modB
  FourierDescent.addG FourierDescent.modG

namespace FourierDescent
variable {D T} (L : D.FourierDescent T)

/-- Scaled, restricted Fourier transforms of the source descents. -/
def transform (i : L.I) (x : L.source) : ∀ y, L.A y :=
  (↑(L.gammaB i)⁻¹ : ℂ) • fun y => (L.gammaA y : ℂ) • L.hatA y (L.down x y)

theorem lift (i : L.I) (x : L.source) : ∃ f : L.source, L.down f = L.transform i x := by
  change L.transform i x ∈ LinearMap.range L.down
  rw [L.image]
  apply L.admissible.smul_mem
  apply L.preserve
  rw [← L.image]
  exact ⟨x, rfl⟩

theorem compare (i j : L.I) (x f : L.source) (h : L.down f = L.transform i x) :
    L.germ j (L.stable j (T f.val)) =
      (↑(L.gammaB i)⁻¹ : ℂ) • (L.gammaB j : ℂ) • L.germ j (L.hatB j (L.stable j (T x.val))) := by
  rw [L.descent, L.descent, h, map_sum, map_sum, map_sum, Finset.smul_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro y _
  simp only [transform, Pi.smul_apply, map_smul]
  have comp := L.fourier j y (L.down x y)
  rw [map_smul, map_smul] at comp
  rw [comp]
  simp only [smul_smul]
  congr 1
  ring

/-- Realize one prescribed germ with zero germs in all other components. -/
theorem one (z : D.Elliptic) (hz : z ∈ D.cuspidalTarget) (i : L.I) :
    ∃ f : L.source, L.germ i (L.stable i (T f.val)) = L.germ i (L.stable i z) ∧
      ∀ j, j ≠ i → L.germ j (L.stable j (T f.val)) = 0 := by
  obtain ⟨b, hb, eq⟩ := L.approximation z hz i
  obtain ⟨v, hv, onI, offI⟩ := L.extend i b hb
  obtain ⟨x, h⟩ := L.regularTransfer v hv
  obtain ⟨f, hf⟩ := L.lift i x
  refine ⟨f, ?_, ?_⟩
  · rw [L.compare i i x f hf, h, onI, eq, smul_smul, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, one_smul]
  · intro j hj
    rw [L.compare i j x f hf, h, offI j hj, map_zero, map_zero, smul_zero, smul_zero]

theorem solve (z : D.Elliptic) (hz : z ∈ D.cuspidalTarget) :
    ∃ f : L.source, ∀ i, L.germ i (L.stable i (T f.val)) = L.germ i (L.stable i z) := by
  classical
  choose f onI offI using L.one z hz
  refine ⟨∑ i, f i, fun i => ?_⟩
  rw [Submodule.coe_sum, map_sum, map_sum, map_sum, Finset.sum_eq_single i]
  · exact onI i
  · intro j _ ne
    exact offI j i ne.symm
  · simp

end FourierDescent
end Langlands.Endoscopy.SimultaneousTransfer.Diagram
