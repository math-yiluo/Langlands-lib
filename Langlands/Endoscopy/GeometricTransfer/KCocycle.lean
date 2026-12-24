import Langlands.Endoscopy.GeometricTransfer.KFrame

/-! # Centralizer cocycles in the geometric orbit of a real K-space point -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Geometric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Langlands.Endoscopy.GeometricTransfer.KFrame
open MW

variable (K : KSpace) (p : K.points)

abbrev basePoint : K.Geo p.1 := (K.family.component p.1).G.constantPoint p.2 _

/-- A centralizer cocycle whose ambient class is in the simply connected image.
The crossed homomorphism law follows from the last field. -/
structure CentralCocycle where
  val : Gamma → K.Geo p.1
  central : ∀ σ, twistedAction (K.θ p.1) (val σ) (basePoint K p) = basePoint K p
  lifts : ∃ c, Frame.IsCocycle (K.family.component p.1) c ∧ ∃ g : K.Geo p.1,
    ∀ σ : Gamma, val σ = g⁻¹ * (K.family.component p.1).project (c σ) * (galArrow σ ≫ g)

/-- Fixedness under a corrected element of the frame is the twisted descent
condition for the conjugate point. -/
theorem central_iff (a g : K.Geo p.1) (σ : Gamma) :
    twistedAction (K.θ p.1) (g⁻¹ * a * (galArrow σ ≫ g)) (basePoint K p) = basePoint K p ↔
    twistedAction (K.θ p.1) a (galArrow σ ≫ twistedAction (K.θ p.1) g (basePoint K p)) =
      twistedAction (K.θ p.1) g (basePoint K p) := by
  rw [gal_act, basePoint, constantPoint_naturality, mul_assoc, act_mul, act_mul]
  constructor
  · intro h
    apply_fun twistedAction (K.θ p.1) g at h
    rwa [← act_mul, mul_inv_cancel, act_one] at h
  · intro h
    rw [h, ← act_mul, inv_mul_cancel, act_one]

namespace CentralCocycle
variable {K p} (z : CentralCocycle K p)

theorem locallyConstant : IsLocallyConstant z.val := by
  let f : AlgebraicClosure ℝ →ₐ[ℝ] ℂ := IsAlgClosed.lift
  let : FiniteDimensional ℝ (AlgebraicClosure ℝ) :=
    FiniteDimensional.of_injective f.toLinearMap f.injective
  have : DiscreteTopology Gamma :=
    inferInstanceAs (DiscreteTopology (AlgebraicClosure ℝ ≃ₐ[ℝ] AlgebraicClosure ℝ))
  exact IsLocallyConstant.of_discrete _

/-- Every such cocycle lies over a component of the K-space. -/
theorem component : ∃ j, ∃ g : K.Geo p.1,
    ∀ σ : Gamma, z.val σ = g⁻¹ * u K p.1 j σ * (galArrow σ ≫ g) := by
  obtain ⟨c, hc, g, hg⟩ := z.lifts
  have hf : FixedImage (K.family.component p.1) (K.θ p.1) c := by
    refine ⟨twistedAction (K.θ p.1) g (basePoint K p), fun σ => ?_⟩
    have he := z.central σ
    rw [hg, central_iff] at he
    have ht : ∀ a x : K.Geo p.1, twistedAction (K.θ p.1) a (galArrow σ ≫ x) = x →
        a ≫ (K.θ p.1).hom.hom.hom = x⁻¹ * a * (galArrow σ ≫ x) := by
      intro a x h
      rw [twistedAction, mul_inv_eq_iff_eq_mul] at h
      rw [mul_assoc, eq_inv_mul_iff_mul_eq, h]
    exact ht _ _ he
  obtain ⟨j, ⟨b, hb⟩, _⟩ := K.enumerate p.1 c hc hf
  refine ⟨j, b * g, fun σ => ?_⟩
  rw [hg, u, hb, MonObj.comp_mul]
  group

theorem cocycle (σ τ : Gamma) : z.val (σ * τ) = z.val σ * (galArrow σ ≫ z.val τ) := by
  obtain ⟨j, g, hg⟩ := z.component
  have ha : galArrow (σ * τ) = galArrow σ ≫ galArrow τ :=
    GaloisCocycle.arrow_mul ℝ (AlgebraicClosure ℝ) σ τ
  rw [hg, hg, hg, u_mul, ha, MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, Category.assoc]
  group

/-- A geometric conjugator to the given point whose corrected cocycle is `z`. -/
def Represents (q : K.points) : Prop :=
  ∃ g : K.Geo p.1, chartPoint K p.1 q.1 q.2 = twistedAction (K.θ p.1) g (basePoint K p) ∧
    ∀ σ : Gamma, z.val σ = g⁻¹ * u K p.1 q.1 σ * (galArrow σ ≫ g)

theorem exists_point : ∃ q, z.Represents q := by
  obtain ⟨j, g, hg⟩ := z.component
  have h (σ : Gamma) := z.central σ
  simp_rw [hg, central_iff] at h
  obtain ⟨x, hx, _⟩ := descend_space K p.1 j _ (fun σ => (h σ).symm)
  exact ⟨⟨j, x⟩, g, hx, hg⟩

variable (K p) in
theorem exists_iff (q : K.points) : (∃ c : CentralCocycle K p, c.Represents q) ↔ K.Conjugate p q := by
  constructor
  · rintro ⟨_, g, hg, _⟩
    exact ⟨g, hg⟩
  rintro ⟨g, h⟩
  change chartPoint K p.1 q.1 q.2 = twistedAction (K.θ p.1) g (basePoint K p) at h
  refine ⟨⟨fun σ => g⁻¹ * u K p.1 q.1 σ * (galArrow σ ≫ g), ?_,
    K.frame.u p.1 q.1, K.cocycle _ _, g, fun _ => rfl⟩, g, h, fun _ => rfl⟩
  intro σ
  rw [central_iff, ← h]
  exact (chartPoint_gal K p.1 q.1 q.2 σ).symm

end CentralCocycle
end Langlands.Endoscopy.GeometricTransfer.KFrame
