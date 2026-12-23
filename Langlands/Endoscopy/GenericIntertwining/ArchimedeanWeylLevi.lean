import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWeylCorrection

/-! The full target coefficient for the two conventions on Weyl representatives. -/
noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component
open Langlands.RealReductive
open private subgroupEquiv continuousConjugation from
  Langlands.Representation.RealReductive.LanglandsClassification.CompactConjugateLanglandsData
universe u v z d
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type z} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {S : RealReductiveGroup A H} {R : RealReductiveGroup A G} {c : Component H G}
  {P Q : ParabolicPair S} {w : WeylLift P Q}

namespace WeylReflection
variable (t : WeylReflection c w) (r : c.Realized S R)
  (hp : c.ε ∈ (r.inclusion.ambient P).parabolicSubgroup)
  (hq : c.ε ∈ (r.inclusion.ambient Q).parabolicSubgroup)
  (hw : P.splitPart.map (S.ad w.rep) = Q.splitPart)
local notation "L" => r.fullLevi P hp
local notation "M" => r.fullLevi Q hq
local notation "C" => r.leviCharts P hp
local notation "D" => r.leviCharts Q hq

include t hw in
theorem conjugate_iff (x : G) :
    c.inc w.rep * x * (c.inc w.rep)⁻¹ ∈ (M) ↔ x ∈ (L) := by
  have hi (y : H) : c.inc w.rep * c.inc y * (c.inc w.rep)⁻¹ ∈ (M) ↔ y ∈ P.leviSubgroup := by
    rw [← map_inv, ← map_mul, ← map_mul]
    exact (c.enlarge_preimage _ (r.stable_levi Q hq) _).trans
      (WeylLift.conj_mem_levi_iff _ hw _)
  rcases c.cover x with ⟨y,rfl⟩ | ⟨y,rfl⟩
  · exact (hi y).trans (c.enlarge_preimage _ (r.stable_levi P hp) y).symm
  · have he : c.inc w.rep * (c.ε * c.inc y) * (c.inc w.rep)⁻¹ =
        c.ε * (c.inc w.rep * c.inc ((t.m : H) * y) * (c.inc w.rep)⁻¹) := by
      rw [← mul_assoc, c.mul_ε, t.rep, map_mul, map_mul]
      simp only [mul_assoc]
    rw [he, (M).mul_mem_cancel_left (c.enlarge_reflection _ _), hi,
      P.leviSubgroup.mul_mem_cancel_left t.m.property.1,
      (L).mul_mem_cancel_left (c.enlarge_reflection _ _), c.enlarge_preimage]

include t hw in
theorem conjugate_outer_iff (x : G) :
    c.inc w.rep * c.ε * x * (c.inc w.rep * c.ε)⁻¹ ∈ (M) ↔ x ∈ (L) := by
  rw [mul_inv_rev, ← mul_assoc, mul_assoc (c.inc w.rep) c.ε, mul_assoc (c.inc w.rep),
    t.conjugate_iff r hp hq hw]
  have h : c.ε ∈ (L) := c.enlarge_reflection _ _
  rw [(L).mul_mem_cancel_right ((L).inv_mem h), (L).mul_mem_cancel_left h]

/-- Conjugation pullback of the enlarged Levi, with the reflection on the right
of the special representative for negative determinant. -/
def pullLevi (b : Bool) : (M) ≃ₜ* (L) :=
  if b then (subgroupEquiv (continuousConjugation (c.inc w.rep * c.ε)) (L) (M)
    (t.conjugate_outer_iff r hp hq hw)).symm
  else (subgroupEquiv (continuousConjugation (c.inc w.rep)) (L) (M)
    (t.conjugate_iff r hp hq hw)).symm

abbrev pullCoefficient (π : HilbertRepresentation.{z,d} (r.fullLevi P hp)) (b : Bool) :
    HilbertRepresentation.{z,d} (r.fullLevi Q hq) :=
  π.comap (t.pullLevi r hp hq hw b).toMulEquiv.toMonoidHom (t.pullLevi r hp hq hw b).continuous

variable (π : HilbertRepresentation.{z,d} (r.fullLevi P hp))

local notation "σ" => r.zeroCoefficient P hp π
local notation "π'" => pullCoefficient t r hp hq hw π

theorem pull_zero (x : Q.zeroLeviSubgroup) :
    (r.zeroCoefficient Q hq ((π') false)).action x = (w.act (σ)).action x := by
  change π.action _ = π.action ((C).inc ⟨w.levi x, (w.levi x).property.1⟩)
  congr 1
  apply Subtype.ext
  change (c.inc w.rep)⁻¹ * c.inc x * c.inc w.rep = c.inc (w.levi x)
  rw [w.conjM, map_mul, map_mul, map_inv]

theorem pull_zero_outer (x : Q.zeroLeviSubgroup) :
    (r.zeroCoefficient Q hq ((π') true)).action x = (w.act (t.source.act (σ))).action x := by
  change π.action _ = π.action ((C).inc ⟨t.source.levi (w.levi x), (t.source.levi (w.levi x)).property.1⟩)
  congr 1
  apply Subtype.ext
  change (c.inc w.rep * c.ε)⁻¹ * c.inc x * (c.inc w.rep * c.ε) = c.inc (t.source.levi (w.levi x))
  rw [t.source.conjM, w.conjM, c.conj, map_mul, map_mul, map_inv, mul_inv_rev, c.inv_ε]
  simp only [mul_assoc]

theorem pull_reflection :
    ((π') false).action (D).ε = t.transfer (σ) (π.action (C).ε) := by
  change π.action _ = π.action (C).ε * π.action ((C).inc ⟨t.m⁻¹, (t.m⁻¹).property.1⟩)
  rw [← map_mul]
  exact congrArg π.action (Subtype.ext t.pull_epsilon)

theorem pull_reflection_outer :
    ((π') true).action (D).ε = t.transfer (t.source.act (σ)) (π.action (C).ε) := by
  change π.action _ = π.action (C).ε * π.action ((C).inc
    ⟨t.source.levi t.m⁻¹, (t.source.levi t.m⁻¹).property.1⟩)
  rw [← map_mul]
  apply congrArg π.action
  apply Subtype.ext
  change (c.inc w.rep * c.ε)⁻¹ * c.ε * (c.inc w.rep * c.ε) =
    c.ε * c.inc (t.source.levi t.m⁻¹)
  rw [mul_inv_rev, c.inv_ε, ← mul_assoc _ (c.inc w.rep) c.ε, mul_assoc c.ε _ c.ε,
    mul_assoc c.ε _ (c.inc w.rep), t.pull_epsilon, t.source.conjM, ← c.mul_ε,
    ← mul_assoc c.ε c.ε, c.square, one_mul]

end WeylReflection
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component
