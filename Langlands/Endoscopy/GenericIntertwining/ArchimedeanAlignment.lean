import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWeyl
import Langlands.Representation.RealReductive.InductionInStagesSections
import Langlands.Representation.Whittaker.Transport

/-! # Representative changes in smooth Weyl products -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive MeasureTheory

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P Q S : ParabolicPair R}
  {a : WeylLift P Q} {b : WeylLift Q S} {w : WeylLift P S}

namespace Product

variable (p : Product a b w)

include p in
theorem split_eq (X : S.splitPart) : w.split X = a.split (b.split X) := by
  have hi : Function.Injective (P.coverA (MonoidHom.id G)) := by
    intro Y Z h
    rw [P.coverA_id, P.coverA_id, ← P.coe_splitPartExp, ← P.coe_splitPartExp] at h
    simpa only [P.splitCoord_splitPartExp] using
      congrArg P.splitCoord (show P.splitPartExp Y = P.splitPartExp Z from Subtype.ext h)
  apply hi
  rw [w.conjA, p.rep]
  calc
    _ = (p.z : G)⁻¹ * P.coverA (MonoidHom.id G) (a.split (b.split X)) * (p.z : G) := by
      rw [a.conjA, b.conjA]
      group
    _ = _ := by rw [mul_assoc, ← (P.commute_coverA_id p.z _).eq, inv_mul_cancel_left]

theorem levi_eq (m : S.zeroLeviSubgroup) :
    w.levi m * p.z⁻¹ = p.z⁻¹ * a.levi (b.levi m) := by
  apply Subtype.ext
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, w.conjM, a.conjM, b.conjM, p.rep]
  group

variable (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (ν : P.ComplexDual)

private theorem align_mem
    (F : S.normalizedInductionSmooth (b.act (a.act σ)) (b.parameter (a.parameter ν))) :
    (fun g => σ.action p.z⁻¹ (F.val g)) ∈ S.normalizedInductionSmooth (w.act σ) (w.parameter ν) := by
  constructor
  · obtain ⟨D, hd, hc, he⟩ := F.property.1
    refine ⟨fun l g => σ.action p.z⁻¹ (D l g), ?_, fun l => (σ.action p.z⁻¹).continuous.comp (hc l), ?_⟩
    · simp only [hd]
    · exact fun X l g => ((σ.action p.z⁻¹).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (he X l g)
  · intro g m X n
    dsimp only
    rw [F.property.2, map_smul]
    have he : w.parameter ν X = b.parameter (a.parameter ν) X := congrArg ν (p.split_eq X)
    rw [he]
    congr 1
    exact congrArg (fun L => L (F.val g)) (show σ.action p.z⁻¹ *
      σ.action (a.levi (b.levi (S.coverMIdHom m⁻¹))) =
      σ.action (w.levi (S.coverMIdHom m⁻¹)) * σ.action p.z⁻¹ by
        rw [← map_mul, ← map_mul, p.levi_eq])

/-- The target is the induction for the chosen representative of the product. -/
def align : (Ind S (b.act (a.act σ)) (b.parameter (a.parameter ν))).IntertwiningMap
    (Ind S (w.act σ) (w.parameter ν)) where
  toLinearMap :=
    { toFun := fun F => ⟨_, p.align_mem σ ν F⟩
      map_add' := fun _ _ => Subtype.ext (funext fun _ => map_add _ _ _)
      map_smul' := fun c _ => Subtype.ext (funext fun _ => map_smul _ c _) }
  isIntertwining' _ := rfl

theorem align_apply
    (F : S.normalizedInductionSmooth (b.act (a.act σ)) (b.parameter (a.parameter ν))) (g : G) :
    (p.align σ ν F).val g = σ.action p.z⁻¹ (F.val g) := rfl

variable {σ ν} [MeasurableSpace a.domain] [MeasurableSpace b.domain] [MeasurableSpace w.domain]
    {μ : Measure a.domain} {η : Measure b.domain} {ξ : Measure w.domain}
    [SFinite μ] [SFinite η]
    {J₁ : a.Operator σ ν} {J₂ : b.Operator (a.act σ) (a.parameter ν)} {J : w.Operator σ ν}

theorem eq_align_comp (hc : MeasurePreserving p.chart (μ.prod η) ξ)
    (h₁ : a.Realizes μ J₁) (h₂ : b.Realizes η J₂) (h : w.Realizes ξ J) :
    J = (p.align σ ν).comp (J₂.comp J₁) := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro F
  apply Subtype.ext
  funext g
  exact p.eq_comp hc h₁ h₂ h F g

end Product
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
