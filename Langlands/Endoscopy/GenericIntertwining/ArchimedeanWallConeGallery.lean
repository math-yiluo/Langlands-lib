import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallConeTranslation
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanDirectionProducts
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanChamberTransport

/-! # Multiplication of unnormalized pairs across the crossed directions -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift

open Langlands.RealReductive Langlands.Archimedean Module
open _root_.MeasureTheory
open scoped NNReal

universe u v d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S : ParabolicPair R}

theorem ConePair.natural {w : WeylLift P Q} [MeasurableSpace w.domain]
    [MeasurableSpace w.inverseLift.domain] {μ : Measure w.domain} {η : Measure w.inverseLift.domain}
    {σ : HilbertRepresentation.{v,d} P.zeroLeviSubgroup} {τ : HilbertRepresentation.{v,d} Q.zeroLeviSubgroup}
    {p : ℂ → P.ComplexDual} {q : ℂ → Q.ComplexDual} {f : ℂ → ℂ} (C : w.ConePair μ η σ τ p q f) :
    Nonempty (w.ConePair μ η σ (w.act σ) p (fun z => w.parameter (p z)) f) := by
  rw [C.forward.act, show (fun z => w.parameter (p z)) = q from funext C.forward.parameter]
  exact ⟨C⟩

namespace CompactLabel

private local instance (w : WeylLift P Q) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift P Q) : BorelSpace w.domain := ⟨rfl⟩

/-- An integral pair with both endpoint data transported from a common reference. -/
def HasConePair (M : RootBases S) (k : ℝ≥0) (σ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup)
    (p : ℂ → S.ComplexDual) (i j : CompactLabel S) (f : ℂ → ℂ) : Prop :=
  let w := i.lift.ratio j.lift
  Nonempty (w.ConePair (M.rootVolume k j.lift w) (M.rootVolume k i.lift w.inverseLift)
    (i.lift.act σ) (j.lift.act σ) (fun z => i.lift.parameter (p z)) (fun z => j.lift.parameter (p z)) f)

namespace HasConePair

variable {M : RootBases S} {k : ℝ≥0} {σ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup}
  {p : ℂ → S.ComplexDual} {i j l : CompactLabel S} {f g : ℂ → ℂ}

theorem ofNatural
    (h : let w := i.lift.ratio j.lift
         Nonempty (w.ConePair (M.rootVolume k j.lift w) (M.rootVolume k i.lift w.inverseLift)
           (i.lift.act σ) (w.act (i.lift.act σ)) (fun z => i.lift.parameter (p z))
           (fun z => w.parameter (i.lift.parameter (p z))) f)) : HasConePair M k σ p i j f := by
  obtain ⟨C⟩ := h
  exact ⟨C.retarget (i.lift.ratio_act j.lift σ) (fun z => i.lift.ratio_parameter j.lift (p z))⟩

set_option maxHeartbeats 800000 in
theorem comp (hk : k ≠ 0) (hu : σ.IsUnitary) (hi : σ.IsIrreducible)
    (hb : (labeling S).Between i j l) (h₁ : HasConePair M k σ p i j f)
    (h₂ : HasConePair M k σ p j l g) : HasConePair M k σ p i l (f * g) := by
  obtain ⟨C⟩ := h₁
  obtain ⟨D⟩ := h₂
  have hn := (i.lift.between_iff_noCancellation j.lift l.lift).mp hb
  have ha := j.pair.zeroLevi.isAdmissible_of_isIrreducible_isUnitary _ (j.lift.act_irreducible hi)
    (j.lift.act_unitary hu)
  exact ⟨D.comp C rfl rfl rfl hn hk (i.lift.act_unitary hu) (l.lift.act_unitary hu) ha⟩

/-- Only directions separating the given endpoints require a rank-one calculation. -/
theorem gallery (hk : k ≠ 0) (hu : σ.IsUnitary) (hi : σ.IsIrreducible)
    (F : Dual ℝ S.splitPart → ℂ → ℂ)
    (wall : ∀ (X Y : S.splitPart) α, α ∈ (labeling S).pos (chamber X) →
      RootArrangement.Wall ((labeling S).pos (chamber X)) α →
      (labeling S).pos (chamber Y) = RootArrangement.cross ((labeling S).pos (chamber X)) α →
      α ∈ (labeling S).crossings i j → HasConePair M k σ p (chamber X) (chamber Y) (F α)) :
    HasConePair M k σ p i j (∏ α ∈ (labeling S).crossings i j, F α) := by
  classical
  refine CompactLabel.induction (fun a b => (∀ α ∈ (labeling S).crossings a b,
    α ∈ (labeling S).crossings i j) → HasConePair M k σ p a b
      (∏ α ∈ (labeling S).crossings a b, F α)) ?_ ?_ ?_ i j (fun _ h => h)
  · intro a b he _
    rw [(labeling S).crossings_empty a b he, Finset.prod_empty]
    exact ⟨ConePair.same M hk σ p a b he⟩
  · rintro X Y ⟨α, ha, hw, he⟩ ht
    rw [RootArrangement.Labeling.crossings_single ha he] at ht ⊢
    rw [Finset.prod_singleton]
    exact wall X Y α ha hw he (ht α (Finset.mem_singleton_self _))
  · intro a b c hb h₁ h₂ ht
    rw [hb.crossings_prod]
    rw [hb.crossings_union] at ht
    exact comp hk hu hi hb (h₁ fun α ha => ht α (Finset.mem_union_left _ ha))
      (h₂ fun α ha => ht α (Finset.mem_union_right _ ha))

/-- Express the output as a pair for a specified lift and its natural target. -/
theorem natural {a : WeylLift S P} {b : WeylLift S Q} {w : WeylLift P Q}
    {ha : a.rep ∈ R.maximalCompact} {hb : b.rep ∈ R.maximalCompact}
    (h : HasConePair M k σ p ⟨P, a, ha⟩ ⟨Q, b, hb⟩ f) (hw : w = a.ratio b) :
    Nonempty (w.ConePair (M.rootVolume k b w) (M.rootVolume k a w.inverseLift)
      (a.act σ) (w.act (a.act σ)) (fun z => a.parameter (p z))
      (fun z => w.parameter (a.parameter (p z))) f) := by
  subst w
  obtain ⟨C⟩ := h
  exact C.natural

end HasConePair
end CompactLabel
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift
