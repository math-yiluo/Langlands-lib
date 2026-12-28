import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallConeIntegral
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallFactors
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallQuotients

/-! # Products of pairs of integral operators in common root volumes -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift

open Langlands.RealReductive Langlands.Archimedean Wall
open Filter _root_.MeasureTheory
open scoped NNReal _root_.Topology

universe u v d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S T : ParabolicPair R} {u' : WeylLift P Q} {v' : WeylLift Q S} {w : WeylLift P S}
  {σ : HilbertRepresentation.{v,d} P.zeroLeviSubgroup}
  {τ : HilbertRepresentation.{v,d} Q.zeroLeviSubgroup}
  {δ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup}
  {p : ℂ → P.ComplexDual} {q : ℂ → Q.ComplexDual} {r : ℂ → S.ComplexDual}
  {f g : ℂ → ℂ}

/-- Two unnormalized curves with the respective initial integrals and a
punctured reciprocal composition formula. -/
structure ConePair (w : WeylLift P Q) [MeasurableSpace w.domain] [MeasurableSpace w.inverseLift.domain]
    (μ : Measure w.domain) (η : Measure w.inverseLift.domain)
    (σ : HilbertRepresentation.{v,d} P.zeroLeviSubgroup)
    (τ : HilbertRepresentation.{v,d} Q.zeroLeviSubgroup)
    (p : ℂ → P.ComplexDual) (q : ℂ → Q.ComplexDual) (f : ℂ → ℂ) where
  A : ∀ z, (Ind P σ (p z)).IntertwiningMap (Ind Q τ (q z))
  B : ∀ z, (Ind Q τ (q z)).IntertwiningMap (Ind P σ (p z))
  forward : w.ConeIntegral μ A
  backward : w.inverseLift.ConeIntegral η B
  density : DensityPair (p 0) (q 0) A B f

namespace ConePair

section One

variable [MeasurableSpace u'.domain] [MeasurableSpace u'.inverseLift.domain]
  {μ : Measure u'.domain} {η : Measure u'.inverseLift.domain}

def congr (C : u'.ConePair μ η σ τ p q f) (he : ∀ t, f =ᶠ[𝓝[≠] t] g) :
    u'.ConePair μ η σ τ p q g := { C with density := C.density.congr he }

def saturated [BorelSpace u'.domain] [BorelSpace u'.inverseLift.domain]
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts η]
    (J : u'.Continuation σ μ) (K : u'.inverseLift.Continuation (u'.act σ) η)
    (hμ : u'.MeasureLaw μ) (hη : u'.inverseLift.MeasureLaw η) (hσ : σ.IsUnitary)
    {H : P.splitPart} (hf : u'.HeightAlong H) (hb : u'.inverseLift.HeightAlong (u'.split.symm H))
    (hd : DensityPair (p 0) (u'.parameter (p 0)) (fun z => J.saturatedValue hσ hf (p z))
      (fun z => u'.returning (K.saturatedValue (fun g => hσ (u'.levi g)) hb (u'.parameter (p z)))) f) :
    u'.ConePair μ η σ (u'.act σ) p (fun z => u'.parameter (p z)) f :=
  ⟨_, _, ConeIntegral.saturated J hσ hf hμ, ConeIntegral.saturated_returning K hσ hb hη, hd⟩

variable (C : u'.ConePair μ η σ (u'.act σ) p (fun z => u'.parameter (p z)) f)

/-- Undo the identification of the returning curve's target. -/
def opposite (z : ℂ) : u'.inverseLift.Operator (u'.act σ) (u'.parameter (p z)) :=
  identify (u'.inverse_act σ).symm (u'.inverse_parameter (p z)).symm (C.B z)

theorem returning_opposite : (fun z => u'.returning (C.opposite z)) = C.B := by
  funext z
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro F
  apply Subtype.ext
  change (u'.returning (C.opposite z) F).val = (C.B z F).val
  rw [returning_apply]
  exact eq_of_heq (identify_apply (u'.inverse_act σ).symm (u'.inverse_parameter (p z)).symm (C.B z) F)

theorem opposite_integral : u'.inverseLift.ConeIntegral η C.opposite := by
  exact ⟨rfl, fun _ => rfl, C.backward.integral⟩

end One

variable [MeasurableSpace u'.domain] [BorelSpace u'.domain]
  [MeasurableSpace v'.domain] [BorelSpace v'.domain]
  [MeasurableSpace w.domain] [BorelSpace w.domain]
  {M : RootBases T} {k : ℝ≥0} {a : WeylLift T P} {b : WeylLift T Q} {c : WeylLift T S}

set_option maxHeartbeats 800000 in
private theorem comp_integral
    {A : ∀ z, (Ind P σ (p z)).IntertwiningMap (Ind Q τ (q z))}
    {B : ∀ z, (Ind Q τ (q z)).IntertwiningMap (Ind S δ (r z))}
    (hA : u'.ConeIntegral (M.rootVolume k b u') A) (hB : v'.ConeIntegral (M.rootVolume k c v') B)
    (hu : u' = a.ratio b) (hv : v' = b.ratio c) (hw : w = a.ratio c)
    (hn : u'.NoCancellation v') (hk : k ≠ 0) (hσ : σ.IsUnitary) :
    w.ConeIntegral (M.rootVolume k c w) (fun z => (B z).comp (A z)) := by
  subst u' v' w
  rw [RootBases.rootVolume_ratio] at hA hB ⊢
  have := M.sigmaFinite k a b hk
  have := M.sigmaFinite k b c hk
  have := M.finite k a c hk
  obtain ⟨m, hm⟩ := M.productChart k a b c hk hn
  exact hB.comp hA m (a.ratio_rep b c) hn hm (M.measureLaw k a c hk) hσ

variable [MeasurableSpace u'.inverseLift.domain] [BorelSpace u'.inverseLift.domain]
  [MeasurableSpace v'.inverseLift.domain] [BorelSpace v'.inverseLift.domain]
  [MeasurableSpace w.inverseLift.domain] [BorelSpace w.inverseLift.domain]

set_option maxHeartbeats 1000000 in
/-- In root coordinates a reduced concatenation needs no extra measure factor. -/
def comp
    (D : v'.ConePair (M.rootVolume k c v') (M.rootVolume k b v'.inverseLift) τ δ q r g)
    (C : u'.ConePair (M.rootVolume k b u') (M.rootVolume k a u'.inverseLift) σ τ p q f)
    (hu : u' = a.ratio b) (hv : v' = b.ratio c) (hw : w = a.ratio c)
    (hn : u'.NoCancellation v') (hk : k ≠ 0) (hσ : σ.IsUnitary) (hδ : δ.IsUnitary)
    (ha : Langlands.Archimedean.IsAdmissible τ.action Q.zeroLevi.maximalCompact) :
    w.ConePair (M.rootVolume k c w) (M.rootVolume k a w.inverseLift) σ δ p r (f * g) where
  A z := (D.A z).comp (C.A z)
  B z := (C.B z).comp (D.B z)
  forward := comp_integral C.forward D.forward hu hv hw hn hk hσ
  backward := comp_integral D.backward C.backward (by rw [hv, ratio_inverse])
    (by rw [hu, ratio_inverse]) (by rw [hw, ratio_inverse]) hn.reverse hk hδ
  density := D.density.comp C.density ha

end ConePair
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift
