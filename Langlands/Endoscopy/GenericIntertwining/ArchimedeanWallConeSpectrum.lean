import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallConeGallery
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallRefinedDensity
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallFiberDensity
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallSystem
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeight

/-! # Unnormalized product on a shifted curve from transverse wall tests -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean ArchimedeanFactors Wall WeylLift WeylLift.CompactLabel
open _root_.MeasureTheory Filter Module
open scoped _root_.Topology NNReal

universe u v d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S : ParabolicPair R}

section

variable {w : WeylLift P Q} {σ : HilbertRepresentation.{v,d} P.zeroLeviSubgroup}
  [MeasurableSpace w.domain] [BorelSpace w.domain]
  [MeasurableSpace w.inverseLift.domain] [BorelSpace w.inverseLift.domain]
  {μ : Measure w.domain} {η : Measure w.inverseLift.domain}
  [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts η]
  {H : P.splitPart} {D : WallSpectrum} {p : ℂ → P.ComplexDual} {g : ℂ → ℂ}

set_option maxHeartbeats 1000000 in
theorem Wall.HasLineTests.conePair (h : HasLineTests w σ μ η D H)
    (hμ : w.MeasureLaw μ) (hη : w.inverseLift.MeasureLaw η) (hw : w.rep ∈ R.maximalCompact)
    (hu : σ.IsUnitary) (ha : Langlands.Archimedean.IsAdmissible σ.action P.zeroLevi.maximalCompact)
    {α : Dual ℝ P.splitPart} (hd : P.IsTraceDual α H) (hi : ∀ β ∈ w.inversions, β ∈ ℝ ∙ α)
    (hg : Differentiable ℂ g) (hg' : Function.Bijective g) (hp : ∀ z, p z H = g z) :
    Nonempty (w.ConePair μ η σ (w.act σ) p (fun z => w.parameter (p z)) (D.density ∘ g)) := by
  obtain ⟨J, K, r, ht⟩ := h
  have hf : w.HeightAlong H := w.height_mem_span_of_inversions hw w.hasOppositeRepresentatives hd hi
  have hb : w.inverseLift.HeightAlong (w.split.symm H) := w.reverse_height_mem_span w.inverseLift rfl
    (R.maximalCompact.inv_mem hw) w.inverseLift.hasOppositeRepresentatives hd hi
  have hr : J.AdmissibleMap (r ∘ g) := Continuation.admissible_comp ht.line.forward hg hg'.2
  have hr' : K.AdmissibleMap (fun z => w.parameter ((r ∘ g) z)) :=
    Continuation.admissible_comp ht.line.backward hg hg'.2
  have he (z : ℂ) : (r ∘ g) z H = p z H := (ht.line.eval (g z)).trans (hp z).symm
  refine ⟨ConePair.saturated J K hμ hη hu hf hb ?_⟩
  apply (ht.densityPair (p := r ∘ g) hw hu ha hg hg' (fun _ => rfl) (p 0) (w.parameter (p 0))).of_sameCurve
  · exact J.saturatedValue_along hu hf hr id p he
  · have he' (z : ℂ) : w.parameter ((r ∘ g) (id z)) (w.split.symm H) =
        w.parameter (p z) (w.split.symm H) := by
      change (r ∘ g) z (w.split (w.split.symm H)) = p z (w.split (w.split.symm H))
      rw [w.split.apply_symm_apply, he]
    exact fun t => (K.saturatedValue_along (fun m => hu (w.levi m)) hb hr' id
      (fun z => w.parameter (p z)) he' t).identify (w.inverse_act σ)
        (fun z => w.inverse_parameter (p z)) (fun z => w.inverse_parameter ((r ∘ g) z))

end

namespace RootSpectrum

private local instance (w : WeylLift P Q) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift P Q) : BorelSpace w.domain := ⟨rfl⟩

variable {E : RootSpectrum S} {M : RootBases S} {k : ℝ≥0}
  {σ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup} {p : ℂ → S.ComplexDual}
  {i j : CompactLabel S}

/-- Product of the reciprocal composition densities in reference coordinates. -/
def galleryDensity (E : RootSpectrum S) (i j : CompactLabel S) (p : ℂ → S.ComplexDual) : ℂ → ℂ :=
  ∏ α ∈ (labeling S).crossings i j, (E.blocks α).density ∘ (fun z => p z (E.axis α))

theorem axis_affine (ht : E.TraceAxes)
    (hp : (i.lift.ratio j.lift).PositiveSlope (fun z => i.lift.parameter (p z)))
    {α : Dual ℝ S.splitPart} (hα : α ∈ (labeling S).crossings i j) :
    ∃ a : ℂ, a ≠ 0 ∧ ∃ b : ℂ, ∀ z, p z (E.axis α) = a * z + b := by
  obtain ⟨hi, hj⟩ := ((labeling S).mem_crossings i j).mp hα
  obtain ⟨c, hc, hd⟩ := ht α (((labeling S).chamber i).subset hi)
  obtain ⟨β, hβ, rfl⟩ := ((labeling S).chamber i).subset hi
  have hinv : i.lift.split.dualMap β ∈ (i.lift.ratio j.lift).inversions := by
    refine ⟨⟨i.lift.inverseLift.isRoot_split hβ, (i.lift.mem_positiveDirections hβ).mp hi⟩, ?_⟩
    change β (i.lift.split (i.lift.split.symm (j.lift.split j.pair.regularElement))) < 0
    rw [i.lift.split.apply_symm_apply]
    exact (j.pair.isRoot_apply_regularElement_ne_zero (j.lift.inverseLift.isRoot_split hβ)).lt_or_gt.resolve_right
      (fun h => hj ((j.lift.mem_positiveDirections hβ).mpr h))
  obtain ⟨X, hX⟩ := S.exists_isTraceDual_of_linearForm β
  obtain ⟨a, ha, b, he⟩ := hp _ hinv _ (i.lift.inverseLift.traceDual_split hX)
  let t := c * |β S.regularElement|⁻¹
  have ht' : t ≠ 0 := mul_ne_zero hc (S.rootRay_factor_pos hβ).ne'
  have hd' : S.IsTraceDual (c • S.rootRay β) (t • X) := by
    have h : S.splitTraceForm X = β := LinearMap.ext hX
    intro Y
    rw [← S.splitTraceForm_apply, map_smul, h, ParabolicPair.rootRay, smul_smul]
  refine ⟨t * (a : ℂ), mul_ne_zero (Complex.ofReal_ne_zero.mpr ht') (Complex.ofReal_ne_zero.mpr ha.ne'),
    t * b, fun z => ?_⟩
  have h := he z
  change p z (i.lift.split (i.lift.split.symm X)) = _ at h
  rw [LinearEquiv.apply_symm_apply] at h
  rw [hd.unique hd', map_smul, h, Complex.real_smul, mul_add, mul_assoc]

set_option maxHeartbeats 1100000 in
theorem WallTests.gallery (h : E.WallTests M k σ) (ht : E.TraceAxes)
    (hk : k ≠ 0) (hu : σ.IsUnitary) (hi : σ.IsIrreducible)
    (hp : (i.lift.ratio j.lift).PositiveSlope (fun z => i.lift.parameter (p z))) :
    HasConePair M k σ p i j (E.galleryDensity i j p) := by
  apply HasConePair.gallery hk hu hi
  intro X Y α ha hw he hα
  let l := chamber X
  let n := chamber Y
  let w := l.lift.ratio n.lift
  obtain ⟨a, hne, b, hcoord⟩ := axis_affine ht hp hα
  have hg : (fun z => p z (E.axis α)) = shift a b hne := funext hcoord
  obtain ⟨δ, hd, hl⟩ := E.traceAxis ht l n ha he
  obtain ⟨hμ, fμ⟩ := M.rootVolume_laws hk n.lift w
  obtain ⟨hη, fη⟩ := M.rootVolume_laws hk l.lift w.inverseLift
  have hadm := l.pair.zeroLevi.isAdmissible_of_isIrreducible_isUnitary _ (l.lift.act_irreducible hi)
    (l.lift.act_unitary hu)
  apply HasConePair.ofNatural
  refine (h X Y α ha hw he).conePair hμ hη (ratio_compact l n) (l.lift.act_unitary hu) hadm hd hl
    (hg.symm ▸ shift_entire a b hne) (hg.symm ▸ (shift a b hne).bijective) ?_
  intro z
  change p z (l.lift.split (l.lift.split.symm (E.axis α))) = p z (E.axis α)
  rw [l.lift.split.apply_symm_apply]

end RootSpectrum
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
