import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRayVolume
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCompactVolume

/-! # Reading a split quotient scale in an independent chart -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.HarmonicAnalysis
  Langlands.LocalFactor Langlands.LocalFactor.Archimedean ArchimedeanFactors _root_.MeasureTheory
  WeylLift WeylLift.CompactLabel Module
open scoped NNReal

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P S T : ParabolicPair R} {F : Type*} [RCLike F]

namespace RootBases

/-- Nonzero field parameters at which the upper element is the exponential of a
fixed weight basis vector. -/
def parameters (B : RootBases S) (φ : SL2.G F →* G) : Set F :=
  {x | x ≠ 0 ∧ φ (sl2Upper x) ∈ B.basisExp}

theorem mem_parameters (B : RootBases S) {φ ψ : SL2.G F →* G} (p : OppositeImages φ ψ)
    {x : F} (hx : x ∈ B.parameters φ) : p.upper x ∈ B.parameters ψ := by
  exact ⟨(map_ne_zero_iff p.upper p.upper.injective).mpr hx.1, p.upper_eq x ▸ hx.2⟩

/-- Measure of the fixed basis read in one compact chart with the two specified
root images. Only the field and the measure scale of the single term are used. -/
def ReferenceVolume (B : RootBases S) (r : ℝ≥0) (A D : Set G) (d : ℝ≥0) : WallSpectrum → Prop
  | ⟨[(_, .real _ c _ _)]⟩ =>
    ∃ ψ : SL2.G ℝ →* G, RootImages ψ A D ∧ ψ sl2Weyl ∈ R.maximalCompact ∧
      ∀ x ∈ B.parameters ψ, (c : ℝ) * |x| = (d : ℝ) * r
  | ⟨[(_, .complex _ c _ _)]⟩ =>
    ∃ ψ : SL2.G ℂ →* G, RootImages ψ A D ∧ ψ sl2Weyl ∈ R.maximalCompact ∧
      ∀ x ∈ B.parameters ψ, ∀ y ∈ B.parameters ψ, x ≠ y →
        (c : ℝ) * 2 * OppositeImages.unsignedArea x y = (d : ℝ) * (r : ℝ) ^ 2
  | _ => False

namespace ReferenceVolume

variable {B : RootBases S} {r d c : ℝ≥0} {A D : Set G} {hc : 0 < c} {m : ℕ+}

theorem real {a : ℝˣ} {X : RealBlocks}
    (h : B.ReferenceVolume r A D d ⟨[(m, .real a c hc X)]⟩)
    {φ : SL2.G ℝ →* G} (e : RootImages φ A D) (hw : φ sl2Weyl ∈ R.maximalCompact)
    {x : ℝ} (hx : x ∈ B.parameters φ) : (c : ℝ) * |x| = (d : ℝ) * r := by
  have := R.t2Space
  obtain ⟨ψ, f, hk, hv⟩ := h
  obtain ⟨p⟩ := OppositeImages.of_ranges e.embedding f.embedding
    (e.upper.trans f.upper.symm) (e.lower.trans f.lower.symm).le
  rw [← p.real_length R.isCompact_maximalCompact f.embedding hw hk x]
  exact hv _ (B.mem_parameters p hx)

theorem complex {a : ℂˣ} {X : ComplexBlocks}
    (h : B.ReferenceVolume r A D d ⟨[(m, .complex a c hc X)]⟩)
    {φ : SL2.G ℂ →* G} (e : RootImages φ A D) (hw : φ sl2Weyl ∈ R.maximalCompact)
    {x y : ℂ} (hx : x ∈ B.parameters φ) (hy : y ∈ B.parameters φ) (hne : x ≠ y) :
    (c : ℝ) * 2 * OppositeImages.unsignedArea x y = (d : ℝ) * (r : ℝ) ^ 2 := by
  have := R.t2Space
  obtain ⟨ψ, f, hk, hv⟩ := h
  obtain ⟨p⟩ := OppositeImages.of_ranges e.embedding f.embedding
    (e.upper.trans f.upper.symm) (e.lower.trans f.lower.symm).le
  rw [← p.complex_area R.isCompact_maximalCompact f.embedding hw hk x y]
  exact hv _ (B.mem_parameters p hx) _ (B.mem_parameters p hy) (p.upper.injective.ne hne)

end ReferenceVolume
end RootBases

theorem SplitRadical.basisParam_mem {Q : ParabolicPair P.zeroLevi} {w : WeylLift Q Q}
    {ι : SL2.G F →ₜ* P.zeroLeviSubgroup} (p : SplitRadical ι Q)
    (B : RootBases S) (b : WeylLift S (P.refinement Q)) (hQ : Q.IsMinimal) (hw : ι sl2Weyl = w.rep)
    {n : ℕ} (hn : finrank ℝ F = n) (i : Fin n) :
    p.basisParam B b hQ hw hn i ∈ B.parameters (SplitRadical.targetChart ι b) := by
  refine ⟨?_, p.targetChart_basis B b hQ hw hn i⟩
  exact (map_ne_zero_iff (p.integrationCoord hQ hw).symm
    (p.integrationCoord hQ hw).symm.injective).mpr ((B.inversionBasis b w.ambient).ne_zero _)

private local instance (w : WeylLift P T) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift P T) : BorelSpace w.domain := ⟨rfl⟩

variable [MeasurableSpace G] [BorelSpace G] {U : Subgroup G} {χ : U →* ℂˣ}

set_option maxHeartbeats 1500000 in
theorem SplitWall.scale_eq {w : WeylLift P T}
    {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {ω : Dual ℂ σ.Space}
    {a j : JacquetCell U} {η : Measure w.domain} {L : WallSpectrum} {H : P.splitPart} {q : ℝ≥0}
    (s : SplitWall R χ w σ ω a j η L H q) {B : RootBases S} {r d : ℝ≥0} (hr : r ≠ 0)
    (b : WeylLift S T) (hb : b.rep ∈ R.maximalCompact) (hk : w.rep ∈ R.maximalCompact)
    (hη : η = B.rootVolume r b w) (hv : B.ReferenceVolume r (b.targetUpper w) (b.targetLower w) d L) :
    q = d := by
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr
  cases s with
  | @real P Q w σ ℓ ι _ _ p hw _ _ _ _ _ _ _ c hc _ _ cells η =>
    subst η
    apply NNReal.eq
    rw [p.real_scale B b cells.minimal hw c hc hr]
    have ht := hv.real (p.targetChart_images b cells.minimal hw)
      (SplitRadical.targetChart_compact b hw hb hk)
      (p.basisParam_mem B b cells.minimal hw (finrank_self ℝ) 0)
    rw [ht, mul_div_cancel_right₀ _ hr']
  | @complex P Q w σ ℓ ι _ _ p hw _ _ _ _ _ _ _ c hc _ _ cells η =>
    subst η
    apply NNReal.eq
    rw [p.complex_scale B b cells.minimal hw c hc hr]
    have hm := p.basisParam_mem B b cells.minimal hw Complex.finrank_real_complex
    have ht := hv.complex (p.targetChart_images b cells.minimal hw)
      (SplitRadical.targetChart_compact b hw hb hk) (hm 0) (hm 1)
      ((p.basisParam_injective B b cells.minimal hw Complex.finrank_real_complex).ne zero_ne_one)
    unfold OppositeImages.unsignedArea at ht
    rw [ht, mul_div_cancel_right₀ _ (pow_ne_zero 2 hr')]

namespace RootSpectrum

variable {D : RootSpectrum S} {q : Dual ℝ S.splitPart → ℝ≥0} {B : RootBases S} {r d : ℝ≥0}
  {σ : HilbertRepresentation.{v,b} S.zeroLeviSubgroup} {cells : CompactLabel S → JacquetCell U}
  {ω : Dual ℂ σ.Space} {α : Dual ℝ S.splitPart}

theorem RealizedAt.scale_eq (s : D.RealizedAt q B r σ cells χ ω α) (hr : r ≠ 0)
    (hv : B.ReferenceVolume r (S.rayExp (-α)) (S.rayExp α) d (D.blocks α)) : q α = d := by
  obtain ⟨l,n,ha,he,wall⟩ := s
  obtain ⟨hu,hl⟩ := l.lift.target_rays n.lift ha he
  apply wall.scale_eq hr n.lift n.compact (ratio_compact l n) rfl
  rwa [hu, hl]

theorem SplitWalls.scale_eq (s : D.SplitWalls q B r σ cells χ ω) (hr : r ≠ 0)
    (ha : α ∈ S.rootDirections.roots)
    (hv : B.ReferenceVolume r (S.rayExp (-α)) (S.rayExp α) d (D.blocks α)) : q α = d :=
  (s.exists_wall ha).scale_eq hr hv

end RootSpectrum
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
