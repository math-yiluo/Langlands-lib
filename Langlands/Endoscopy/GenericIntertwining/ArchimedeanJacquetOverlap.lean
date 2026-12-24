import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLevelReduction
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRefinementCone

/-! # Jacquet heredity along the inner parameter with fixed outer exponent -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean _root_.MeasureTheory Set

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P : ParabolicPair R} {Q : ParabolicPair P.zeroLevi}
  {σ : HilbertRepresentation.{v,b} Q.zeroLeviSubgroup}

theorem ParameterLine.refineInner {p : ℂ → Q.ComplexDual} (h : ParameterLine p)
    (y : P.ComplexDual) : ParameterLine (fun z => P.parabolicRefinementParameter Q (p z) y) := by
  obtain ⟨x, δ, rfl⟩ := h
  refine ⟨P.parabolicRefinementParameter Q x y, P.parabolicRefinementParameter Q δ 0, ?_⟩
  funext z
  apply LinearMap.ext
  intro H
  obtain ⟨⟨X, Y⟩, rfl⟩ := (P.refinementSplitEquiv Q).surjective H
  change P.parabolicRefinementParameter Q (x + z • δ) y _ =
    P.parabolicRefinementParameter Q x y _ + z * P.parabolicRefinementParameter Q δ 0 _
  simp only [ParabolicPair.parabolicRefinementParameter_apply]
  change x X + z * δ X + y Y = x X + y Y + z * (δ X + 0)
  rw [add_zero, add_right_comm]

variable [MeasurableSpace G] {U : Subgroup G} {χ : U →* ℂˣ} {V : Subgroup P.zeroLeviSubgroup}
  {ψ : V →* ℂˣ} {a : JacquetCell V} {c d : JacquetCell U} {ω : Module.Dual ℂ σ.Space}
  {x : Q.ComplexDual} {L : ∀ t, Whittaker.functionals V ψ (Ind Q σ t)}
  {Ω : ∀ t, Whittaker.functionals U χ (Ind (P.refinement Q) (P.refinementCoefficient Q σ) t)}

/-- For each inner direction, the outer integrals on flat families admit local
bounds on a connected open neighborhood of the two evaluation points, once
the outer exponent is sufficiently positive. -/
def InnerLineBounds (c : JacquetCell U) (χ : U →* ℂˣ) (x : Q.ComplexDual)
    (L : ∀ t, Whittaker.functionals V ψ (Ind Q σ t)) : Prop :=
  ∀ δ : Q.ComplexDual, ∃ b : ℝ, ∀ y ∈ P.positiveConeTranslate b,
    ∃ B : Set ℂ, IsOpen B ∧ IsPreconnected B ∧ 0 ∈ B ∧ 1 ∈ B ∧
      ∀ f : ∀ z : ℂ, WeylLift.refinedSource σ (x + z • δ) y,
        Flat (P.refinementCoefficient Q σ)
          (fun z : ℂ => P.parabolicRefinementParameter Q (x + z • δ) y) f →
        OuterBounds c χ (fun z : ℂ => L (x + z • δ)) (e := fun _ => y) f B

omit [MeasurableSpace G] in
private theorem changeParameter {T : ParabolicPair R}
    {τ : HilbertRepresentation.{v,b} T.zeroLeviSubgroup}
    (Φ : ∀ t, Whittaker.functionals U χ (Ind T τ t))
    {s t : T.ComplexDual} (h : s = t) (f : T.normalizedInductionSmooth τ t) :
    (Φ s).val ⟨f.val, by rw [h]; exact f.property⟩ = (Φ t).val f := by
  subst s
  rfl

/-- The chamber overlap and both continuations follow from the entire families.
Only estimates for the outer kernel are needed along the connecting line. -/
theorem CellProduct.heredity_in_cone [SFinite a.μ] (p : CellProduct a c d ψ χ)
    (hm : MeasurePreserving p.chart (a.μ.prod c.μ) d.μ)
    (hL : EntireJacquet a ψ σ ω L)
    (hΩ : EntireJacquet d χ (P.refinementCoefficient Q σ) ω Ω)
    (hb : InnerLineBounds c χ x L) :
    ∃ b : ℝ, ∀ y ∈ P.positiveConeTranslate b,
      Nonempty (HeredityData c χ σ x y (L x).val (Ω (P.parabolicRefinementParameter Q x y)).val) := by
  obtain ⟨s, hs⟩ := hL.restrict
  obtain ⟨t, ht⟩ := hΩ.restrict
  obtain ⟨x', hx', r, hr⟩ := P.exists_refinement_positive Q s t
  let v : ℂ → Q.ComplexDual := fun z => x + z • (x' - x)
  have hv : ParameterLine v := ⟨x, x' - x, rfl⟩
  have hv₀ : v 0 = x := by simp [v]
  have hv₁ : v 1 = x' := by simp [v]
  obtain ⟨b, h⟩ := hb (x' - x)
  refine ⟨max r b, fun y hy => ?_⟩
  obtain ⟨B, ho, hc, h0, h1, hbound⟩ := h y
    (fun α hα H hH => (le_max_right _ _).trans_lt (hy α hα H hH))
  have ha : v 1 ∈ Q.positiveConeTranslate s := hv₁.symm ▸ hx'
  have hd : P.parabolicRefinementParameter Q (v 1) y ∈ (P.refinement Q).positiveConeTranslate t := by
    rw [hv₁]
    exact hr y (fun α hα H hH => (le_max_left _ _).trans_lt (hy α hα H hH))
  let w := fun z => P.parabolicRefinementParameter Q (v z) y
  refine ⟨{ V := V
            ψ := ψ
            a := a
            d := d
            finite := inferInstance
            product := p
            measure := hm
            ω := ω
            v := v
            e := fun _ => y
            L := fun z => L (v z)
            H := fun z => Ω (w z)
            D := univ
            D' := univ
            A := v ⁻¹' Q.positiveConeTranslate s
            A' := w ⁻¹' (P.refinement Q).positiveConeTranslate t
            B := B
            inner := hs v hv ⟨1, ha⟩
            full := ht w (hv.refineInner y) ⟨1, hd⟩
            isOpen := ho
            connected := hc
            subset := fun _ _ => ⟨mem_univ _, mem_univ _⟩
            overlap := ⟨1, h1, ha, hd⟩
            bounds := hbound
            s := 0
            mem := h0
            hv := hv₀
            he := rfl
            innerValue := changeParameter L hv₀
            fullValue := changeParameter Ω (congrArg (fun z => P.parabolicRefinementParameter Q z y) hv₀) }⟩

theorem CellProduct.jacquetStages [SFinite a.μ] (p : CellProduct a c d ψ χ)
    (hm : MeasurePreserving p.chart (a.μ.prod c.μ) d.μ)
    (hs : SmoothWhittaker d χ (P.refinementCoefficient Q σ) ω)
    (hL : EntireJacquet a ψ σ ω L)
    (hΩ : EntireJacquet d χ (P.refinementCoefficient Q σ) ω Ω)
    (hb : InnerLineBounds c χ x L) : Nonempty (JacquetStages c χ σ x (L x).val Ω) := by
  obtain ⟨b, h⟩ := p.heredity_in_cone hm hL hΩ hb
  exact ⟨⟨d, ω, hs, hΩ, b, h⟩⟩

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
