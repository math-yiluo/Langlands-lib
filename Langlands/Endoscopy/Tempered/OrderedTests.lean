import Langlands.Endoscopy.Tempered.OrbitCoordinates
import Langlands.Endoscopy.Tempered.TableWeakStatement
import Langlands.Endoscopy.Tempered.ResidualFactorTransferStatement
import Langlands.TraceFormula.PiOrbitalProductFormula

/-! # Ordered endoscopic tests and the local simultaneous comparison -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open Simultaneous HarmonicAnalysis MeasureTheory Langlands.Endoscopy.Classification Packet TraceFormula QuotientIntegration
attribute [local instance] quotientMeasurable quotientBorel
universe u v w i g r o a G f h

namespace Simultaneous
variable {H : Type g} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [T2Space H] [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]

/-- Reference orbital data are evaluated before imposing outer invariance. -/
abbrev smoothSpace (μ : Measure H) [μ.IsHaarMeasure] : Space (SchwartzBruhat H) where
  G := H
  μ := μ
  outer := ∅
  eval f := f
  continuous f := f.locallyConstant.continuous
  compact f := f.hasCompactSupport
  invariant _ _ h := False.elim h

variable {μ : Measure H} [μ.IsHaarMeasure]

/-- The orbital sum as a linear functional on all tests. -/
def Orbits.form (O : Orbits (smoothSpace μ)) : Distribution H :=
  ∑ j, O.weight j • orbitalIntegralLinear (O.point j) (O.measure j).quotient
    (fun f => O.integrable f j)

theorem Orbits.form_apply (O : Orbits (smoothSpace μ)) (f : SchwartzBruhat H) :
    O.form f = O.raw f := by
  unfold form raw
  erw [LinearMap.sum_apply]
  rfl

theorem Orbits.raw_average (O : Orbits (smoothSpace μ)) (c : H ≃ₜ* H)
    (hc : Measure.map c.symm μ = μ) (C : Orbits.Coordinates c.symm O O)
    (f : SchwartzBruhat H) : O.raw (outerAverage c f) = O.raw f := by
  have eq : O.form (Hecke.TestFunction.pullback c.symm.toHomeomorph f) = O.form f := by
    rw [form_apply, form_apply]
    exact C.raw_comp hc f
  rw [← form_apply, outerAverage, map_smul, map_add, eq, smul_eq_mul, form_apply]
  ring

end Simultaneous

/-- Restrict a full product test to the ordered pair and use the indicated chart. -/
def pairRestriction (L R : LocalGroup.{g}) {Z : Type G} [Group Z] [TopologicalSpace Z]
    (δ : Z ≃ₜ* connectedPair L R) :
    SchwartzBruhat (L.X × R.X) →ₗ[ℂ] SchwartzBruhat Z :=
  (Hecke.TestFunction.pullback δ.toHomeomorph).toLinearMap.comp
    (SchwartzBruhat.restrictClosed (Z := (connectedPair L R : Set (L.X × R.X)))
      (L.identity.isClosed.prod R.identity.isClosed))

theorem pairExtension_restriction (L R : LocalGroup.{g}) {Z : Type G} [Group Z]
    [TopologicalSpace Z] (δ : Z ≃ₜ* connectedPair L R) (p : SchwartzBruhat (L.X × R.X))
    (hp : ∀ x, x ∉ connectedPair L R → p x = 0) :
    pairExtension L R δ (pairRestriction L R δ p) = p := by
  ext x
  unfold pairExtension
  rw [LinearMap.comp_apply]
  by_cases hx : x ∈ connectedPair L R
  · erw [SchwartzBruhat.extendZero_apply_of_mem (U := (connectedPair L R : Set (L.X × R.X))) _ _ hx]
    change p (δ (δ.symm ⟨x, hx⟩)).val = p x
    rw [δ.apply_symm_apply]
  · erw [SchwartzBruhat.extendZero_apply_of_not_mem (U := (connectedPair L R : Set (L.X × R.X))) _ _ hx, hp x hx]

theorem packetAtZero_apply {W : Type u} [Group W] [TopologicalSpace W]
    {K : Option (Quadratic W)} (B : PacketTable.{u,v,w,i,g,r,o} K)
    (P : ECR.Parameter.{u,v,w,i} B.C)
    (R : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (r+1),o} B.S P)
    (p : B.S.ConnectedTest P.group) :
    packetAtZero B P R p.val = B.S.connectedValue P R p := by
  unfold packetAtZero
  erw [LinearMap.smul_apply, LinearMap.sum_apply]
  rfl

namespace TablePlace
variable (P : TablePlace.{u,v,w,i,g,r,o,a})

abbrev positiveGroup := P.B.Y.group P.pair.split.pos.param.group
abbrev negativeGroup := P.B.Y.group P.pair.split.neg.param.group
abbrev orderedPair := connectedPair P.positiveGroup P.negativeGroup

def productTest (p : P.pair.Tests) : SchwartzBruhat (P.positiveGroup.X × P.negativeGroup.X) :=
  SchwartzBruhat.tensor p.1.val p.2.val

def productForm : Distribution (P.positiveGroup.X × P.negativeGroup.X) :=
  Distribution.tensor (packetAtZero P.B P.pair.split.pos.param P.pair.posPacket)
    (packetAtZero P.B P.pair.split.neg.param P.pair.negPacket)

theorem productTest_support (p : P.pair.Tests) (x : P.positiveGroup.X × P.negativeGroup.X)
    (hx : x ∉ P.orderedPair) : P.productTest p x = 0 := by
  change p.1.val.val x.1 * p.2.val.val x.2 = 0
  by_cases h : x.1 ∈ P.positiveGroup.identity
  · rw [p.2.property x.2 (fun h' => hx ⟨h, h'⟩), mul_zero]
  · rw [p.1.property x.1 h, zero_mul]

theorem productForm_test (p : P.pair.Tests) :
    P.productForm (P.productTest p) = P.pair.value p := by
  unfold productForm productTest
  rw [Distribution.tensor_apply_tensor, packetAtZero_apply, packetAtZero_apply]
  rfl

variable {F : Type f} {S : Space.{G,f} F}

/-- Realize the projected source test whenever the allowed tests contain all
smooth tests fixed by the specified outer symmetries. -/
theorem realizeAverage (e : S.G ≃ₜ* P.H) (hi : Function.Involutive P.c)
    (ho : ∀ ω ∈ S.outer, ∀ y, e (ω y) = e y ∨ e (ω y) = P.c (e y))
    (hf : ∀ t : SchwartzBruhat P.H, (∀ ω ∈ S.outer, ∀ y, t (e (ω y)) = t (e y)) →
      ∃ f, S.eval f = t ∘ e) :
    ∃ φ : SchwartzBruhat P.H → F, ∀ f, S.eval (φ f) = outerAverage P.c f ∘ e := by
  refine Classical.axiomOfChoice (β := fun _ => F)
    (r := fun (f : SchwartzBruhat P.H) x => S.eval x = outerAverage P.c f ∘ e) ?_
  intro f
  apply hf
  intro ω hω y
  rcases ho ω hω y with h | h
  · rw [h]
  rw [h]
  have hs (z : P.H) : P.c.symm z = P.c z :=
    P.c.injective ((P.c.apply_symm_apply z).trans (hi z).symm)
  change (2 : ℂ)⁻¹ * (f (P.c (e y)) + f (P.c.symm (P.c (e y)))) =
    (2 : ℂ)⁻¹ * (f (e y) + f (P.c.symm (e y)))
  rw [P.c.symm_apply_apply, hs, add_comm]

/-- Comparison of reference orbital sums with the two localized lists of
rational classes. The target distribution is specified on the full smooth
space via extension from the connected product. -/
theorem orderedTests [LocallyCompactSpace P.H] [P.haar.IsHaarMeasure]
    [LocallyCompactSpace P.orderedPair] [MeasurableSpace P.orderedPair]
    [BorelSpace P.orderedPair] (ν : Measure P.orderedPair) [ν.IsHaarMeasure]
    (T : Transfer.{G,f,h} S) (e : S.G ≃ₜ* P.H) (δ : T.target.G ≃ₜ* P.orderedPair)
    (he : Measure.map e S.μ = P.haar) (hd : Measure.map δ T.target.μ = ν)
    (hi : Function.Involutive P.c) (hc : Measure.map P.c.symm P.haar = P.haar)
    (ho : ∀ ω ∈ S.outer, ∀ y, e (ω y) = e y ∨ e (ω y) = P.c (e y))
    (hf : ∀ t : SchwartzBruhat P.H, (∀ ω ∈ S.outer, ∀ y, t (e (ω y)) = t (e y)) →
      ∃ f, S.eval f = t ∘ e)
    (hp : ∀ t : SchwartzBruhat T.target.G, ∃ p, T.target.eval p = (t : T.target.G → ℂ))
    (hv : ∀ t : SchwartzBruhat T.target.G, T.distribution T.target.μ t =
      P.productForm (pairExtension P.positiveGroup P.negativeGroup δ t))
    (A : T.Regular → Orbits (smoothSpace P.haar)) (B : T.Regular → Orbits (smoothSpace ν))
    (src : ∀ γ, Orbits.Coordinates e (T.transfer γ) (A γ))
    (tgt : ∀ γ, Orbits.Coordinates δ (T.stable γ) (B γ))
    (sym : ∀ γ, Orbits.Coordinates P.c.symm (A γ) (A γ))
    (matchRef : ∀ f p, P.pair.Matches (P.extend f) p → ∀ γ,
      (A γ).raw f = (B γ).raw (fun x => P.productTest p x.val)) :
    ∃ (φ : SchwartzBruhat P.H → F) (ψ : P.pair.Tests → T.Y),
      (∀ f y, S.eval (φ f) y = outerAverage P.c f (e y)) ∧
      (∀ p, T.value (ψ p) = P.pair.value p) ∧
      (∀ f p, P.pair.Matches (P.extend f) p → T.Matches (φ f) (ψ p)) := by
  obtain ⟨φ, hφ⟩ := P.realizeAverage e hi ho hf
  let t (p : P.pair.Tests) := pairRestriction P.positiveGroup P.negativeGroup δ (P.productTest p)
  choose ψ hψ using fun p => hp (t p)
  refine ⟨φ, ψ, fun f y => congrFun (hφ f) y, ?_, ?_⟩
  · intro p
    rw [Transfer.value, hψ, hv]
    exact (congrArg P.productForm (pairExtension_restriction _ _ δ _
      (P.productTest_support p))).trans (P.productForm_test p)
  · intro f p hm γ
    change (T.transfer γ).raw (S.eval (φ f)) = (T.stable γ).raw (T.target.eval (ψ p))
    rw [hφ, hψ]
    refine ((src γ).raw_comp he (outerAverage P.c f)).trans ?_
    rw [(A γ).raw_average P.c hc (sym γ), matchRef f p hm γ]
    exact ((tgt γ).raw_comp hd (fun x => P.productTest p x.val)).symm

end TablePlace
end Langlands.Endoscopy.Tempered
