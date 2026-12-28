import Langlands.Stabilization.Ordinary.Spectral.RadiusWeights

/-! # Weight data from conjugacy in a common Weil presentation -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 300000
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.TraceFormula.TwistedDiscrete Langlands.Stabilization.Spectral
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeRegroup
open Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction
open Langlands.Endoscopy.Global Langlands.Endoscopy.Data Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Parameter Langlands.Stabilization.Coefficient
open Langlands.Endoscopy.Global.CoefficientProof

namespace Langlands.Stabilization.Ordinary.Spectral.FixedRadius

universe r u v w z

variable {F : Type} [Field F] [NumberField F] {R : Setting F} {c : R.Eell}
  {x : R.RealizedRepresentative c}

/-- The adelic datum is written in the ordinary Weil and matrix model, up to
conjugacy. Its centre coordinates can be chosen independently. -/
inductive CommonModel (x : R.RealizedRepresentative c) :
    ∀ {W : Type} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
      {a : W → ComplexGL L.n} {E : EndoscopicDatum L a}, GlobalData F E → Prop where
  | conjugate (y : R.Datum) (A : GlobalData F y.datum)
      (hp : A.projection = R.projection.toMonoidHom) (g : ComplexGL R.L.untwisted.n)
      (hg : x.datum.IsEquivalence y g) : CommonModel x A

private theorem sets_equiv {X Y : Type*} (eq : Nat.card X = Nat.card Y) (hy : Nat.card Y ≠ 0) :
    Nonempty (X ≃ Y) := by
  have : Finite X := (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero (eq ▸ hy))).2
  have : Finite Y := (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero hy)).2
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  exact ⟨Fintype.equivOfCardEq (by simpa [Nat.card_eq_fintype_card] using eq)⟩

private theorem compare_centres (y : R.Datum) (A : GlobalData F y.datum)
    (hp : A.projection = R.projection.toMonoidHom) (g : ComplexGL R.L.untwisted.n)
    (hg : x.datum.IsEquivalence y g) :
    let U := x.realization.globalData x.property.2 x.centreG x.centreH
    U.G.kernelOrder = A.G.kernelOrder ∧ U.H.kernelOrder = A.H.kernelOrder := by
  let U := x.realization.globalData x.property.2 x.centreG x.centreH
  obtain ⟨s, _, hs⟩ := x.datum.datum.split
  obtain ⟨hell, hcoc, p, hcont, hdense, G, H, rest⟩ := A
  change p = R.projection.toMonoidHom at hp
  subst p
  constructor
  · refine kernelOrder_eq (p := R.projection.toMonoidHom) R.dense U.G G 1
      (fun z hz => by simpa using hz) (fun z hz => by simpa using hz)
      (fun w => ⟨s w, x.datum.datum.le (hs w).1, (hs w).2⟩) ?_
    intro b hb
    simpa using hb
  · refine kernelOrder_eq (p := R.projection.toMonoidHom) R.dense U.H H g
      (fun z hz => conj_mem_centreH hg hz)
      (fun z hz => by simpa only [inv_inv] using conj_mem_centreH hg.symm hz)
      (fun w => ⟨s w, (hs w).1, (hs w).2⟩) ?_
    intro b hb
    have h := Setting.mem_group_of_isEquivalence hg hb
    change (g * b.1 * g⁻¹, 1 * b.2 * (1 : R.W)⁻¹) ∈ y.datum.group at h
    simpa only [inv_one, one_mul, mul_one] using h

/-- The hypotheses involve no numerical equality between global weights or their factors. -/
theorem CommonModel.factors {W : Type} [Group W] [TopologicalSpace W]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {E : EndoscopicDatum L a}
    {A : GlobalData F E} (h : CommonModel x A) (hr : L.toMatrixLGroup.IsReductiveModel)
    (hd : HasDiagonalCartan E.dual) : Nonempty (WeightData x A) := by
  have hn := (mwArthurCoefficient A hr hd).2.2.1.ne'
  have hG : A.G.kernelOrder ≠ 0 := by
    intro he
    exact hn (by simp [arthurCoefficient, k, he])
  have hH : A.H.kernelOrder ≠ 0 := by
    intro he
    exact hn (by simp [arthurCoefficient, k, he])
  have hb : barredCentreOrder E ≠ 0 := by
    intro he
    exact hn (by simp [arthurCoefficient, he])
  have ho : Nat.card E.Out ≠ 0 := by
    intro he
    exact hn (by simp [arthurCoefficient, he])
  cases h with
  | conjugate y B hp g hg =>
    obtain ⟨h₁, h₂⟩ := compare_centres y B hp g hg
    let U := x.realization.globalData x.property.2 x.centreG x.centreH
    obtain ⟨eG⟩ := sets_equiv (X := ↥(kerOne U.G.ρ U.G.smooth))
      (Y := ↥(kerOne B.G.ρ B.G.smooth)) h₁ hG
    obtain ⟨eH⟩ := sets_equiv (X := ↥(kerOne U.H.ρ U.H.smooth))
      (Y := ↥(kerOne B.H.ρ B.H.smooth)) h₂ hH
    obtain ⟨eb⟩ := sets_equiv (X := Barred x.datum.datum) (Y := Barred y.datum)
      (barredCentreOrder_eq hg) hb
    obtain ⟨eo⟩ := sets_equiv (card_out_eq hg) ho
    exact ⟨⟨eG, eH, eb, eo⟩⟩

variable {Idx : Type u} {A : Diagram.{r,u} F Idx} {D : HeckeDiagram A} {i : Idx}
  {P : D.Principal i} [LocallyOfFiniteType (D.X i).G.X.hom] [IsAffineHom (D.X i).G.X.hom]
  {T : AdelicTwist F (D.X i).G} {K : AdelicLevels F (D.X i).G}
  {ram : Finset (FinitePlace F)} {I : Type w} {S : AdelicSpectrum.{v,w} T K ram I}
  {B : AdelicEndoscopicFamily.{v,w,v,w,z} S} {N : AdelicSpectralNorms T} {d : I → ℂ}

/-- Construct the weight identifications of an ordinary cover from common models. -/
def OrdinaryCover.ofCommon {t : ℝ} (full : B.Exhausts false) (twist : B.L.twist = 1)
    (cocycle : B.a = 1) (red : B.L.toMatrixLGroup.IsReductiveModel)
    (cartan : ∀ j, HasDiagonalCartan (B.datum j).datum.dual)
    (X : ∀ φ, Display P B N d t φ)
    (rep : ∀ φ (j : ↥(B.E (X φ).V)), (A.site i).S.RealizedRepresentative
      (HeckeDiagram.elliptic _ ((X φ).classes j).val))
    (common : ∀ φ j, CommonModel (rep φ j) (B.globalData j.val)) : OrdinaryCover P B N d t where
  full := full
  twist := twist
  cocycle := cocycle
  reductive := red
  cartan := cartan
  display := X
  representative := rep
  factors φ j := Classical.choice ((common φ j).factors red (cartan j.val))

end Langlands.Stabilization.Ordinary.Spectral.FixedRadius
