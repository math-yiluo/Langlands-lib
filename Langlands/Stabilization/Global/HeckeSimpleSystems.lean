import Langlands.Stabilization.Global.HeckeSimpleForms
import Langlands.Stabilization.Global.HeckeSimpleSpectrum

/-! # Spectral systems for the simple terms of a twisted comparison -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 3200000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction

namespace Langlands.Stabilization.Global
open HeckeSpectrum Spectral HeckeOrigin
open Spectral.AdelicTwist.Stability
universe r u v w z
variable {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E]
  [Algebra F E] {C : CuspidalData.{z}} {n : ℕ} {X : HeckeStage F}
  {Φ : HeckeParameter X E C n} {R : HeckeRanks F E C}

namespace HeckeLower
variable (L : HeckeLower R n)

/-- A nonempty residual selection at one level of the smaller group. -/
def Selected : Prop :=
  ∃ V, ∃ h : L.G.X.V ⊆ V, let J := L.G.D.level V h
    ∃ a : J.pairs, J.radius a = L.t ∧ L.G.T.transfer.val (classOf (J.family a)) = L.c ∧
      (J.ordinaryParts L.G.D.reductive a).Nonempty

theorem discrete_iff_selected : L.Discrete ↔ L.Selected := by
  constructor
  · rintro ⟨b, V, h, ⟨a, ht, hc⟩, hb⟩
    exact ⟨V, h, a, ht, hc, b, hb⟩
  · rintro ⟨V, h, a, ht, hc, b, hb⟩
    exact ⟨b, V, h, ⟨a, ht, hc⟩, hb⟩

end HeckeLower

namespace HeckeLevi
variable {Y : HeckeStage F} [IsAffineHom Y.G.X.hom] [LocallyOfFiniteType Y.G.X.hom]
  {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  {κ : Type} (H : HeckeLevi Y A κ) (Φ : HeckeParameter X E C n) (R : HeckeRanks F E C)
  {V : Finset (FinitePlace F)} (J : HeckeJoint Y V) (q : ↥(Y.U.CA Y.D) → X.U.CA X.D)

/-- Standard block rule for a selected inducing part. It reads the label
of that pair and, when present, a selection on the residual group. -/
def Inducing : Prop :=
  ∀ (a : J.pairs) (j : H.family.Pair),
    ∀ b ∈ (selected (J.label a) Y.U.K V H.B (H.terms V)).selected j.1,
    ∃ s : FormalSum C.Class, 0 < GlobalGL.degree s ∧
      let reads := fun r => Φ.Reads (J.radius a) (q (classOf (J.family a)))
        (fun k => Φ.arch s k + Φ.arch (dual C s) k + Φ.arch r k)
        (fun w => Φ.poly s w * Φ.poly (dual C s) w * Φ.poly r w)
      (2 * GlobalGL.degree s = n ∧ reads 0) ∨
      ∃ L : HeckeLower R n, 2 * GlobalGL.degree s + L.n = n ∧ L.Selected ∧
        ∀ r ∈ L.summands, reads r

theorem sources (h : H.Inducing Φ R J q) (t : ℝ) (c : X.U.CA X.D) :
    H.Sources Φ R J q t c := by
  rintro a ⟨rfl, rfl⟩ j ⟨b, hb⟩
  obtain ⟨s, hs, h₀ | ⟨L, hd, hl, hr⟩⟩ := h a j b hb
  · exact ⟨s, hs, Or.inl h₀⟩
  · exact ⟨s, hs, Or.inr ⟨L, hd, L.discrete_iff_selected.mpr hl, hr⟩⟩

end HeckeLevi

namespace HeckeDiagram.Twisted.SimpleSites
variable {Idx : Type u} {A : Diagram.{r,u} F Idx} {D : HeckeDiagram A}
  [LocallyOfFiniteType X.G.X.hom]
  {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w}
  {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram I}
  {B : AdelicEndoscopicFamily.{v,w,v,w,0} S} {P : D.Twisted B}
  (Z : P.SimpleSites) (Φ : HeckeParameter X E C n) (R : HeckeRanks F E C)

/-- Ordinary models at the simple sites of this very diagram, with the
product formulas for the remaining data and their proper descendants. -/
structure Spectra where
  model : ∀ j : Z.simple, letI := Z.affine j.val
    letI := Z.finiteType j.val
    (Z.ordinary j).Model.{v,w}
  reads : ∀ j : Z.simple, letI := Z.affine j.val
    letI := Z.finiteType j.val
    (model j).Reads (D.C (P.site j.val))
  inducing : ∀ (j : Z.simple) V h, letI := Z.affine j.val
    letI := Z.finiteType j.val
    (model j).H.Inducing Φ R ((model j).discrete.level V h) (P.M j.val).T.transfer.val
  products : ∀ (j : Z.simple) t, 0 ≤ t → Z.Products Φ R j t
  symmetric : P.system.SymmetricTransfer Z.σ
  factors : ∀ t, 0 ≤ t → ∀ j, j ∉ Z.simple → ∀ U W,
    (P.system.Y j).StableExpansion (P.forms t j) U W →
    Φ.Factors R t (Y := P.system.Y j) (Z.σ j) (P.M j).T.transfer.val W

namespace Spectra
variable {Z Φ R} (Q : Z.Spectra Φ R) (h : D.Inputs)

def family (W' : ℝ → P.system.Classes) : P.system.SimpleFamily Φ W' B.L B.a :=
  letI := Z.affine
  letI := Z.finiteType
  { Z.family Φ h W' with D := fun j => (Q.model j).discrete }

variable {L : ℝ → X.D.space →ₗ[ℂ] ℂ} {U : ℝ → X.U.LevelParts X.D}
  {W : ℝ → X.U.ClassParts X.D} {U' : ℝ → P.system.Levels} {W' : ℝ → P.system.Classes}
  (he : P.system.Expansions L U P.forms W U' W')

/-- Keep the proper transfer problem, changing only the discrete display
on the simple group. -/
def proper (he : P.system.Expansions L U P.forms W U' W')
    (t : ℝ) (ht : 0 ≤ t) (j : Z.simple) :
    ((Q.family h W').stage j).ProperSystem.{z,0} R t :=
  let O := Z.properSystem Φ R h j t ht (Q.products j t ht) he
  ⟨O.I, O.L, O.U, O.W, O.trace, O.classes, O.stable, O.E, O.B, O.admissible,
    O.L', O.U', O.C', O.expansions, O.total, O.σ, O.symmetric, O.product⟩

def spectral (hr : HeckeRealizationStatement.{v,w}) (hl : HeckeRealization.Laws.{v,w})
    (t : ℝ) (ht : 0 ≤ t) (j : Z.simple) :
    ((Q.family h W').stage j).SpectralSystem.{z,0,0,0} R t (Q.proper h he t ht j) := by
  let _ := Z.affine j.val
  let _ := Z.finiteType j.val
  let m := Q.model j
  let _ := m.height
  exact { V := m.M.A
          κ := m.M.κ
          H := m.H
          regular := m.M.classes
          ordinary := m.ordinary
          partition := m.partition.2 _
          traceClass := m.traceClass _ t
          spectral := fun V hv => m.radius _ hr hl (Q.reads j) V hv t ht
          proper := fun c V hv => m.H.sources Φ R _ _ (Q.inducing j V hv) t c }

variable (hr : HeckeRealizationStatement.{v,w}) (hl : HeckeRealization.Laws.{v,w})

include Q he in
theorem product {t : ℝ} (ht : 0 ≤ t) (c : X.U.CA X.D) (j : B.J) (hj : j ∉ Z.simple)
    (f : (P.system.Y j).D.space) (hf : f.val ∈ (P.system.Y j).D.symmetric (Z.σ j))
    (hne : (P.system.Y j).component (P.M j).T.transfer.val (W' t j) c f ≠ 0) :
    Φ.ProductSource R t c :=
  (Q.factors t ht j hj _ _ (he.stable t ht j)).source f hf hne

include Q he in
theorem no_product (hb : R.Below n) (hs : Φ.Separates) (t : ℝ) (ht : 0 ≤ t) (c : X.U.CA X.D)
    (hc : ¬ Φ.Occurs t c) (j : B.J) (hj : j ∉ Z.simple)
    (f : (P.system.Y j).D.space) (hf : f.val ∈ (P.system.Y j).D.symmetric (Z.σ j)) :
    (P.system.Y j).component (P.M j).T.transfer.val (W' t j) c f = 0 := by
  by_contra hn
  exact (((heckeInduction.{z,0,0} heckeBlocks Φ R hb hs).2 t c).2.2 hc).1
    (Q.product he ht c j hj f hf hn)

/-- Transport the invariant trace and its ordinary level expansion back to
the original discrete selections. -/
theorem original (j : Z.simple) (t : ℝ) (c : X.U.CA X.D)
    (a : ((Q.family h W').stage j).Reduced t c) :
    ((Z.family Φ h W').stage j).Reduced t c := by
  let _ := Z.affine j.val
  let _ := Z.finiteType j.val
  let G := (Z.family Φ h W').stage j
  have ht := ((Q.model j).isTrace_iff G.T.transfer.val t c _).mp a.trace
  have hp := ((Z.ordinary j).partition_of_spherical heckePartition (Q.model j).spherical).2
    G.T.transfer.val
  exact ⟨ht, ((heckeDiscrete heckeLevels G.X G.D G.T.transfer.val t c (hp.cover t c)
    (fun f => (ht f).1)).2 _).mp ht, a.stable⟩

include hr hl in
theorem reduce (hb : R.Below n) (hs : Φ.Separates) (t : ℝ) (ht : 0 ≤ t) (c : X.U.CA X.D)
    (hc : ¬ Φ.Occurs t c) (j : Z.simple) :
    let G := (Q.family h W').stage j
    let O := Q.proper h he t ht j
    let T₀ := Q.spectral h he hr hl t ht j
    (∀ e (g : (O.B.Y e).D.space), g.val ∈ (O.B.Y e).D.symmetric (O.σ e) →
      (O.B.Y e).component (G.T.transfer.val ∘ (O.B.M e).T.transfer.val) (O.C' e) c g = 0) ∧
    (∀ V hV, let J := G.D.level V hV
      T₀.H.EmptyProper J (J.fibre (G.T.transfer.val ∘ classOf) t c)) ∧
    G.Reduced t c ∧ ((Z.family Φ h W').stage j).Reduced t c := by
  let G := (Q.family h W').stage j
  have a := (heckeReduction.{z,0,0,0} heckeBlocks heckeInduction heckeLevels heckeDescent
    heckeTerm heckeSum fixedRadius heckeJoint heckeOrdinary heckeDiscrete heckeSplit
    G R t (Q.proper h he t ht j)).2 hb hs c hc
  have b := a.2.2 (Q.spectral h he hr hl t ht j)
  exact ⟨a.1, b.1, b.2, Q.original h j t c b.2⟩

end Spectra
end HeckeDiagram.Twisted.SimpleSites

/-- At an excluded pair, both sorts of proper contributions disappear.
The ordinary reduction holds for the enlarged and original displays. -/
def HeckeSimpleSystemsStatement : Prop :=
  ∀ (hr : HeckeRealizationStatement.{v,w}) (hl : HeckeRealization.Laws.{v,w})
    {F : Type} [Field F] [NumberField F] {Idx : Type u} {A : Diagram.{r,u} F Idx}
    {D : HeckeDiagram A} {X : HeckeStage F}
    [LocallyOfFiniteType X.G.X.hom]
    {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w}
    {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram I}
    {B : AdelicEndoscopicFamily.{v,w,v,w,0} S} {P : D.Twisted B}
    {E : Type} [Field E] [NumberField E] [Algebra F E] {C : CuspidalData.{z}} {n : ℕ}
    (Z : P.SimpleSites) (Φ : HeckeParameter X E C n) (R : HeckeRanks F E C)
    (Q : Z.Spectra Φ R) (h : D.Inputs) {L : ℝ → X.D.space →ₗ[ℂ] ℂ}
    {U : ℝ → X.U.LevelParts X.D} {W : ℝ → X.U.ClassParts X.D}
    {U' : ℝ → P.system.Levels} {W' : ℝ → P.system.Classes}
    (he : P.system.Expansions L U P.forms W U' W'),
    R.Below n → Φ.Separates → ∀ t (ht : 0 ≤ t) c, ¬ Φ.Occurs t c →
    (∀ j, j ∉ Z.simple → ∀ f : (P.system.Y j).D.space,
      f.val ∈ (P.system.Y j).D.symmetric (Z.σ j) →
      (P.system.Y j).component (P.M j).T.transfer.val (W' t j) c f = 0) ∧
    ∀ j : Z.simple, let G := (Q.family h W').stage j
      let O := Q.proper h he t ht j
      let T₀ := Q.spectral h he hr hl t ht j
      (∀ e (g : (O.B.Y e).D.space), g.val ∈ (O.B.Y e).D.symmetric (O.σ e) →
        (O.B.Y e).component (G.T.transfer.val ∘ (O.B.M e).T.transfer.val) (O.C' e) c g = 0) ∧
      (∀ V hV, let J := G.D.level V hV
        T₀.H.EmptyProper J (J.fibre (G.T.transfer.val ∘ classOf) t c)) ∧
      G.Reduced t c ∧ ((Z.family Φ h W').stage j).Reduced t c

end Langlands.Stabilization.Global
