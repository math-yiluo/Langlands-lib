import Langlands.Stabilization.Global.HeckeFull
import Langlands.Stabilization.Global.HeckePartitionProof
import Langlands.Stabilization.Global.HeckeCanonical

/-! # Ordinary discrete parts and the full invariant trace on a simple group -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 3200000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.QuotientIntegration
open Langlands.Shimura Langlands.Shimura.LevelHecke
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction

namespace Langlands.Stabilization.Global
open HeckeSpectrum Spectral HeckeOrigin
universe r v w z

namespace HeckeStage.OrdinaryInputs

variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
  [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom] (I : X.OrdinaryInputs)

theorem chart : X.TestChart (X.ordinaryTwist I.smooth) I.levels where
  central := I.central
  theta := (I.joint X.V le_rfl).theta
  compact := rfl
  level := rfl
  infinite := by rw [I.ordinary]; rfl
  finite := ⟨ContinuousMonoidHom.id _, fun x => by rw [I.ordinary]; rfl⟩

def test : X.D.space ≃ (X.ordinaryTwist I.smooth).Test :=
  (heckeTestChart heckeLevels adelicUnitTest X _ _ I.chart).2.choose

theorem test_val (f : X.D.space) : (I.test f).val = f.val :=
  (heckeTestChart heckeLevels adelicUnitTest X _ _ I.chart).2.choose_spec.1 f

/-- Factorization on the outside double cosets of the discrete spectrum. -/
def Factorizes : Prop :=
  ∀ V, X.V ⊆ V → ∀ a : I.occurring V, ∀ g : awayPoints F X.G V,
    a.val.2 (doubleCoset (I.levels.away V) g) =
      ∏ᶠ v : {v : FinitePlace F // v ∉ V}, AdelicLevels.localValue (K := I.levels)
        a.val.2 v.val (atPlace F X.G (.inr v.val) g.val)

/-- A model at the ordinary origin. Only nonzero parts missed by the discrete
spectrum need additional Satake families. -/
structure Model where
  M : AdelicDiscreteModel (X.ordinaryTwist I.smooth)
  reference : Label F X.G M.induction.hsmooth
  noSplit : canonicalSubgroup F X.G = ⊥
  twist : M.B.ξ = 1
  linear : M.B.θa = 1
  intertwiner : M.B.U = LinearIsometryEquiv.refl ℂ _
  traces : M.family.HasCanonicalTraces
  ram : Finset (FinitePlace F)
  ramified : ram ⊆ X.V
  index : Type w
  S : AdelicSpectrum.{v,w} (X.ordinaryTwist I.smooth) I.levels ram index
  d : index → ℂ
  realizes : M.Realizes I.levels S I.norms d
  spherical : Ordinary.OutsideAlgebra.SphericalOff I.discrete.adelicLevels X.V
  factor : I.Factorizes
  additional : ∀ V, X.V ⊆ V → ∀ a : I.Pair V, a ∉ I.occurring V → S.part d V a.1 a.2 ≠ 0 →
    ∃ p : X.U.CAAt X.D V, AdelicLevels.Realizes (K := I.levels) a.2 p.val

namespace Model
variable {I} (P : I.Model.{v,w})

def pairs (V : Finset (FinitePlace F)) : Set (I.Pair V) :=
  I.occurring V ∪ {a | P.S.part P.d V a.1 a.2 ≠ 0}

theorem satake (V : Finset (FinitePlace F)) (h : X.V ⊆ V) (a : P.pairs V) :
    ∃ p : X.U.CAAt X.D V, AdelicLevels.Realizes (K := I.levels) a.val.2 p.val := by
  by_cases ha : a.val ∈ I.occurring V
  · let b : I.occurring V := ⟨a.val, ha⟩
    obtain ⟨p, hp⟩ := I.exists_family V h b
    refine ⟨p, rfl, hp, fun g => (P.factor V h b g).trans ?_⟩
    exact congrArg finprod (funext fun v => hp v.val v.property _)
  · exact P.additional V h a.val ha (a.property.resolve_left ha)

def display (V : Finset (FinitePlace F)) (h : X.V ⊆ V) : Display (X := X) P.S P.d V where
  good := h
  contains := P.ramified.trans h
  pairs := P.pairs V
  complete _ _ hn := Or.inr hn
  family a := (P.satake V h a).choose
  satake a := (P.satake V h a).choose_spec

def discrete : HeckeDiscrete X :=
  { I.discrete with level := fun V h => HeckeOrigin.joint I.chart I.norms (P.display V h)
                    omega := fun _ _ => rfl }

theorem full (V : Finset (FinitePlace F)) (h : X.V ⊆ V) :
    (P.discrete.level V h).Full I.reductive := fun _ ha => Or.inl ha

theorem partition : P.discrete.Selections ∧
    ∀ {Q : Type z} (q : ↥(X.U.CA X.D) → Q), P.discrete.Partition q :=
  heckePartition X P.discrete (fun _ _ _ _ => rfl)
    (P.discrete.characters_of_spherical P.spherical) P.full

theorem family_eq (V : Finset (FinitePlace F)) (h : X.V ⊆ V) (a : I.occurring V) :
    (P.discrete.level V h).family ⟨a.val, Or.inl a.property⟩ = (I.joint V h).family a :=
  (I.unique_family V h a).unique ((P.discrete.level V h).satake ⟨a.val, Or.inl a.property⟩)
    ((I.joint V h).satake a)

/-- Adding the missing terms to the trace formula leaves every global
isotypic selection of the ordinary discrete spectrum unchanged. -/
theorem parts_eq {Q : Type z} (q : ↥(X.U.CA X.D) → Q) (t : ℝ) (c : Q) :
    P.discrete.parts q t c = I.discrete.parts q t c := by
  ext E
  constructor
  · rintro ⟨V, h, ⟨a, ht, hc⟩, hE⟩
    let b : I.occurring V := ⟨a.val, E, hE⟩
    refine ⟨V, h, ⟨b, ht, ?_⟩, hE⟩
    change q (classOf ((I.joint V h).family b)) = c
    rw [← P.family_eq V h b]
    exact hc
  · rintro ⟨V, h, ⟨a, ht, hc⟩, hE⟩
    refine ⟨V, h, ⟨⟨a.val, Or.inl a.property⟩, ht, ?_⟩, hE⟩
    exact (congrArg (q ∘ classOf) (P.family_eq V h a)).trans hc

theorem isTrace_iff {Q : Type z} (q : ↥(X.U.CA X.D) → Q) (t : ℝ) (c : Q)
    (R : X.D.space →ₗ[ℂ] ℂ) : P.discrete.IsTrace q t c R ↔ I.discrete.IsTrace q t c R := by
  let traceOn (A : Set I.discrete.Parts) := ∀ f : X.D.space,
    let T := summandCompression (SelectedTrace.space A)
      (canonicalIntegratedAction F X.G I.reductive f.val (I.discrete.test f))
    IsTraceClass T ∧ R f = operatorTrace T
  exact Iff.of_eq (congrArg traceOn (P.parts_eq q t c))

abbrev H := levi I.chart P.M P.reference

include P in
theorem inversion : ∀ x ∈ canonicalSubgroup F X.G, X.D.θ x = x⁻¹ := by
  intro x hx
  have h : x = 1 := Subgroup.mem_bot.mp (P.noSplit ▸ hx)
  rw [h, map_one, inv_one]

theorem height : Subsingleton P.M.A :=
  height_zero P.M fun z hz => (P.M.theta z).trans ((I.chart.theta z).symm.trans (P.inversion z hz))

theorem ordinary : P.H.Ordinary := by
  refine ⟨?_, MulEquiv.ext (fun x => (P.M.theta x).trans ((I.chart.theta x).symm.trans
    (DFunLike.congr_fun I.ordinary x))), P.M.omega, P.M.origin, P.twist, P.linear, P.intertwiner⟩
  let _ := P.height
  let b := stdOrthonormalBasis ℝ P.M.A
  have hp : (parallelepiped b).Nonempty := Set.Nonempty.image _ (Set.nonempty_Icc.mpr zero_le_one)
  rw [← Subsingleton.eq_univ_of_nonempty hp, b.volume_parallelepiped]

theorem traceClass {Q : Type z} (q : ↥(X.U.CA X.D) → Q) (t : ℝ) (c : Q) (f : X.D.space) :
    IsTraceClass (P.discrete.operator q t c f) := by
  obtain ⟨R⟩ := (nonempty_countedSpectrum_iff_canonicalTraceClass I.smooth).mpr P.traces.1
  exact P.discrete.operator_traceClass R q t c f

variable {Y : Site.{r} F} (C : HeckeComponent Y X)

def Reads : Prop :=
  ∀ t, 0 ≤ t → ∀ f : X.D.space, Nonempty (C.Dictionary P.S I.norms P.d t f (I.test f))

theorem radius (hr : HeckeRealizationStatement.{v,w}) (hl : HeckeRealization.Laws.{v,w})
    (h : P.Reads C) (V : Finset (FinitePlace F)) (hV : X.V ⊆ V) (t : ℝ) (ht : 0 ≤ t) :
    P.H.AtRadius (P.discrete.level V hV) t (C.invariant t) := by
  obtain ⟨L, _, e, _, _, ha⟩ := hr hl adelicUnitSum adelicLevelSum heckeRegroup heckeOrigin
    fixedRadius I.chart P.M P.reference I.test I.test_val P.S I.norms P.d P.inversion P.realizes
    P.display (fun W hW => HeckeCanonical.bounds I.chart P.M P.reference I.norms P.traces (P.display W hW))
  have eq : C.invariant t = L t := by
    ext f
    obtain ⟨a⟩ := h t ht f
    exact ((heckeDictionary heckeComponent heckeRegroup adelicUnitSum adelicLevelSum C P.S
      I.norms P.d f (I.test f)).1 t a).2.trans (e t f).symm
  rw [eq]
  exact (ha V hV t).choose_spec.2.2

end Model
end HeckeStage.OrdinaryInputs

/-- Use the full invariant trace at every level and the original global
discrete trace for every grouping of the spherical classes. -/
def HeckeSimpleSpectrumStatement : Prop :=
  HeckeRealizationStatement.{v,w} → HeckeRealization.Laws.{v,w} →
  ∀ {F : Type} [Field F] [NumberField F] {Y : Site.{r} F} {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom] (I : X.OrdinaryInputs)
    (P : I.Model.{v,w}) (C : HeckeComponent Y X), P.Reads C →
    Subsingleton P.M.A ∧ P.H.Ordinary ∧ P.discrete.Selections ∧
    (∀ V h t, 0 ≤ t → P.H.AtRadius (P.discrete.level V h) t (C.invariant t)) ∧
    ∀ {Q : Type z} (q : ↥(X.U.CA X.D) → Q), P.discrete.Partition q ∧
      ∀ t c, P.discrete.parts q t c = I.discrete.parts q t c ∧
        (∀ f, IsTraceClass (P.discrete.operator q t c f)) ∧
        ∃! R, I.discrete.IsTrace q t c R ∧ P.discrete.AtLevels q t c R

end Langlands.Stabilization.Global
