import Langlands.Stabilization.Global.HeckePreliminary
import Langlands.Stabilization.Global.HeckeFull
import Langlands.Stabilization.Global.HeckeTwisted
import Langlands.Stabilization.Global.HeckeProperProof
import Langlands.Stabilization.Global.HeckeLevelsProof
import Langlands.Stabilization.Global.HeckeDescentProof
import Langlands.Stabilization.Global.HeckeTermProof
import Langlands.Stabilization.Global.HeckeSumProof
import Langlands.Stabilization.Global.HeckeComparisonProof
import Langlands.Stabilization.Global.HeckeReductionProof
import Langlands.Stabilization.Global.HeckeCorollaryProof
import Langlands.Stabilization.Global.HeckeInductionProof
import Langlands.Stabilization.Global.HeckeBlocksProof
import Langlands.Stabilization.Coefficient.DeltaProof
import Langlands.Stabilization.Coefficient.AutomorphismsProof

/-! # Simple terms of a twisted comparison on an ordinary diagram -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Data
open Langlands.Stabilization.Ordinary.Spectral
open DiscreteInduction

namespace Langlands.Stabilization.Global.HeckeDiagram
open HeckeSpectrum Spectral Coefficient
universe r u v w z
variable {F : Type} [Field F] [NumberField F] {Idx : Type u} {A : Diagram.{r,u} F Idx}
  {D : HeckeDiagram A}

/-- Invariant class coefficients of the component extension. -/
def invariantClasses (h : D.Inputs) (i : Idx) (t : ℝ) : (D.X i).U.ClassParts (D.X i).D :=
  if ht : 0 ≤ t then
    (heckeDescent heckeLevels _ _ (D.X i).levels _ _ _ (h.trace i t ht)).2.2.1.exists.choose
  else 0

theorem invariant_expands (h : D.Inputs) (i : Idx) (t : ℝ) (ht : 0 ≤ t) :
    Expands (D.X i).V ((D.C i).invariant t) (D.R i t) (invariantClasses h i t) := by
  rw [invariantClasses, dite_eq_left ht]
  exact (heckeDescent heckeLevels _ _ (D.X i).levels _ _ _ (h.trace i t ht)).2.2.1.exists.choose_spec

theorem lower_expands (h : D.Inputs) (i : Idx) (t : ℝ) (ht : 0 ≤ t) :
    ∃ (U : (D.proper i).Levels) (W : (D.proper i).Classes),
      ∀ c, ((D.proper i).Y c).StableExpansion (D.lower i t c) (U c) (W c) := by
  have he (c : ProperClass (A.site i).S) :=
    HeckeStage.stableExpansion_of_reduction heckeLevels heckeDescent heckeTerm heckeSum.{0,0}
      ((heckeProper D h i t ht).children c)
  choose U W hw using he
  exact ⟨U, W, hw⟩

/-- The target of a realized ordinary match has no coordinate away from
that designated by the transported auxiliary group. -/
theorem Inputs.target_other (h : D.Inputs) (i : Idx) (c : ProperClass (A.site i).S)
    {f : (D.X i).D.space} {g : (D.X (A.next i c)).D.space} (hm : (D.M i c).Matches f g)
    (k : (A.site (A.next i c)).S.G.Index)
    (hk : k ≠ (targetCoordinates (A.link i c).setup (A.link i c).levels.group).index) :
    (D.C (A.next i c)).extend g k = 0 := by
  obtain ⟨j, _, b, _, he, _⟩ := h.realizes i c f g hm
  rw [← he]
  exact ((A.link i c).levels.target j).adelic_other b k hk

namespace Twisted
variable {X : HeckeStage F} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
  {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w}
  {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram I}
  {B : AdelicEndoscopicFamily.{v,w,v,w,0} S} (P : D.Twisted B)

omit [IsAffineHom X.G.X.hom] in
theorem weight_pos (j : B.J) :
    0 < HeckeCentre.weight (B.datum j).datum P.modelOrder := by
  have hc : 0 < P.modelOrder := by
    generalize he : P.modelOrder = n
    have hm := P.model
    rw [he] at hm
    cases hm <;> decide
  have hz : 0 < barredCentreOrder (B.datum j).datum :=
    (deltaFacts (B.globalData j)).2.2.2.2.2.1
  have ho : Finite (B.datum j).datum.Out :=
    (automorphismIndices (B.globalData j) P.reductive (P.cartan j)).2.2.2.2.2.2.2.2.2.2.2
  have hn : 0 < Nat.card (B.datum j).datum.Out := Nat.card_pos
  unfold HeckeCentre.weight
  positivity

/-- The global Weil cocycle of each representative must be cohomologous
to the common one in the family comparison. -/
structure SimpleSites where
  common : ∀ j, Cohomologous B.L.toMatrixLGroup B.a (B.datum j).cocycle
  σ : ∀ j, HeckeData.Symmetries F (P.system.Y j).G
  simple : Set B.J
  [affine : ∀ j, IsAffineHom (P.system.Y j).G.X.hom]
  [finiteType : ∀ j, LocallyOfFiniteType (P.system.Y j).G.X.hom]
  ordinary : ∀ j : simple, (P.system.Y j.val).OrdinaryInputs

namespace SimpleSites
variable {P} (Z : P.SimpleSites)

/-- Only the reference cocycle changes. The subgroup, twisted element and
actual cocycle of the datum are retained. -/
def datum (j : B.J) : EndoscopicDatum B.L B.a where
  group := (B.datum j).datum.group
  le := (B.datum j).datum.le
  isClosed := (B.datum j).datum.isClosed
  s := (B.datum j).datum.s
  s_mem := (B.datum j).datum.s_mem
  semisimple := (B.datum j).datum.semisimple
  dual_eq := (B.datum j).datum.dual_eq
  split := (B.datum j).datum.split
  cocycle := (B.datum j).datum.cocycle
  isCocycle := (B.datum j).datum.isCocycle
  cohomologous := by rw [(B.datum j).cocycle_eq]; exact Z.common j
  conj := (B.datum j).datum.conj

variable {E : Type} [Field E] [NumberField E] [Algebra F E]
  {C : CuspidalData.{z}} {n : ℕ} (Φ : HeckeParameter X E C n)
  (h : D.Inputs) (W' : ℝ → P.system.Classes)

def family : P.system.SimpleFamily Φ W' B.L B.a :=
  letI := Z.affine
  letI := Z.finiteType
  { datum := Z.datum
    ell := fun j => (B.globalData j).elliptic
    σ := Z.σ
    simple := Z.simple
    D := fun j => (Z.ordinary j).discrete
    invariant := fun j => invariantClasses h (P.site j.val)
    weight := fun j => (HeckeCentre.weight (B.datum j.val).datum P.modelOrder : ℝ)
    positive := fun j => by exact_mod_cast P.weight_pos j.val
    coefficient := fun j => by
      change (HeckeCentre.weight (B.datum j.val).datum P.modelOrder : ℂ) = _
      norm_cast }

end SimpleSites
end Twisted
end Langlands.Stabilization.Global.HeckeDiagram

namespace Langlands.Stabilization.Global
open HeckeSpectrum Spectral
universe r u v w z
variable {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E]
  [Algebra F E] {C : CuspidalData.{z}} {n : ℕ} {X : HeckeStage F}

namespace HeckeLower
variable {R : HeckeRanks F E C} (L M : HeckeLower R n)

abbrev SymmetricTests := L.G.X.D.symmetric L.G.σ

def stableValue : L.SymmetricTests →ₗ[ℂ] ℂ :=
  (L.G.X.component L.G.T.transfer.val (L.G.stable L.t) L.c).comp
    (Submodule.inclusion (show L.SymmetricTests ≤ L.G.X.D.space from fun _ h => h.1))

def pairing : TensorProduct ℂ L.SymmetricTests M.SymmetricTests →ₗ[ℂ] ℂ :=
  (TensorProduct.lid ℂ ℂ).toLinearMap.comp (TensorProduct.map L.stableValue M.stableValue)

theorem stable_of_pairing {x : TensorProduct ℂ L.SymmetricTests M.SymmetricTests}
    (hx : L.pairing M x ≠ 0) : L.Stable ∧ M.Stable := by
  have hz (J : HeckeLower R n) (h : ¬ J.Stable) : J.stableValue = 0 := by
    apply LinearMap.ext
    intro f
    exact not_not.mp fun hne => h ⟨⟨f.val, f.property.1⟩, f.property, hne⟩
  constructor
  · by_contra h
    exact hx (by simp [pairing, hz L h])
  · by_contra h
    exact hx (by simp [pairing, hz M h])

end HeckeLower

namespace HeckeParameter
variable (Φ : HeckeParameter X E C n) (R : HeckeRanks F E C) (t : ℝ)
  {Y : HeckeStage F} (σ : HeckeData.Symmetries F Y.G)
  (q : ↥(Y.U.CA Y.D) → X.U.CA X.D) (W : Y.U.ClassParts Y.D)

/-- A decomposition on the symmetric tests into tensor products of lower
stable terms, with the direct sum rules on the two labels. -/
def Factors : Prop :=
  ∀ c, ∃ (J : Type) (L M : J → HeckeLower R n)
      (p : ∀ j, Y.D.symmetric σ →ₗ[ℂ]
        TensorProduct ℂ (L j).SymmetricTests (M j).SymmetricTests),
    (∀ j, (L j).n + (M j).n = n ∧
      ∀ s ∈ (L j).summands, ∀ r ∈ (M j).summands,
        Φ.Reads t c (fun k => Φ.arch s k + Φ.arch r k) (fun b => Φ.poly s b * Φ.poly r b)) ∧
    ∀ f : Y.D.symmetric σ, HasSum (fun j => (L j).pairing (M j) (p j f))
      (Y.component q W c ⟨f.val, f.property.1⟩)

variable {Φ R t σ q W}

theorem Factors.source (h : Φ.Factors R t (Y := Y) σ q W) {c} (f : Y.D.space)
    (hf : f.val ∈ Y.D.symmetric σ) (hne : Y.component q W c f ≠ 0) :
    Φ.ProductSource R t c := by
  obtain ⟨J, L, M, p, hs, hv⟩ := h c
  let g : Y.D.symmetric σ := ⟨f.val, hf⟩
  have he : ∃ j, (L j).pairing (M j) (p j g) ≠ 0 := by
    by_contra! hz
    have h0 := hv g
    simp only [hz] at h0
    exact hne (h0.unique hasSum_zero)
  obtain ⟨j, hj⟩ := he
  obtain ⟨hl, hm⟩ := HeckeLower.stable_of_pairing (L j) (M j) hj
  exact ⟨L j, M j, (hs j).1, hl, hm, (hs j).2⟩

end HeckeParameter

namespace HeckeSpectrum

theorem Expands.sub {Y : HeckeStage F} {I L : Y.D.space →ₗ[ℂ] ℂ}
    {V W : Y.U.LevelParts Y.D} {A B : Y.U.ClassParts Y.D}
    (h : Expands Y.V I V A) (k : Expands Y.V L W B) :
    Expands Y.V (I - L) (V - W) (A - B) where
  total f := by
    rw [LinearMap.sub_apply, Finsupp.sum_sub_index (fun _ _ _ => rfl),
      h.total f, k.total f, LinearMap.sub_apply]
  bound b := by
    obtain ⟨s, hs⟩ := h.bound b
    obtain ⟨t, ht⟩ := k.bound b
    refine ⟨s ∪ t, fun f hf => ?_⟩
    rw [LinearMap.sub_apply]
    exact Finsupp.support_sub.trans (Finset.union_subset_union (hs f hf) (ht f hf))
  group S hS f := by
    rw [Pi.sub_apply, LinearMap.sub_apply, Finsupp.mapDomain_sub,
      h.group S hS f, k.group S hS f, LinearMap.sub_apply]

end HeckeSpectrum

namespace HeckeDiagram.Twisted.SimpleSites
variable {Idx : Type u} {A : Diagram.{r,u} F Idx} {D : HeckeDiagram A}
  [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
  {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w}
  {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram I}
  {B : AdelicEndoscopicFamily.{v,w,v,w,0} S} {P : D.Twisted B}
  (Z : P.SimpleSites) (Φ : HeckeParameter X E C n) (R : HeckeRanks F E C)

/-- Symmetric matches for a simple datum and product expansions for the
proper data below it. -/
structure Products (j : Z.simple) (t : ℝ) where
  σ : ∀ c, HeckeData.Symmetries F ((D.proper (P.site j.val)).Y c).G
  symmetric : ∀ f : (P.system.Y j.val).D.space,
    f.val ∈ (P.system.Y j.val).D.symmetric (Z.σ j.val) →
    ∀ c, ∃ g : ((D.proper (P.site j.val)).Y c).D.space,
      g.val ∈ ((D.proper (P.site j.val)).Y c).D.symmetric (σ c) ∧
      (D.M (P.site j.val) c).Matches f g
  factors : ∀ c U W, ((D.proper (P.site j.val)).Y c).StableExpansion
    (D.lower (P.site j.val) t c) U W →
    Φ.Factors R t (Y := (D.proper (P.site j.val)).Y c) (σ c)
      ((P.M j.val).T.transfer.val ∘ (D.M (P.site j.val) c).T.transfer.val) W

variable (h : D.Inputs) {L : ℝ → X.D.space →ₗ[ℂ] ℂ} {U : ℝ → X.U.LevelParts X.D}
  {W : ℝ → X.U.ClassParts X.D} {U' : ℝ → P.system.Levels} {W' : ℝ → P.system.Classes}
  (he : P.system.Expansions L U P.forms W U' W')

/-- The proper system for the simple datum uses the component extension
and the same stable expansion as the twisted comparison. -/
def properSystem (j : Z.simple) (t : ℝ) (ht : 0 ≤ t) (H : Z.Products Φ R j t)
    (he : P.system.Expansions L U P.forms W U' W') :
    ((Z.family Φ h W').stage j).ProperSystem.{z,0} R t :=
  let a := lower_expands h (P.site j.val) t ht
  let b := a.choose_spec
  { I := (D.C (P.site j.val)).invariant t
    L := D.residual (P.site j.val) t
    U := D.R (P.site j.val) t
    W := U' t j.val
    trace := h.trace _ t ht
    classes := invariant_expands h _ t ht
    stable := he.stable t ht j.val
    E := ProperClass (A.site (P.site j.val)).S
    B := D.proper (P.site j.val)
    admissible := h.admissible _
    L' := D.lower (P.site j.val) t
    U' := a.choose
    C' := b.choose
    expansions := b.choose_spec
    total := (heckeProper D h _ t ht).subtract
    σ := H.σ
    symmetric := H.symmetric
    product := fun _ c f hf => (H.factors c _ _ (b.choose_spec c)).source f hf }

omit [IsAffineHom X.G.X.hom] in
include he in
theorem proper_comparison (j : Z.simple) (t : ℝ) (ht : 0 ≤ t) (H : Z.Products Φ R j t) :
    let i := P.site j.val
    let O := Z.properSystem Φ R h j t ht H he
    (D.proper i).LevelIdentity (D.R i t - (show (D.X i).U.LevelParts (D.X i).D
      from U' t j.val)) O.U' ∧
    ∀ {Q : Type} (q : ↥((D.X i).U.CA (D.X i).D) → Q),
      (D.proper i).ClassIdentity q (invariantClasses h i t -
        (show (D.X i).U.ClassParts (D.X i).D from W' t j.val)) O.C' := by
  let i := P.site j.val
  let O := Z.properSystem Φ R h j t ht H he
  have hu := (h.trace i t ht).sub (he.stable t ht j.val).level
  have hw := Expands.sub (Y := D.X i) (invariant_expands h i t ht) (he.stable t ht j.val).global
  obtain ⟨C₀, hC, _, hc⟩ := (heckeComparison.{0,0} heckeLevels heckeDescent heckeTerm
    heckeSum (D.X i)).2.2 (D.proper i) _ _ _ hu (h.admissible i)
      (heckeProper D h i t ht).subtract (heckeProper D h i t ht).children
  have heq := (heckeDescent heckeLevels _ _ (D.X i).levels _ _ _ hu).2.2.1.unique hC hw
  subst C₀
  have hs := hc O.U' O.C' O.expansions
  exact ⟨hs.1, hs.2.2⟩

end HeckeDiagram.Twisted.SimpleSites

namespace HeckeSimple
variable (G : HeckeSimple F E C n) (R : HeckeRanks F E C)

def Difference (ψ : LinearParameters C n) (O : G.ProperSystem.{z,0} R (G.P.t ψ)) : Prop :=
  ∀ V, G.X.V ⊆ V → ∀ (f : G.X.Level V) (g : O.B.Tests), O.B.Matching V f g →
    G.P.form G.T.transfer.val G.invariant ψ (includeLevel f) -
      G.P.form G.T.transfer.val G.stable ψ (includeLevel f) =
      ∑ e ∈ O.B.active V, O.B.iota e *
        (O.B.Y e).component (G.T.transfer.val ∘ (O.B.M e).T.transfer.val) (O.C' e)
          (G.P.c ψ) (g e)

theorem difference_of_classes (ψ : LinearParameters C n)
    (O : G.ProperSystem.{z,0} R (G.P.t ψ))
    (h : O.B.ClassIdentity G.T.transfer.val
      (G.invariant (G.P.t ψ) - G.stable (G.P.t ψ)) O.C') : G.Difference R ψ O := by
  intro V hv f g hm
  have he := DFunLike.congr_fun (h V hv f g hm) (G.P.c ψ)
  rw [LinearMap.sub_apply, Finsupp.mapDomain_sub, Finsupp.sub_apply,
    Finsupp.finsetSum_apply] at he
  exact he

theorem equal_off_image (hr : R.Below n) (hs : G.P.Separates) {t : ℝ}
    (O : G.ProperSystem.{z,0} R t)
    (h : O.B.ClassIdentity G.T.transfer.val (G.invariant t - G.stable t) O.C')
    {c} (hc : ¬ G.P.Occurs t c) (f : G.X.D.space) (hf : f.val ∈ G.X.D.symmetric G.σ) :
    G.X.component G.T.transfer.val (G.invariant t) c f =
      G.X.component G.T.transfer.val (G.stable t) c f := by
  have hp := (((heckeInduction.{z,0,0} heckeBlocks G.P R hr hs).2 t c).2.2 hc).1
  obtain ⟨b, hb⟩ := f.property.2.2.2
  obtain ⟨V, hv, hlev⟩ := (heckeLevels G.X.D G.X.U.K G.X.levels).2.1 b G.X.V
  let a : G.X.Level V := ⟨f.val, (hlev V le_rfl).2 _ f.property hb⟩
  choose g hg hm using O.symmetric f hf
  have he := DFunLike.congr_fun (h V hv a g (fun e _ => hm e)) c
  rw [LinearMap.sub_apply, Finsupp.mapDomain_sub, Finsupp.sub_apply, Finsupp.finsetSum_apply] at he
  apply sub_eq_zero.mp
  refine he.trans (Finset.sum_eq_zero fun e _ => ?_)
  have hz : (O.B.Y e).component (G.T.transfer.val ∘ (O.B.M e).T.transfer.val)
      (O.C' e) c (g e) = 0 := not_not.mp fun hn => hp (O.product c e (g e) (hg e) hn)
  exact congrArg (O.B.iota e * ·) hz |>.trans (mul_zero _)

end HeckeSimple

open HeckeDiagram

/-- The invariant and stable forms on each simple group use the same
ordinary diagram as the twisted comparison. -/
def HeckeSimpleFormsStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {Idx : Type u} {A : Diagram.{r,u} F Idx}
    {D : HeckeDiagram A} {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w}
    {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram I}
    {B : AdelicEndoscopicFamily.{v,w,v,w,0} S} {P : D.Twisted B}
    {E : Type} [Field E] [NumberField E] [Algebra F E] {C : CuspidalData.{z}} {n : ℕ}
    (Z : P.SimpleSites) (Φ : HeckeParameter X E C n) (R : HeckeRanks F E C)
    (h : D.Inputs) {L : ℝ → X.D.space →ₗ[ℂ] ℂ} {U : ℝ → X.U.LevelParts X.D}
    {W : ℝ → X.U.ClassParts X.D} {U' : ℝ → P.system.Levels} {W' : ℝ → P.system.Classes}
    (he : P.system.Expansions L U P.forms W U' W')
    (H : ∀ j : Z.simple, ∀ t, 0 ≤ t → Z.Products Φ R j t),
    let J := Z.family Φ h W'
    (∀ j, 0 < HeckeCentre.weight (B.datum j).datum P.modelOrder) ∧
    ∀ j : Z.simple, let G := J.stage j
      let O := fun t ht => Z.properSystem Φ R h j t ht (H j t ht) he
      (∀ t ht, (O t ht).B.LevelIdentity ((O t ht).U - (O t ht).W) (O t ht).U' ∧
        ∀ {Q : Type} (q : ↥(G.X.U.CA G.X.D) → Q),
          (O t ht).B.ClassIdentity q (G.invariant t - G.stable t) (O t ht).C') ∧
      (∀ ψ, G.Difference R ψ (O (Φ.t ψ) (Φ.t_nonneg ψ))) ∧
      (R.Below n → Φ.Separates → ∀ t, 0 ≤ t → ∀ c, ¬ Φ.Occurs t c →
        ∀ f : G.X.D.space, f.val ∈ G.X.D.symmetric G.σ →
          G.X.component G.T.transfer.val (G.invariant t) c f =
            G.X.component G.T.transfer.val (G.stable t) c f)

end Langlands.Stabilization.Global
