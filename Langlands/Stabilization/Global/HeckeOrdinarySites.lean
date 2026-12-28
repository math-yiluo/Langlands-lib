import Langlands.Stabilization.Global.HeckeOrdinaryFamily
import Langlands.Stabilization.Global.HeckeOrdinaryRows
import Langlands.Stabilization.Global.HeckeHeightRead

/-! # The ordinary spectral source at the next quasisplit site -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false
open AlgebraicGeometry CategoryTheory Filter
open scoped Classical CategoryTheory.MonObj
open Langlands.Global Langlands.Endoscopy.Global Langlands.Stabilization.Coefficient
open Langlands.Stabilization.Ordinary.Spectral DiscreteInduction

namespace Langlands.Stabilization.Global.HeckeOrdinarySites
open Spectral HeckeDiagram HeckeRegroup HeckeSpectrum HeckeOrdinaryFamily HeckeOrdinaryRows
open Spectral.AdelicTwist.Stability

universe r u v w
variable {F : Type} [Field F] [NumberField F] {Idx : Type u} {A : Diagram.{r,u} F Idx}
  {D : HeckeDiagram A}

/-- The invariant spectrum and test projection before any stable subtraction. -/
structure Node (D : HeckeDiagram A) (i : Idx) where
  [finiteType : LocallyOfFiniteType (D.X i).G.X.hom]
  [affineHom : IsAffineHom (D.X i).G.X.hom]
  twist : AdelicTwist F (D.X i).G
  levels : AdelicLevels F (D.X i).G
  ram : Finset (FinitePlace F)
  index : Type w
  spectrum : AdelicSpectrum.{v,w} twist levels ram index
  norms : AdelicSpectralNorms twist
  d : index → ℂ
  finite : spectrum.IsSemiFinite norms d
  stability : twist.Stability
  read : twist.Test → (D.X i).D.space
  dictionary : ∀ φ t, 0 ≤ t →
    Nonempty ((D.C i).Dictionary spectrum norms d t (read φ) φ)
  reductive : (A.site i).S.L.IsReductiveModel
  cartan : ∀ c, HasDiagonalCartan (A.link i c).rep.datum.datum.dual
  geometricLevels : GeometricLevels D i

abbrev Quasi (A : Diagram.{r,u} F Idx) (i : Idx) := (A.site i).S.G.toMultipleGroup.IsQuasiSplit

/-- Transfer data always use the given spectrum at the target of a link. -/
structure Data (D : HeckeDiagram A) where
  node : ∀ i, Quasi A i → Node.{r,u,v,w} D i
  tests : ∀ i hq (c : ProperClass (A.site i).S),
    let X := node i hq
    let Y := node (A.next i c) (A.link i c).target_quasi
    letI := X.finiteType
    letI := Y.finiteType
    TransferTests X.twist X.levels Y.spectrum Y.stability
  rows : ∀ i hq (c : ProperClass (A.site i).S),
    let X := node i hq
    let Y := node (A.next i c) (A.link i c).target_quasi
    letI := X.finiteType
    letI := Y.finiteType
    TransferRows Y.spectrum (X.spectrum.atRam (bad A i c))

namespace Data
variable (P : Data.{r,u,v,w} D) (i : Idx) (hq : Quasi A i)

/-- Subtract the outgoing rows. This uses no choice of source coefficients. -/
def coeff : (P.node i hq).index → ℂ :=
  letI := (P.node i hq).finiteType
  (P.node i hq).d - weightedFamily (fun c => (mwCoefficient (globalData A i c) : ℂ))
    fun c =>
      letI := (P.node (A.next i c) (A.link i c).target_quasi).finiteType
      (P.rows i hq c).total

/-- The lower stable spectrum on each link uses the next site's subtraction. -/
def source (c : ProperClass (A.site i).S) :
    letI := (P.node i hq).finiteType
    DiscreteSource.{v,w,v,w} ((P.node i hq).spectrum.atRam (bad A i c)) :=
  let Y := P.node (A.next i c) (A.link i c).target_quasi
  letI := (P.node i hq).finiteType
  letI := Y.finiteType
  letI := Y.affineHom
  { H := (D.X (A.next i c)).G
    twist := Y.twist
    levels := Y.levels
    places := Y.ram
    index := Y.index
    spectrum := Y.spectrum
    stability := Y.stability
    norms := Y.norms
    stable := P.coeff (A.next i c) (A.link i c).target_quasi
    tests := P.tests i hq c
    rows := P.rows i hq c }

def system : letI := (P.node i hq).finiteType
    AdelicEndoscopicFamily.{v,w,v,w,0} (P.node i hq).spectrum :=
  letI := (P.node i hq).finiteType
  family D i (P.node i hq).spectrum (P.source i hq)

theorem subtraction : let X := P.node i hq
    letI := X.finiteType
    (P.system i hq).stableCoefficients X.stability X.d = P.coeff i hq := rfl

/-- Per-row compatibility with the two projected Hecke tests. -/
structure Coordinates (c : ProperClass (A.site i).S) where
  points : letI := (P.node i hq).finiteType
    letI := (P.node (A.next i c) (A.link i c).target_quasi).finiteType
    Points (P.tests i hq c).rows (D.X (A.next i c)).Regular
  ordinary : let X := P.node i hq
    letI := X.finiteType
    letI := (P.node (A.next i c) (A.link i c).target_quasi).finiteType
    let M := P.tests i hq c
    ∀ φ y, (D.M i c).orbital (X.read φ) y = points.source M.inputs (M.ordinary φ) y
  stable : let Y := P.node (A.next i c) (A.link i c).target_quasi
    letI := (P.node i hq).finiteType
    letI := Y.finiteType
    let M := P.tests i hq c
    ∀ g y, (D.X (A.next i c)).stable (Y.read g) y = points.target _ (M.stable g) y

structure Hypotheses : Prop where
  inputs : ∀ i hq, let X := P.node i hq
    letI := X.finiteType
    letI := X.affineHom
    (P.system i hq).Inputs X.norms
  sizes : ∀ i hq, let X := P.node i hq
    letI := X.finiteType
    PreservesSize (P.system i hq) X.norms
  test : ∀ i hq c, Nonempty (P.Coordinates i hq c)

/-- A single global orbital match computes the whole family of radius values
and their sum. The tests in this predicate need no specified level. -/
def AtLink (c : ProperClass (A.site i).S) : Prop :=
  let X := P.node i hq
  let Y := P.node (A.next i c) (A.link i c).target_quasi
  letI := X.finiteType
  letI := Y.finiteType
  let M := P.tests i hq c
  let a := P.coeff (A.next i c) (A.link i c).target_quasi
  ∀ φ g, M.rows.Matches (M.ordinary φ) (M.stable g) →
    (D.M i c).Matches (X.read φ) (Y.read g) ∧
    (∀ t, 0 ≤ t → A.transferred i c t ((D.C i).extend (X.read φ)) =
      piece Y.spectrum Y.norms a t g) ∧
    HasSum (fun t : {t : ℝ // 0 ≤ t} => A.transferred i c t.val ((D.C i).extend (X.read φ)))
      (M.transfer a φ)

variable {P} (h : P.Hypotheses)

namespace Hypotheses

def model : Model.{r,u,v,w} D i :=
  let X := P.node i hq
  letI := X.finiteType
  letI := X.affineHom
  { twist := X.twist
    levels := X.levels
    ram := X.ram
    index := X.index
    spectrum := X.spectrum
    norms := X.norms
    d := X.d
    finite := X.finite
    stability := X.stability
    source := P.source i hq
    inputs := h.inputs i hq
    sizes := h.sizes i hq
    read := X.read
    dictionary := X.dictionary
    reductive := X.reductive
    cartan := X.cartan
    geometricLevels := X.geometricLevels }

def chartFamily : ChartFamily.{r,u,v,w} D := charts (fun j hj => h.model j hj)

include h in
theorem linked : Linked h.chartFamily := by
  intro j hj Q
  let _ := Q.finiteType
  intro c M Y R
  obtain ⟨p⟩ := h.test j hj c
  refine ⟨p.points.value _, ?_, ?_⟩
  · intro φ
    exact (funext (p.ordinary φ)).trans (p.points.source_eq M.inputs (M.ordinary φ))
  · intro g
    refine ⟨R.read g, ⟨g, rfl, rfl⟩, ?_⟩
    exact (funext (p.stable g)).trans (p.points.target_eq (M.stable g))

include h in
theorem at_link (hd : D.Inputs) (c : ProperClass (A.site i).S) : P.AtLink i hq c := by
  let X := P.node i hq
  let Y := P.node (A.next i c) (A.link i c).target_quasi
  let _ := X.finiteType
  let _ := Y.finiteType
  let _ := Y.affineHom
  let _ := X.affineHom
  let M := P.tests i hq c
  let a := P.coeff (A.next i c) (A.link i c).target_quasi
  intro φ g hm
  obtain ⟨p⟩ := h.test i hq c
  have he : (D.M i c).Matches (X.read φ) (Y.read g) := by
    have ht := (M.inputs.matches_iff _ _).mp hm
    exact ((funext (p.ordinary φ)).trans (p.points.source_eq M.inputs _)).trans
      ((congrArg (p.points.value _) ht.symm).trans
        ((p.points.target_eq (M.stable g)).symm.trans (funext (p.stable g)).symm))
  have hs := h.linked.stable hd (A.next i c) (A.link i c).target_quasi g
  have hv (t : ℝ) (ht : 0 ≤ t) :
      A.transferred i c t ((D.C i).extend (X.read φ)) = D.residual (A.next i c) t (Y.read g) :=
    (heckeProper D hd i t ht).transfer c _ _ he
  refine ⟨he, fun t ht => (hv t ht).trans (hs.1 t ht), ?_⟩
  have htr : M.transfer a φ = Y.spectrum.trace a g :=
    (adelicTransferTrace M Y.norms a ((h.inputs i hq).each c).induction φ).2.2.2 g hm
  rw [htr]
  have ht : HasSum (fun t : {t : ℝ // 0 ≤ t} => D.residual (A.next i c) t.val (Y.read g))
      (Y.spectrum.trace a g) := by
    have ht := hs.2.2
    rw [← hs.2.1] at ht
    exact ht
  exact ht.congr_fun fun t => hv t.val t.property

/-- The sum of the proper terms on the projected test is the distribution
built from the proper ordinary family, independently of the chosen lift. -/
theorem proper (f : (D.X i).D.space) (φ : (h.chartFamily i hq).Test)
    (hv : (h.chartFamily i hq).OnProjection f φ) :
    let _ := (P.node i hq).finiteType
    HasSum (fun t : {t : ℝ // 0 ≤ t} => A.proper i t.val ((D.C i).extend f))
      ((P.system i hq).distribution φ) := by
  let Q := h.chartFamily i hq
  let _ := Q.finiteType
  have hd := hv.2.2.2.2.1.sub hv.2.2.2.2.2
  change HasSum _ (Q.spectrum.trace Q.d φ - (Q.spectrum.trace Q.d φ - Q.B.distribution φ)) at hd
  rw [sub_sub_cancel] at hd
  apply hd.congr_fun
  intro t
  simp only [HeckeComponent.invariant, HeckeDiagram.residual, LinearMap.comp_apply,
    A.residual_eq, LinearMap.sub_apply, sub_sub_cancel]

include h in
theorem on_lifts (hd : D.Inputs) (H : (D.C i).Height) (hr : (h.chartFamily i hq).HeightRead H)
    (f : (D.X i).D.space) :
    let Q := h.chartFamily i hq
    letI := Q.finiteType
    (∃ φ, Q.Lifts H f φ) ∧ ∀ φ, Q.Lifts H f φ → Q.OnProjection f φ ∧
      HasSum (fun t : {t : ℝ // 0 ≤ t} => A.proper i t.val ((D.C i).extend f))
        (Q.B.distribution φ) := by
  refine ⟨hr.exists_lift f, ?_⟩
  intro φ hφ
  have hv := hr.values (h.linked.stable hd i hq) f φ hφ
  exact ⟨hv, h.proper i hq f φ hv⟩

end Hypotheses
end Data
end Langlands.Stabilization.Global.HeckeOrdinarySites

namespace Langlands.Stabilization.Global
open HeckeOrdinarySites HeckeDiagram
universe r u v w

/-- The actual target spectrum, outgoing spectral rows and individual product
evaluations suffice to align the quasisplit recursion and compute the transferred
traces and the sum of the proper contributions over radii. -/
def HeckeOrdinarySitesStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {Idx : Type u} {A : Diagram.{r,u} F Idx}
    {D : HeckeDiagram A} (P : Data.{r,u,v,w} D) (h : P.Hypotheses),
    Linked h.chartFamily ∧ ∀ i (hq : Quasi A i),
      let X := P.node i hq
      letI := X.finiteType
      (P.system i hq).stableCoefficients X.stability X.d = P.coeff i hq ∧
      (D.Inputs → (∀ c, P.AtLink i hq c) ∧
        ∀ (H : (D.C i).Height), (h.chartFamily i hq).HeightRead H →
        ∀ f : (D.X i).D.space,
          let Q := h.chartFamily i hq
          (∃ φ, Q.Lifts H f φ) ∧ ∀ φ, Q.Lifts H f φ → Q.OnProjection f φ ∧
            HasSum (fun t : {t : ℝ // 0 ≤ t} => A.proper i t.val ((D.C i).extend f))
              ((P.system i hq).distribution φ))

end Langlands.Stabilization.Global
