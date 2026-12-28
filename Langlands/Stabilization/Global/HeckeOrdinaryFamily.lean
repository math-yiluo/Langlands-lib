import Langlands.Stabilization.Global.HeckeOrdinaryWeight
import Langlands.Stabilization.Global.HeckeAlignment

/-! # The adelic ordinary spectral family determined by the diagram links -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
open AlgebraicGeometry CategoryTheory Filter
open scoped Classical CategoryTheory.MonObj
open Langlands.Global Langlands.Endoscopy.Global Langlands.Stabilization.Coefficient
open Langlands.Stabilization.Ordinary.Spectral DiscreteInduction

namespace Langlands.Stabilization.Global.HeckeOrdinaryFamily
open Spectral HeckeDiagram HeckeRegroup HeckeSpectrum

universe r u v w
variable {F : Type} [Field F] [NumberField F] {Idx : Type u} (A : Diagram.{r,u} F Idx) (i : Idx)

/-- Keep precisely the ramified finite places of the datum among the exceptional places. -/
def bad (c : ProperClass (A.site i).S) : Finset (FinitePlace F) :=
  (A.link i c).transfer.exceptional.toRight.filter fun p =>
    ¬ (A.site i).S.IsUnramifiedAt (A.link i c).rep.datum p

theorem outside (c : ProperClass (A.site i).S) (p : FinitePlace F) :
    p ∉ bad A i c ↔ (A.site i).S.IsUnramifiedAt (A.link i c).rep.datum p := by
  constructor
  · intro h
    by_contra hun
    exact h (Finset.mem_filter.mpr ⟨Finset.mem_toRight.mpr (by
      by_contra hn
      exact hun ((A.link i c).transfer.good.datum p hn)), hun⟩)
  · intro h hp
    exact (Finset.mem_filter.mp hp).2 h

theorem unramified (c : ProperClass (A.site i).S) (W : Finset (Place F)) :
    (A.site i).S.IsUnramifiedOutside (A.link i c).rep.datum W ↔ bad A i c ⊆ W.toRight := by
  constructor
  · intro h p hp
    apply Finset.mem_toRight.mpr
    by_contra hn
    exact (outside A i c p).mpr (h p hn) hp
  · intro h p hp
    exact (outside A i c p).mp (fun hm => hp (Finset.mem_toRight.mp (h hm)))

theorem in_range (c : ProperClass (A.site i).S) (W : Finset (Place F)) :
    c.val ∈ Set.range (Setting.EellOutside.toEell (S := (A.site i).S) (V := W)) ↔
      bad A i c ⊆ W.toRight := by
  let R := (A.link i c).rep
  rw [← unramified]
  constructor
  · rintro ⟨e, he⟩
    induction e using Quotient.inductionOn with | h a => ?_
    obtain ⟨d, hrel, hell, hun⟩ := a
    obtain ⟨g, hg⟩ : d.Equivalent R.datum := Quotient.exact (he.trans R.class_eq.symm)
    exact hun.of_isEquivalence hg
  · intro h
    refine ⟨Setting.ClassesWith.mk (P := (A.site i).S.IsEllipticOutside W) R.datum
      ⟨R.property.1, R.property.2, h⟩, ?_⟩
    exact R.class_eq

private theorem finite (V : Finset (FinitePlace F)) :
    {c : ProperClass (A.site i).S | bad A i c ⊆ V}.Finite := by
  obtain ⟨W, hw, hd, _⟩ := A.support i 0
  let U : Finset (Place F) := W ∪ V.image Sum.inr
  have hu : W ⊆ U := Finset.subset_union_left
  have hv : V ⊆ U.toRight := fun p hp => Finset.mem_toRight.mpr
    (Finset.mem_union_right _ (Finset.mem_image_of_mem Sum.inr hp))
  have := A.finite F (A.site i).S U (hw.mono hu) (hd.mono hu)
  let s := Set.range (Setting.EellOutside.toEell (S := (A.site i).S) (V := U))
  have hs : (Subtype.val ⁻¹' s : Set (ProperClass (A.site i).S)).Finite :=
    (Set.finite_range _).preimage Subtype.val_injective.injOn
  exact hs.subset fun c hc => (in_range A i c U).mpr (Finset.Subset.trans hc hv)

def active (V : Finset (FinitePlace F)) : Finset (ProperClass (A.site i).S) :=
  (finite A i V).toFinset

theorem mem (V : Finset (FinitePlace F)) (c : ProperClass (A.site i).S) :
    c ∈ active A i V ↔ bad A i c ⊆ V := (finite A i V).mem_toFinset

theorem exact_level (W : Finset (Place F)) (c : ProperClass (A.site i).S) :
    c ∈ active A i W.toRight ↔
      c.val ∈ Set.range (Setting.EellOutside.toEell (S := (A.site i).S) (V := W)) :=
  (mem A i W.toRight c).trans (in_range A i c W).symm

/-- The coefficient data given directly by the chosen realization of the link. -/
def globalData (c : ProperClass (A.site i).S) : GlobalData F (A.link i c).rep.datum.datum :=
  let R := (A.link i c).rep
  R.realization.globalData R.property.2 R.centreG R.centreH

theorem distinct (c e : ProperClass (A.site i).S)
    (h : (A.link i c).rep.datum.Equivalent (A.link i e).rep.datum) : c = e := by
  apply Subtype.ext
  rw [← (A.link i c).rep.class_eq, ← (A.link i e).rep.class_eq]
  exact Quotient.sound h

section Family

variable {A} (D : HeckeDiagram A) (i : Idx) [LocallyOfFiniteType (D.X i).G.X.hom]
    {T : AdelicTwist F (D.X i).G} {K : AdelicLevels F (D.X i).G}
    {ram : Finset (FinitePlace F)} {I : Type w}
    (P : AdelicSpectrum.{v,w} T K ram I)
    (R : ∀ c, DiscreteSource.{v,w,v,w} (P.atRam (bad A i c)))

/-- Retain all ordinary proper classes, with the actual realization at each link. -/
def family : AdelicEndoscopicFamily.{v,w,v,w,0} P where
  W := (A.site i).S.W
  localW := (A.site i).S.Wv
  localization := (A.site i).S.localization
  L := (A.site i).S.L.untwisted
  a := 1
  relevant := (A.site i).S.IsRelevant
  unramified := (A.site i).S.IsUnramifiedAt
  J := ProperClass (A.site i).S
  datum c := (A.link i c).rep.datum
  relevant_rep c := (A.link i c).rep.property.1
  distinct := distinct A i
  globalData := globalData A i
  r := bad A i
  ramification := fun c p _ => outside A i c p
  E := active A i
  level := fun V _ c => mem A i V c
  source := R

theorem exhausts (b : Bool) (h : b = true ↔ (A.site i).S.G.toMultipleGroup.IsQuasiSplit) :
    (family D i P R).Exhausts b := by
  constructor
  · intro c hb he
    exact c.property ((isSelf_iff c.val (A.link i c).rep).mpr
      ⟨h.mp hb, Setting.Datum.isPrincipal_iff_dual.mpr he⟩)
  · intro d hr he hn
    let e := Setting.ClassesWith.mk (P := (A.site i).S.IsEllipticRelevant) d ⟨hr, he⟩
    have hp : ¬ IsSelf (A.site i).S e := by
      rintro ⟨hq, hpr, heq⟩
      have hd : d.Equivalent (A.site i).S.principal := Quotient.exact heq
      exact hn (h.mpr hq) (Setting.Datum.isPrincipal_iff_dual.mp
        (Setting.Datum.isPrincipal_iff_equivalent.mpr hd))
    let c : ProperClass (A.site i).S := ⟨e, hp⟩
    exact ⟨c, Quotient.exact (A.link i c).rep.class_eq⟩

theorem quasi (hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit) :
    (family D i P R).Exhausts true :=
  exhausts D i P R true ⟨fun _ => hq, fun _ => rfl⟩

theorem other (hq : ¬ (A.site i).S.G.toMultipleGroup.IsQuasiSplit) :
    (family D i P R).Exhausts false :=
  exhausts D i P R false ⟨fun h => by contradiction, fun h => (hq h).elim⟩

theorem weight (hr : (A.site i).S.L.IsReductiveModel) (c : ProperClass (A.site i).S)
    (hc : HasDiagonalCartan (A.link i c).rep.datum.datum.dual) :
    (family D i P R).weight c = (D.proper i).iota c :=
  (HeckeOrdinaryWeight.proper D i c (globalData A i c) rfl hr hc).1

theorem level (W : Finset (Place F)) (c : ProperClass (A.site i).S) :
    c ∈ (family D i P R).E W.toRight ↔
      c.val ∈ Set.range (Setting.EellOutside.toEell (S := (A.site i).S) (V := W)) :=
  exact_level A i W c

theorem distribution (hr : (A.site i).S.L.IsReductiveModel)
    (hc : ∀ c, HasDiagonalCartan (A.link i c).rep.datum.datum.dual) (φ : T.Test) :
    (family D i P R).distribution φ = ∑' c, (D.proper i).iota c *
      (R c).tests.transfer (R c).stable φ := by
  unfold AdelicEndoscopicFamily.distribution
  apply tsum_congr
  intro c
  rw [weight D i P R hr c (hc c)]
  rfl

end Family

variable {A}

/-- The given Hecke diagram uses the geometric unramified lists at large levels. -/
def GeometricLevels (D : HeckeDiagram A) (i : Idx) : Prop :=
  ∀ᶠ V in atTop, ∀ c : ProperClass (A.site i).S, c ∈ D.active i V ↔
    ∀ p ∉ V, (A.site i).S.IsUnramifiedAt (A.link i c).rep.datum p

theorem geometric {D : HeckeDiagram A} (i : Idx) :
    GeometricLevels D i ↔ ∀ᶠ V in atTop, D.active i V = active A i V := by
  have h (V : Finset (FinitePlace F)) (c : ProperClass (A.site i).S) :
      c ∈ active A i V ↔ ∀ p ∉ V, (A.site i).S.IsUnramifiedAt (A.link i c).rep.datum p := by
    rw [mem]
    constructor
    · exact fun h p hp => (outside A i c p).mp (fun hp' => hp (h hp'))
    · intro hu p hp
      by_contra hn
      exact (outside A i c p).mpr (hu p hn) hp
  constructor
  · intro he
    filter_upwards [he] with V hv
    exact Finset.ext fun c => (hv c).trans (h V c).symm
  · intro he
    filter_upwards [he] with V hv c
    rw [hv]
    exact h V c

open Spectral.AdelicTwist.Stability

/-- Spectral input at a site, with one discrete source for each outgoing link. -/
structure Model (D : HeckeDiagram A) (i : Idx) where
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
  source : ∀ c, DiscreteSource.{v,w,v,w} (spectrum.atRam (bad A i c))
  inputs : (family D i spectrum source).Inputs norms
  sizes : PreservesSize (family D i spectrum source) norms
  read : twist.Test → (D.X i).D.space
  dictionary : ∀ φ t, 0 ≤ t →
    Nonempty ((D.C i).Dictionary spectrum norms d t (read φ) φ)
  reductive : (A.site i).S.L.IsReductiveModel
  cartan : ∀ c, HasDiagonalCartan (A.link i c).rep.datum.datum.dual
  geometricLevels : GeometricLevels D i

def Model.chart {D : HeckeDiagram A} {i : Idx} (M : Model.{r,u,v,w} D i)
    (hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit) : OrdinaryChart.{r,u,v,w} D i :=
  letI := M.finiteType
  letI := M.affineHom
  { twist := M.twist
    levels := M.levels
    ram := M.ram
    index := M.index
    spectrum := M.spectrum
    norms := M.norms
    d := M.d
    finite := M.finite
    stability := M.stability
    B := family D i M.spectrum M.source
    proper := quasi D i M.spectrum M.source hq
    inputs := M.inputs
    sizes := M.sizes
    read := M.read
    dictionary := M.dictionary
    datum := Function.Embedding.refl _
    weight := fun c => weight D i M.spectrum M.source M.reductive c (M.cartan c)
    active := by
      filter_upwards [(geometric i).mp M.geometricLevels] with V hv
      change D.active i V = (active A i V).map (Function.Embedding.refl _)
      simpa using hv }

def charts {D : HeckeDiagram A}
    (M : ∀ i, (A.site i).S.G.toMultipleGroup.IsQuasiSplit → Model.{r,u,v,w} D i) :
    ChartFamily.{r,u,v,w} D := fun i hq => (M i hq).chart hq

end Langlands.Stabilization.Global.HeckeOrdinaryFamily

namespace Langlands.Stabilization.Global
open Spectral HeckeDiagram HeckeOrdinaryFamily

universe r u v w

/-- Actual ordinary links supply the proper family at a quasisplit site and the
full family otherwise. Their levels, weights and the resulting stable traces. -/
def HeckeOrdinaryFamilyStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {Idx : Type u} {A : Diagram.{r,u} F Idx}
    (D : HeckeDiagram A),
    (∀ i, (GeometricLevels D i ↔ ∀ᶠ V in atTop, D.active i V = active A i V) ∧
      ∀ c : ProperClass (A.site i).S,
        (∀ p, p ∉ bad A i c ↔ (A.site i).S.IsUnramifiedAt (A.link i c).rep.datum p) ∧
        ∀ W, c ∈ active A i (Finset.toRight W) ↔
          c.val ∈ Set.range (Setting.EellOutside.toEell (S := (A.site i).S) (V := W))) ∧
    (∀ (i : Idx) [LocallyOfFiniteType (D.X i).G.X.hom]
      {T : AdelicTwist F (D.X i).G} {K : AdelicLevels F (D.X i).G}
      {ram : Finset (FinitePlace F)} {I : Type w}
      (P : AdelicSpectrum.{v,w} T K ram I)
      (R : ∀ c, DiscreteSource.{v,w,v,w} (P.atRam (bad A i c))),
      let B := family D i P R
      ((A.site i).S.G.toMultipleGroup.IsQuasiSplit → B.Exhausts true) ∧
      (¬ (A.site i).S.G.toMultipleGroup.IsQuasiSplit → B.Exhausts false) ∧
      (∀ W : Finset (Place F), ∀ c : ProperClass (A.site i).S, c ∈ B.E W.toRight ↔
        c.val ∈ Set.range (Setting.EellOutside.toEell (S := (A.site i).S) (V := W))) ∧
      ((A.site i).S.L.IsReductiveModel →
        (∀ c, HasDiagonalCartan (A.link i c).rep.datum.datum.dual) →
        (∀ c, B.weight c = (D.proper i).iota c) ∧
        ∀ φ, B.distribution φ = ∑' c, (D.proper i).iota c *
          (R c).tests.transfer (R c).stable φ)) ∧
    ∀ (M : ∀ i, (A.site i).S.G.toMultipleGroup.IsQuasiSplit → Model.{r,u,v,w} D i),
      Linked (charts M) → D.Inputs →
      ∀ i hq (φ : ((M i hq).chart hq).Test), ((M i hq).chart hq).StableValues φ

end Langlands.Stabilization.Global
