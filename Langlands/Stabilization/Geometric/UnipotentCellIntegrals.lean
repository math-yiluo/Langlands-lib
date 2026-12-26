import Langlands.Stabilization.Geometric.UnipotentComponentMeasures
import Langlands.Stabilization.Geometric.LeviOrbitProduct
import Langlands.Stabilization.Geometric.ParabolicConjugacyMeasure

/-! # Measurable unions of classes meeting a radical translate -/

noncomputable section
open Langlands.Global Langlands.TraceFormula MeasureTheory
open scoped CategoryTheory.MonObj Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

universe u v w r

namespace Langlands.Stabilization.Geometric

open Descent Ordinary.RationalTest GeometricTests
attribute [local instance] Component.pointTopology component_group component_hausdorff
  component_locallyCompact partTopology OrbitalLift.place_secondCountable
  OrbitalLift.place_locallyCompact OrbitalLift.component_secondCountable

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {V : Finset (Place F)} {Z : GlobalCentralTorus G} {ζ : Z.Character}
    {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}
    {A : CoefficientCase.{u,v,w,r} F} {H B : Type u}

namespace GlobalCentralTorus

variable (Z : GlobalCentralTorus G) (V : Finset (Place F)) (j : G.Indices V)

theorem domain_group : IsTopologicalGroup (Z.domain V j) :=
  inferInstanceAs (IsTopologicalGroup ↥(Z.domain V j))

theorem domain_hausdorff : T2Space (Z.domain V j) :=
  inferInstanceAs (T2Space ↥(Z.domain V j))

theorem domain_secondCountable : SecondCountableTopology (Z.domain V j) := by
  let : SecondCountableTopology (G.ComponentPoints V j) := inferInstance
  exact Topology.IsEmbedding.subtypeVal.secondCountableTopology

theorem domain_locallyCompact : LocallyCompactSpace (Z.domain V j) :=
  (OrbitalLift.closed_domain Z V j).locallyCompactSpace

end GlobalCentralTorus

namespace LeviInduction

attribute [local instance] GlobalCentralTorus.domain_group GlobalCentralTorus.domain_hausdorff
  GlobalCentralTorus.domain_secondCountable GlobalCentralTorus.domain_locallyCompact

variable (I : LeviInduction A) (Q : UnipotentSeries I.M.D H) (y : H)

abbrev Target := A.Z.domain A.V (A.G.indices A.V (I.targetIndex Q.P y))

/-- All points of the target component whose class has an open radical
intersection for this source representative. -/
def cells : Set (I.Target Q y) :=
  {a | I.embedding.HasOpenRadicalIntersection A.V (Q.P.rep y).i
    ((Q.P.rep y).s⁻¹ * (Q.P.rep y).x) (I.targetClass Q.P y a)}

theorem cells_conj {a b : I.Target Q y} (h : IsConj a b) : a ∈ I.cells Q y ↔ b ∈ I.cells Q y := by
  have he : I.targetClass Q.P y a = I.targetClass Q.P y b := by
    ext p
    constructor
    · rintro ⟨c,hc,rfl⟩
      exact ⟨c,h.symm.trans hc,rfl⟩
    · rintro ⟨c,hc,rfl⟩
      exact ⟨c,h.trans hc,rfl⟩
  simp only [cells, Set.mem_ofPred_eq, he]

/-- The open radical criterion forces the class to contain a rational
unipotent point. A central correction makes the conjugator act inside
the height domain. -/
theorem cells_iff (hb : UnipotentBoundedStatement.{u})
    (hs : UnipotentRadicalSupportStatement.{u,v,w,r,u}) (a : I.Target Q y) :
    a ∈ I.cells Q y ↔ ∃ b : ↥(UnipotentIndices A.G A.V (I.targetIndex Q.P y)),
      let x := (UnipotentIndices.orbit b A.ζ hb A.T.arch).heightPoint
      x ∈ I.cells Q y ∧ IsConj x a := by
  constructor
  · intro ha
    have hu := ((Q.P.rep y).normalize_outside (Q.good _) (Q.P.unip y)).1
    obtain ⟨g,hg,t,ht,he⟩ := hs.1 I.embedding A.V _ _ hu _ ha
    obtain ⟨b,hb'⟩ := UnipotentIndices.covers (S := A.V) hg
    let x := (UnipotentIndices.orbit b A.ζ hb A.T.arch).heightPoint
    have hx : IsConj x a := by
      have ht' : t.val = A.G.rationalAt A.V (I.targetIndex Q.P y) g :=
        eq_of_heq (Sigma.mk.inj he).2
      have hc : IsConj x.val t.val := by rw [ht']; exact hb'.symm
      obtain ⟨k,hk⟩ := isConj_iff.mp hc
      obtain ⟨u,hu'⟩ := (A.Z.heightCorrection A.T.arch).conjugator _ x.val t.val
        (fun v => isConj_iff.mpr ⟨k v,congrFun hk v⟩)
      exact (isConj_iff.mpr ⟨u,Subtype.ext hu'⟩).trans ht.symm
    exact ⟨b,(I.cells_conj Q y hx).mpr ha,hx⟩
  · rintro ⟨b,hb',hc⟩
    exact (I.cells_conj Q y hc).mp hb'

/-- A finite union of measurable conjugacy classes suffices even though
there may be many choices of parabolic and radical parameters. -/
theorem measurable_cells (P : UnipotentSeries A.D B) [Fintype B]
    (hb : UnipotentBoundedStatement.{u}) (hs : UnipotentRadicalSupportStatement.{u,v,w,r,u})
    (hc : ConjugacyMeasureStatement.{u}) :
    letI := borel (I.Target Q y)
    MeasurableSet (I.cells Q y) := by
  let := borel (I.Target Q y)
  have : BorelSpace (I.Target Q y) := ⟨rfl⟩
  let J := ↥(UnipotentIndices A.G A.V (I.targetIndex Q.P y))
  let : Fintype J := P.componentFinite _
  let x (b : J) : I.Target Q y := (UnipotentIndices.orbit b A.ζ hb A.T.arch).heightPoint
  have he : I.cells Q y = ⋃ b : {b : J // x b ∈ I.cells Q y}, {a | IsConj (x b.val) a} := by
    ext a
    rw [I.cells_iff Q y hb hs a, Set.mem_iUnion]
    constructor
    · rintro ⟨b,hb',ha⟩
      exact ⟨⟨b,hb'⟩,ha⟩
    · rintro ⟨b,ha⟩
      exact ⟨b.val,b.property,ha⟩
  rw [he]
  exact MeasurableSet.iUnion fun b => (hc (x b.val) 0 (by intro g; simp)).2.1

/-- Absolute convergence on each pure orbit implies absolute convergence
for an invariant measure carried by the open radical cells. -/
theorem integrable_cells (P : UnipotentSeries A.D B) [Fintype B]
    (hb : UnipotentBoundedStatement.{u}) (hs : UnipotentRadicalSupportStatement.{u,v,w,r,u})
    (ho : OrbitalMeasureExpansionStatement.{u,u,u}) :
    letI := borel (I.Target Q y)
    ∀ (ρ : Measure (I.Target Q y)) [SigmaFinite ρ], ConjugacyInvariant ρ →
      (∀ᵐ a ∂ρ, a ∈ I.cells Q y) → ∀ f : A.T.space,
      Integrable (fun a : I.Target Q y => f.val ⟨A.G.indices A.V (I.targetIndex Q.P y), a⟩) ρ := by
  let := borel (I.Target Q y)
  have : BorelSpace (I.Target Q y) := ⟨rfl⟩
  intro ρ hρ hi ha f
  let J := ↥(UnipotentIndices A.G A.V (I.targetIndex Q.P y))
  let : Fintype J := P.componentFinite _
  let x (b : J) : I.Target Q y := (UnipotentIndices.orbit b A.ζ hb A.T.arch).heightPoint
  let R := P.componentRatios (I.targetIndex Q.P y) hb
  have hd : ∀ b c, IsConj (x b) (x c) → b = c := by
    intro b c h
    obtain ⟨g,hg⟩ := isConj_iff.mp h
    exact (UnipotentIndices.eq_iff b c).mpr (isConj_iff.mpr ⟨g.val,congrArg Subtype.val hg⟩)
  have hcover : ∀ᵐ a ∂ρ, ∃ b, IsConj (x b) a := by
    filter_upwards [ha] with a h
    obtain ⟨b,_,hc⟩ := (I.cells_iff Q y hb hs a).mp h
    exact ⟨b,hc⟩
  obtain ⟨_,_,_,he⟩ := (@ho (I.Target Q y) _ (partTopology A.Z A.V _) _ _ _ _ _ _
    ρ hρ hi J _ x hd (fun b => R.measure b)).1 hcover
  exact (he (fun a => f.val ⟨A.G.indices A.V (I.targetIndex Q.P y), a⟩)
    (fun b => (R.realizes b).integrable f)).1

end LeviInduction
end Langlands.Stabilization.Geometric
