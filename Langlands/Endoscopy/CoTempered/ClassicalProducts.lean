import Langlands.Endoscopy.CoTempered.TemperedProductOn
import Langlands.Endoscopy.CoTempered.MixedPoles
import Langlands.Endoscopy.GenericIntertwining.PadicClassical
import Langlands.Endoscopy.GenericIntertwining.SameLeviGallery

/-! # Classical lift products and the mixed line -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining Aubert.General

universe u v l g d w
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G]

namespace WeylValue

section
variable {D D' D'' : Parabolic G} {r : Lift D D'} {s : Lift D' D''} {t : Lift D D''}
    {V : Type d} [AddCommGroup V] [Module ℂ V]

/-- Induce the Levi identification for the two lifts of the composite. -/
def changeLift (q : LiftProduct r s t) (π : Representation ℂ D.M V) :
    (D''.ind (s.act (r.act π))).Equiv (D''.ind (t.act π)) :=
  Induction.smoothInducedEquiv D''.P
    (twistEquiv D''.half.toMonoidHom (Representation.Equiv.mk (q.cast π).toLinearEquiv
      (fun p => (q.cast π).isIntertwining' (D''.split.projection p))))

theorem changeLift_apply (q : LiftProduct r s t) (π : Representation ℂ D.M V)
    (f : D''.sections (s.act (r.act π))) : changeLift q π f = D''.map (q.cast π) f := rfl

end

open Langlands.Endoscopy.LocalFactor LocalFactor.CommonClosure LocalFactor.CommonClosureSpectral
open LocalFactor.CommonClosureWeilDeligne LocalFactor.NonabelianSystem VirtualRepresentation
open ClassicalTits LiftScalar ClassicalWeight ClassicalFold ClassicalPinned PadicLift
open scoped Classical

set_option maxHeartbeats 1600000 in
/-- Use the classical left cocycle for the three specific transports
and restrict same-Levi multiplication to the three parabolics in use. -/
theorem ProductOn.ofPadic (law : PadicClassicalStatement.{u,v,l,g,d})
    {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (e : ReciprocityFamily F)
    (ε : Assignment.{u,v} F) (hε : IsSystem F e ε) (E : Extension F)
    (ψ : AdditiveCharacter F E) (μ : SelfDualMeasure F E ψ)
    (w₀ : weilSubgroup F E) (hw : reciprocityUnits F e E w₀ = -1)
    (Φ : GeometricFrobenius F E) {k : Kind} {n : ℕ} (L M N : Levi k n) (hL : Form L)
    (a b : Signed n) (P : LiftScalar.Path (Weight n)) (x : L.splitCenter) (c : Weight n → L.splitCenter)
    (A R : LiftScalar.Path (Lattice n))
    (hP : ClassicalWeight.Realizes L M N a b P x c) (hR : ClassicalFold.Realizes L M N a b A R)
    (J : PadicClassical.Parameter.{u,v} ψ w₀ L P)
    {K : Type l} [Field K] [Algebra E.field K]
    {U : Frame k n K G} {D D' D'' : Parabolic G} (h : U.Realizes L D E.field)
    {r : Lift D D'} {s : Lift D' D''} {t : Lift D D''} (q : Correction h a b r s t)
    {V : Type d} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ D.M V)
    (central : ∀ y : L.splitCenter, ∀ v : V,
      π (Frame.eval h y (-1)) v = ((J.torus y.val).toMul : ℂ) • v)
    (Rπ : SameLeviFamily D.M π) (Rπ' : SameLeviFamily D'.M (r.act π))
    (S : Set (LeviParabolic D.M)) (mul : Rπ.MultiplicativeOn S)
    (h₁ : D.toLevi ∈ S) (h₂ : r.pullback ∈ S) (h₃ : t.pullback ∈ S)
    (conj : (q.p.transports_pullback.left π 1).comp (Rπ r.pullback t.pullback) =
      (Rπ' D'.toLevi s.pullback).comp (r.transports_pullback.left π 1))
    {X Y Z : Inducing.{g,d} G}
    (i : X.act.Equiv (D.ind π)) (j : Y.act.Equiv (D'.ind (r.act π)))
    (k' : (D''.ind (t.act π)).Equiv Z.act) :
    let B := J.factors R e ε hε μ Φ
    ProductOn (A := X) (B := Y) (C := Z)
      ⟨D, D', r, V, π, Rπ, B.first, i, j.symm⟩
      ⟨D', D'', s, V, r.act π, Rπ', B.second, j, (changeLift q.p π).trans k'⟩
      ⟨D, D'', t, V, π, Rπ, B.direct, i, k'⟩ := by
  have hscalar := law F e ε hε E ψ μ w₀ hw Φ L M N hL a b P x c A R hP hR J h q
    q.p.transports_pullback s.transports_pullback t.transports_pullback π central
  exact ProductOn.mk q.p π Rπ Rπ' _ _ _ i j k' _ (fun _ => rfl)
    (mul _ h₁ _ h₂ _ h₃) conj hscalar

end WeylValue

namespace Mixed.UpperSeries.Presentations

variable {b : ℕ+} {k : ℕ} {K : OpenSubgroup G} {U : UpperSeries.{g,d} b k K}
    {e : Fin k → ℝ} {W : Type w} [Group W]

/-- The six presentations are only used at imaginary parameters. The
denominators on the mixed line are those of the rational presentations. -/
def upperOfWeyl (R : U.Presentations e) (J : U.Images e) (mixed : MixedLineStatement.{g,d})
    (law : NormalizedProductOnStatement.{g,d}) (w₁ w₂ u : W) (hc : Commute u w₁)
    (realize : ∀ p, (∀ i, (p i).re = 0) →
      ∃ S : WeylSystemOn.{g,d,w} G W, S.Represents w₂ (U.reorder p) ∧
        S.Represents w₁ (U.long p) ∧ S.Represents u (U.bottom p) ∧
        S.Represents (w₂⁻¹ * u * w₂) (U.sorted p) ∧ S.Represents w₂ (U.reorder' p) ∧
        S.Represents w₁ (U.long' p)) :
    UpperLine.{g,d,w} b J.diagram.compact.fiber J.bottom := by
  refine R.upper J mixed w₁ w₂ u hc ?_
  intro p hp
  obtain ⟨S, ha, hb, hc', hd, he, hf⟩ := realize p hp
  exact S.tempered law (U.rectangle p) w₁ w₂ u ha hb hc' hd he hf

end Mixed.UpperSeries.Presentations
end Langlands.Endoscopy.CoTempered.MainDiagram
