import Langlands.Stabilization.Geometric.Descent.ParameterInner

/-! # Comparison of the Weyl orders for matched endoscopic parameters -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.Galois
open Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Langlands.Stabilization.Geometric.Descent.Parameter

open GroupScheme GroupScheme.AlgebraicFundamentalGroup Singular Coefficient Elliptic
open Elliptic.KottwitzBoundaryProof

attribute [local instance] torus_smooth

variable {F : Type} [Field F] [NumberField F]
  {I G : GroupScheme (Spec (CommRingCat.of F))} {i : I ⟶ G}
  {L R : MatrixLGroup Gal(AlgebraicClosure F/F)}
  {x : rationalPoints G} {E : EllipticPresentation x}
  {hi : (G.pointCentralizer x).IsRepresentedBy i} {hI : IsConnectedReductive I}
  [IsSeparated G.X.hom] {M : DualModel F G L} {N : DualModel F I R}
  {B : GaloisEllipticTriple F R} {s : centreRep (Elliptic.torusAction E.choice)}
local notation "GC" => GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))
local notation "T" => centreRep (Elliptic.torusAction E.choice)
local notation "bI" => EllipticPresentation.centralizerChoice E hi hI
local notation "W" => matrixWeyl N (bI)

/-- An ambient triple over a given realized descendant parameter. The two
 torus inclusions are intertwined by a morphism over the algebraic closure. -/
structure MatchedPair (M : DualModel F G L)
    (h : Realizes (bI) N s B.toGaloisEllipticDatum) where
  ambient : GaloisEllipticTriple F L
  t : T
  fibre : ∃ z, t = s + (E.descendantInTorus hi hI).hom z
  realizes : Realizes E.choice M t ambient.toGaloisEllipticDatum
  above : TorusMatch M E.choice ambient
  below : TorusMatch N (bI) B
  inclusion : (GC).obj B.H ⟶ (GC).obj ambient.H
  commutes : below.inclusion ≫ inclusion = above.inclusion

namespace MatchedPair

variable {h : Realizes (E.centralizerChoice hi hI) N s B.toGaloisEllipticDatum}
  (c : MatchedPair M h) (hG : IsConnectedReductive G)
local notation "f" => dualCentreMap hI hG i

/-- The ambient endoscopic Weyl subgroup restricted to the acting group of
 the descendant. This subgroup can vary over the fibre. -/
def intersection : Subgroup W := innerWeyl M E.choice c.ambient.toGaloisEllipticDatum W

theorem le : innerWeyl N (bI) B.toGaloisEllipticDatum W ≤ c.intersection :=
  EllipticPresentation.inner_le c.above c.below c.inclusion c.commutes

theorem fixes (w : W) (hw : w ∈ c.intersection) : w • s = s := by
  obtain ⟨u, hu, he⟩ := hw
  let D := c.ambient.D
  have hc : u ∈ connectedComponentIn {g | g ∈ L.dual ∧ D.s * g = g * D.s} 1 := by
    rw [← D.dual_eq]
    exact hu
  have hs : D.s * u = u * D.s := (connectedComponentIn_subset _ _ hc).2
  have ht : D.s = point M E.choice c.t := c.realizes.1
  have heq : w • c.t = c.t := by
    apply point_injective M E.choice
    rw [← he.2, ← ht, ← hs, mul_inv_cancel_right]
  obtain ⟨z, hz⟩ := c.fibre
  rw [hz, smul_add, show w • (E.descendantInTorus hi hI).hom z = _ from
    matrixWeyl_fixes N (bI) hI w z] at heq
  exact add_right_cancel heq

/-- The two inner subgroups and their inclusions on the common torus. -/
def weyl : WeylData (E.descendantInTorus hi hI) W := h.weyl hI c.intersection c.le c.fixes

def realization : c.weyl.Realization M :=
  ⟨c.t, c.fibre, c.ambient.toGaloisEllipticDatum, c.realizes⟩

theorem aligned : WeylData.Alignment c.realization := ⟨E.ambient_lift hi hI M N, rfl⟩

def descendantEquiv : c.weyl.descendantOuter ≃ B.D.Out :=
  (h.models hI c.intersection c.le c.fixes).outerEquiv

/-- The ambient outer classes admitting a fixed descendant Weyl coset. -/
abbrev pairClasses := {q : c.ambient.D.Out // WeylData.HasRationalRepresentative c.realization q}

def ambientEquiv : c.weyl.pairOuter f ≃ c.pairClasses := c.aligned.pairEquiv hG

/-- The shift image does not involve the varying intersection subgroup. -/
def base (h : Realizes (bI) N s B.toGaloisEllipticDatum) :
    WeylData (E.descendantInTorus hi hI) W := h.weyl hI _ le_rfl h.inner_fixes

/-- The order comparison on the common torus with the outer factors
 expressed using the actual Galois elliptic triples. -/
theorem order : Nat.card B.D.Out = Nat.card ((base h).shifts f) * Nat.card c.pairClasses *
    Nat.card c.weyl.components := by
  rw [← Nat.card_congr c.descendantEquiv, ← Nat.card_congr (c.ambientEquiv hG)]
  exact c.weyl.order f

/-- Individual weight for the summation in (6.4). -/
theorem weight : (Nat.card c.pairClasses : ℂ)⁻¹ * (Nat.card c.weyl.components : ℂ)⁻¹ =
    Nat.card ((base h).shifts f) * (Nat.card B.D.Out : ℂ)⁻¹ := by
  rw [← Nat.card_congr c.descendantEquiv, ← Nat.card_congr (c.ambientEquiv hG)]
  exact c.weyl.weight f

/-- The underlying parameter lies in a single fibre depending on the
 descendant, independently of the intersection used for the order. -/
def parameter : (base h).Fibre f (base h).cocycle := c.weyl.parameter hG M c.realization

theorem parameter_eq (u : MatchedPair M h) : u.parameter hG = c.parameter hG ↔
    ∃ w ∈ (base h).rational, ∃ g, Represents (a := E.choice) M w g ∧
      c.ambient.toGaloisEllipticDatum.IsIso u.ambient.toGaloisEllipticDatum g := by
  let v : c.weyl.Realization M := ⟨u.t, u.fibre, u.ambient.toGaloisEllipticDatum, u.realizes⟩
  exact c.aligned.parameter_eq hG v

end MatchedPair

end Langlands.Stabilization.Geometric.Descent.Parameter
