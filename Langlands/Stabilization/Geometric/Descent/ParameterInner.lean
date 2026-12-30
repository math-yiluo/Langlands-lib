import Langlands.Stabilization.Geometric.Descent.ParameterCommonTorus
import Langlands.Stabilization.Elliptic.GaloisTransfer.PairTorusComparisonProof

/-! # Endoscopic Weyl transformations on the common geometric torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.Galois
open Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open scoped Classical Pointwise CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Langlands.Stabilization.Geometric.Descent.Parameter

open GroupScheme GroupScheme.AlgebraicFundamentalGroup Singular Coefficient Elliptic
open Elliptic.KottwitzBoundaryProof Elliptic.GaloisTransfer

variable {F : Type} [Field F] [NumberField F]
  {I G : GroupScheme (Spec (CommRingCat.of F))} {i : I ⟶ G}
  {L R : MatrixLGroup Gal(AlgebraicClosure F/F)}
  {a : Choice F G} {M : DualModel F G L} {A : GaloisEllipticTriple F L}
local notation "K" => AlgebraicClosure F
local notation "TC" => CommGroupScheme.baseChange (algebraBaseMap F K)
local notation "GC" => GroupScheme.baseChange (algebraBaseMap F K)

/-- A geometric identification of an endoscopic torus with the specified
 torus, with comparison matrix in the endoscopic dual itself. -/
structure TorusMatch (M : DualModel F G L) (a : Choice F G) (A : GaloisEllipticTriple F L) where
  torus : Choice F A.H
  e : (TC).obj torus.torus ≅ (TC).obj a.torus
  u : ComplexGL L.n
  mem : u ∈ A.D.dual
  via : AdmissibleVia M A torus a e u

theorem Realizes.match_exists {t : TorusPoints a} (h : Realizes a M t A.toGaloisEllipticDatum)
    (b : Choice F A.H) : ∃ m : TorusMatch M a A, m.torus = b := by
  obtain ⟨e, u, hu, he, _⟩ := pairTorusComparison M a A h.2.1 h.2.2 b
  exact ⟨⟨b, e, u, hu, he⟩, rfl⟩

namespace TorusMatch

variable (m : TorusMatch M a A)
  (d : (CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj a.torus ≅
    (CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj a.torus)

/-- Endoscopic torus inclusion written on the common geometric torus. -/
def inclusion : ((TC).obj a.torus).toGrp ⟶ (GC).obj A.H :=
  CommGroupScheme.groupHom m.e.inv ≫ (GC).map m.torus.inclusion

/-- Conjugation on the common torus by a geometric point of the endoscopic group. -/
def Induced (m : TorusMatch M a A) (d : (TC).obj a.torus ≅ (TC).obj a.torus) : Prop :=
  ∃ y : rationalPoints ((GC).obj A.H),
  m.inclusion ≫ (((GC).obj A.H).innerIso y).hom = CommGroupScheme.groupHom d.hom ≫ m.inclusion

private theorem induced_iff : m.Induced d ↔
    ∃ y, m.torus.IsConjugationComparison K m.torus y (m.e ≪≫ d ≪≫ m.e.symm) := by
  apply exists_congr
  intro y
  let e : ((TC).obj m.torus.torus).toGrp ≅ ((TC).obj a.torus).toGrp := {
    hom := CommGroupScheme.groupHom m.e.hom
    inv := CommGroupScheme.groupHom m.e.inv
    hom_inv_id := congrArg CommGroupScheme.groupHom m.e.hom_inv_id
    inv_hom_id := congrArg CommGroupScheme.groupHom m.e.inv_hom_id }
  unfold inclusion Choice.IsConjugationComparison
  change (e.inv ≫ _) ≫ _ = _ ≫ e.inv ≫ _ ↔
    _ = (e.hom ≫ CommGroupScheme.groupHom d.hom ≫ e.inv) ≫ _
  constructor
  · intro h
    simpa only [Category.assoc, Iso.hom_inv_id_assoc] using congrArg (fun u => e.hom ≫ u) h
  · intro h
    simpa only [Category.assoc, Iso.inv_hom_id_assoc] using congrArg (fun u => e.inv ≫ u) h

private theorem compare (z : TorusDualPoints a) :
    m.u * A.model.embed m.torus (dualPullback m.torus a m.e.hom z) * m.u⁻¹ = M.embed a z :=
  m.via.2 z

private theorem equivariant (z : TorusDualPoints a) :
    dualPullback m.torus m.torus (m.e ≪≫ d ≪≫ m.e.symm).hom
        (dualPullback m.torus a m.e.hom z) =
      dualPullback m.torus a m.e.hom (dualPullback a a d.hom z) := by
  rw [dualPullback_comp, dualPullback_comp]
  simp

/-- Geometric induction is equivalent to an endoscopic dual representative
 for the corresponding transformation on all torus points. -/
theorem induced_iff_matrix : m.Induced d ↔ ∃ x ∈ A.D.dual, ∀ z,
    x * M.embed a z * x⁻¹ = M.embed a (dualPullback a a d.hom z) := by
  rw [m.induced_iff, A.model.compare, A.dual_eq]
  constructor
  · rintro ⟨y, hy, he⟩
    refine ⟨m.u * y * m.u⁻¹, A.D.dual.mul_mem (A.D.dual.mul_mem m.mem hy)
      (A.D.dual.inv_mem m.mem), fun z => ?_⟩
    rw [← m.compare z, ← m.compare (dualPullback a a d.hom z), ← m.equivariant, ← he]
    group
  · rintro ⟨x, hx, he⟩
    refine ⟨m.u⁻¹ * x * m.u, A.D.dual.mul_mem (A.D.dual.mul_mem (A.D.dual.inv_mem m.mem) hx)
      m.mem, fun t => ?_⟩
    obtain ⟨z, rfl⟩ : ∃ z, dualPullback m.torus a m.e.hom z = t := by
      refine ⟨dualPullback a m.torus m.e.inv t, ?_⟩
      rw [dualPullback_comp, Iso.hom_inv_id, dualPullback_id]
    have hh := he z
    rw [← m.compare z, ← m.compare (dualPullback a a d.hom z), ← m.equivariant] at hh
    apply mul_left_cancel (a := m.u)
    apply mul_right_cancel (b := m.u⁻¹)
    rw [← hh]
    group

/-- A group morphism intertwining the given torus embeddings carries an
 inducing geometric conjugation to one on the target. -/
theorem Induced.map {m : TorusMatch M a A} {d : (TC).obj a.torus ≅ (TC).obj a.torus}
    (h : m.Induced d) {H : GroupScheme (Spec (CommRingCat.of K))}
    (j : (GC).obj A.H ⟶ H) : ∃ y : rationalPoints H,
    (m.inclusion ≫ j) ≫ (H.innerIso y).hom = CommGroupScheme.groupHom d.hom ≫ m.inclusion ≫ j := by
  obtain ⟨x, hx⟩ := h
  refine ⟨rationalPoints.map j x, ?_⟩
  rw [Category.assoc, rationalPoints.map_apply, ← innerIso_hom_comp, ← Category.assoc,
    hx, Category.assoc]

end TorusMatch

namespace EllipticPresentation

variable {x : rationalPoints G} {E : EllipticPresentation x}
  {hi : (G.pointCentralizer x).IsRepresentedBy i} {hI : IsConnectedReductive I}
  [IsSeparated G.X.hom] {N : DualModel F I R} {B : GaloisEllipticTriple F R}

/-- The inclusion of the two endoscopic Weyl subgroups follows from a
 geometric morphism identifying their tori on the common coordinates. -/
theorem inner_le (m : TorusMatch M E.choice A) (n : TorusMatch N (E.centralizerChoice hi hI) B)
    (j : (GC).obj B.H ⟶ (GC).obj A.H) (hj : n.inclusion ≫ j = m.inclusion) :
    innerWeyl N (E.centralizerChoice hi hI) B.toGaloisEllipticDatum
        (matrixWeyl N (E.centralizerChoice hi hI)) ≤
      innerWeyl M E.choice A.toGaloisEllipticDatum (matrixWeyl N (E.centralizerChoice hi hI)) := by
  rintro w ⟨u, hu, he⟩
  obtain ⟨d, _, hd⟩ := he.geometric
  have hc := ((n.induced_iff_matrix d).mpr ⟨u, hu, hd⟩).map j
  rw [hj] at hc
  obtain ⟨g, hg, hg'⟩ := (m.induced_iff_matrix d).mp hc
  refine ⟨g, hg, A.D.le hg, fun z => ?_⟩
  have hz := (N.isDual (E.centralizerChoice hi hI)).1 ((hd (mulPoint E.choice z)).symm.trans (he.2 z))
  exact (hg' (mulPoint E.choice z)).trans (congrArg (M.embed E.choice) hz)

end EllipticPresentation

end Langlands.Stabilization.Geometric.Descent.Parameter
