import Langlands.Endoscopy.Weighted.AmbientTorusComplex
import Langlands.Endoscopy.Weighted.AbelianTorusInclusion
import Langlands.Endoscopy.Weighted.ShiftedAbelianLift
import Langlands.Endoscopy.Weighted.RegularToralStabilizerProof
import Langlands.Endoscopy.Weighted.FixedTorusCentralizerProof
import Langlands.GroupScheme.Rational.LeviFactorization

/-! # The inclusion from the two shifted stabilizers into the ambient tori -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.ShiftedClass
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open Nonstandard CentralProjection GeometricLie StableOrbit GaloisPointComparison
open Principal LeviCoverIndexProof TorusAbelianization
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {p : DiagramPinned F K} {X : p.lie} (B : ShiftedClass p X)
  {G : GroupScheme (Spec (CommRingCat.of F))} (i : B.n.group ⟶ G)

/-- The lower Lie centralizer and its centralizer in the ambient group. -/
structure TorusPlacement where
  S : CommGroupScheme (Spec (CommRingCat.of F))
  s : S.toGrp ⟶ B.n.group
  lowerMaximal : IsMaximalTorus s
  stabilizer : (Lie.elementCentralizer B.n.group B.basePoint.toMul).IsRepresentedBy s
  T : CommGroupScheme (Spec (CommRingCat.of F))
  t : T.toGrp ⟶ G
  maximal : IsMaximalTorus t
  centralizer : (torusCentralizer (s ≫ i)).IsRepresentedBy t

/-- For a finite order twist, both tori exist over the original field. -/
theorem exists_torusPlacement [CharZero F] [IsAlgClosure F K]
    (hG : IsConnectedReductive G) (α : Aut G) {m : ℕ}
    (hm : 0 < m) (hα : α ^ m = 1) (hi : IsConnectedFixed α i) :
    Nonempty (B.TorusPlacement i) := by
  have hreg := (diagramLeviShift B.D B.u B.v B.w B.regular B.Zbar B.central
    ⟨B.Ybar, B.source⟩).1
  obtain ⟨S, s, hs, hS⟩ := (regularToralStabilizer B.n.pin _ hreg B.basePoint B.base_mem).1
  obtain ⟨T, t, ht, hT⟩ := fixedTorusCentralizer F G hG α m hm hα B.n.group i hi S s hs
  exact ⟨S, s, hs, hS, T, t, ht, hT⟩

namespace TorusPlacement
variable {B i} (P : B.TorusPlacement i)
  {A : Type} [CommGroup A] [MulDistribMulAction (K ≃ₐ[F] K) A]
  (d : LieOrbitFactor (Points K p.group) (extend K p.group X) A)

/-- The lower torus centralizes itself, giving a morphism into the ambient torus. -/
def intoTorus : P.S.toGrp ⟶ P.T.toGrp :=
  P.centralizer.factorHom (P.s ≫ i) (range_le_torusCentralizer (P.s ≫ i))

theorem intoTorus_comp : P.intoTorus ≫ P.t = P.s ≫ i :=
  P.centralizer.factorHom_comp _ _

theorem mem_lower_iff (g : Points K B.n.group) :
    g ∈ B.lower d ↔ ∃ v : Points K P.S.toGrp, v ≫ P.s.hom.hom = g := by
  refine (Lie.mem_elementCentralizer_adjoint_iff (A := K) B.n.group B.basePoint.toMul g).symm.trans ?_
  rw [← P.stabilizer.2]
  exact SubgroupFunctor.mem_range

def element (v : Points K P.S.toGrp) : B.lower d :=
  ⟨_, (P.mem_lower_iff d _).mpr ⟨v, rfl⟩⟩

theorem element_surjective : Function.Surjective (P.element d) := by
  intro g
  obtain ⟨v, hv⟩ := (P.mem_lower_iff d _).mp g.property
  exact ⟨v, Subtype.ext hv⟩

variable [CharZero F] [IsAlgClosure F K]
  {C D : GroupScheme (Spec (CommRingCat.of F))} {δ : D ⟶ G} {q : C ⟶ D}
  (h : IsSimplyConnectedDerivedCover δ q) (f : p.group ⟶ C)
  (hsq : f ≫ q ≫ δ = B.D.f ≫ i)

def choice : AlgebraicFundamentalGroup.Choice F G :=
  ⟨P.T, P.t, P.maximal, D, C, δ, q, h⟩

/-- Compare the ambient and descended abelianizations in the given covering square. -/
def inclusion :
    {e : (B.abelianLift d).Inclusion (ambient K (P.choice h)) (rationalPoints.map i)
        (p.group.affinePointsTarget f (CommAlgCat.of F K)) //
      e.inc = B.n.group.affinePointsTarget i (CommAlgCat.of F K)} := by
  refine AbelianLift.Inclusion.ofTorus _ _ _ _ _
    (fun σ s => (conjugate_comp f σ s).symm)
    (fun σ s => (conjugate_comp i σ s).symm)
    (fun r => pointExtend_map i r) ?_
    (fun σ v => (conjugate_comp P.t σ v).symm) ?_ (fun _ hx => hx) (fun _ hx => hx)
  · intro g
    change (g ≫ f.hom.hom) ≫ (q ≫ δ).hom.hom = (g ≫ B.D.f.hom.hom) ≫ i.hom.hom
    rw [Category.assoc, Category.assoc, ← Grp.comp_hom_hom, hsq, Grp.comp_hom_hom]
  · intro v
    obtain ⟨w, rfl⟩ := P.element_surjective d v
    refine ⟨w ≫ P.intoTorus.hom.hom, ?_⟩
    change (w ≫ P.intoTorus.hom.hom) ≫ P.t.hom.hom = (w ≫ P.s.hom.hom) ≫ i.hom.hom
    rw [Category.assoc, Category.assoc, ← Grp.comp_hom_hom, P.intoTorus_comp, Grp.comp_hom_hom]

/-- On the lower torus the map of complexes is the geometric point map of
    the inclusion obtained from the centralizer. -/
theorem inclusion_torus (v : Points K P.S.toGrp) :
    (P.inclusion d h f hsq).val.p.f₁ (P.element d v) = v ≫ P.intoTorus.hom.hom := by
  apply (ambient K (P.choice h)).faithful
  rw [(P.inclusion d h f hsq).val.torus, (P.inclusion d h f hsq).property]
  change (v ≫ P.s.hom.hom) ≫ i.hom.hom = (v ≫ P.intoTorus.hom.hom) ≫ P.t.hom.hom
  rw [Category.assoc, Category.assoc, ← Grp.comp_hom_hom, ← P.intoTorus_comp, Grp.comp_hom_hom]

end TorusPlacement
end Langlands.Endoscopy.Weighted.ShiftedClass
