import Langlands.Endoscopy.Weighted.FacetFaceDirection
import Langlands.Endoscopy.Weighted.FacetApartmentParabolic
import Langlands.Endoscopy.Weighted.FacetApartmentDescent
import Langlands.Endoscopy.Weighted.FacetRationalDirection
import Langlands.Endoscopy.Weighted.FacetSubsystemChartProof
import Langlands.Endoscopy.Weighted.FacetSubsystemTransportProof

/-! # The rational parabolic attached to a face inside a Levi -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open scoped RealInnerProductSpace CategoryTheory.MonObj

universe i x y r u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace Inherited.Parabolic

variable {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters D} {t : Transport R k}
  {v₀ : ToralPoint D ℚ} {W : Words I} {Y : Inherited t S W v₀ e P}
  (J : Y.Parabolic T q) (h : t.flat e ∅) (hh : h ∈ t.inside e S)

include J hh in
/-- Existence of the rational face parabolic, its Levi and a defining
apartment cocharacter, without a choice of integral model. -/
theorem exists_faceRootParabolic :
    ∃ (X : Y.RootParabolic (faceLevi t e T h) (faceRoots t e T q h))
      (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ Y.C.G) (m : D.X →ₗ[ℤ] ℤ),
      Y.C.InApartment ψ m ∧ SubgroupFunctor.range X.p = Dynamic.parabolic ψ ∧
      SubgroupFunctor.range (X.l ≫ X.p) = Dynamic.centralizer ψ := by
  obtain ⟨d, hd, hs⟩ := t.exists_integral_direction e h
  obtain ⟨m, hm, hT, hq⟩ := J.exists_faceDirection h d hd (fun a _ => (hs a).2)
    (fun a _ => by
      rw [le_iff_lt_or_eq, le_iff_lt_or_eq]
      exact or_congr (hs a).1 (eq_comm.trans ((hs a).2.trans eq_comm)))
  obtain ⟨ψ, hψ⟩ := Y.realizes.exists_inApartment m hm
  have hsub : S ⊆ faceLevi t e T h :=
    fun _ ha => ⟨J.contains ha, t.inner_rootVector_eq_zero e ha hh⟩
  have ht : faceLevi t e T h ⊆ R := fun _ ha => J.sub ha.1
  have hr : faceRoots t e T q h ⊆ R := by
    rintro a (ha | ha)
    · exact J.roots ha.1
    · exact J.sub ha.1
  obtain ⟨X, hX⟩ := RootParabolic.exists_of_inApartment (Y := Y) hψ hsub ht hr hT hq
  exact ⟨X, ψ, m, hψ, hX⟩

/-- A face parabolic retaining the initial Levi, with the prescribed Lie
supports for the parabolic and its Levi. -/
def faceRootParabolic (J : Y.Parabolic T q) (h : t.flat e ∅) (hh : h ∈ t.inside e S) :
    Y.RootParabolic (faceLevi t e T h) (faceRoots t e T q h) :=
  (J.exists_faceRootParabolic h hh).choose

end Inherited.Parabolic

/-- The local form of the face construction uses restriction of charts and
transport and the special base for the resulting Levi. -/
theorem faceParabolic_of (hC : SubsystemChartStatement.{i,x,y,r,u})
    (hT : SubsystemTransportStatement.{i,x,y,r,u}) (hB : LeviBaseStatement.{i,x,y,r,u}) :
    FaceParabolicStatement.{i,x,y,r,u,v} := by
  intro D I R S k _ _ F _ _ _ _ A B P V _ _ _ e W t v₀ N hp hr he h₀ Y T q J h hh _
  obtain ⟨L, _⟩ := (J.faceRootParabolic h hh).exists_parabolic hC hT hB hp hr he h₀
  exact ⟨L⟩

/-- The face construction with the proved subsystem chart and transport
statements: only the special base of a rational Levi remains as input. -/
theorem faceParabolic_of_leviBase (hB : LeviBaseStatement.{i,x,y,r,u}) :
    FaceParabolicStatement.{i,x,y,r,u,v} :=
  faceParabolic_of subsystemChart subsystemTransportStatement hB

end Langlands.Endoscopy.Weighted.Facet
