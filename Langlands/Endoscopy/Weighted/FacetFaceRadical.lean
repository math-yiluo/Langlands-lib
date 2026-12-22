import Langlands.Endoscopy.Weighted.FacetWeightSplit
import Langlands.Endoscopy.Weighted.FacetModelPieces
import Langlands.Endoscopy.Weighted.LeadingHeight
import Langlands.Endoscopy.Weighted.LieClassChangeProof
import Langlands.GroupScheme.Rational.NestedParabolicContainment
import Langlands.GroupScheme.Rational.CharacterLine

/-! # Removing the unipotent radical from a face weight -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology QuotientIntegration Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

namespace LocalParabolic

variable {G M L U : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {B : IntegralModel ↥𝒪[F] F G} {i : M ⟶ G} {j : L ⟶ G}

/-- A unipotent group mapping into the parabolic does not change its height. -/
theorem height_unipotent_map_mul (P : LocalParabolic B i) (f : U ⟶ P.P)
    (h : IsUnipotent U) (b : rationalPoints U) (g : rationalPoints G) :
    P.height (rationalPoints.map (f ≫ P.p) b * g) = P.height g := by
  obtain ⟨_, ⟨a, rfl⟩, k, hk, rfl⟩ := Set.eq_univ_iff_forall.mp P.covering g
  have he : rationalPoints.map (f ≫ P.p) b = rationalPoints.map P.p (rationalPoints.map f b) :=
    by simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
  rw [he, ← mul_assoc, ← map_mul, P.height_eq _ (rationalPoints.map f b * a)
    (by rw [inv_mul_cancel_left]; exact hk), P.height_eq _ a
    (by rw [inv_mul_cancel_left]; exact hk), map_mul, Facet.valuationHeight_mul]
  have hz : valuationHeight U b = 0 := by
    refine AddMonoidHom.ext fun χ => ?_
    rw [h.rationalCharacter_eq_zero χ, map_zero, AddMonoidHom.zero_apply]
  rw [valuationHeight_map P.retract, valuationHeight_map f, hz]
  simp

/-- Every chamber contained in a parabolic ignores its unipotent radical. -/
theorem height_nested_radical_mul (P : LocalParabolic B i) (Q : LocalParabolic B j)
    (hle : SubgroupFunctor.range P.p ≤ SubgroupFunctor.range Q.p)
    (r : U ⟶ Q.P) (hr : IsUnipotentRadical r) (b : rationalPoints U)
    (g : rationalPoints G) :
    P.height (rationalPoints.map (r ≫ Q.p) b * g) = P.height g := by
  have : Smooth Q.P.X.hom := Q.parabolic.smooth
  have : IsAffineHom Q.P.X.hom := Q.levi.isAffineHom
  have : ConnectedSpace Q.P.X.left := Q.levi.connectedSpace
  let hQ : (SubgroupFunctor.range Q.p).IsRepresentedBy Q.p :=
    ⟨Q.parabolic.isClosedSubgroup.mono_overHom, rfl⟩
  let a := hQ.factorHom P.p hle
  have ha : a ≫ Q.p = P.p := hQ.factorHom_comp P.p hle
  obtain ⟨_, s, hs, _⟩ := Q.levi.exists_unipotentRadical
  have hr' : SubgroupFunctor.range r ≤ SubgroupFunctor.range a := by
    rw [hr.range_eq hs.1]
    exact range_normalUnipotent_le_nestedParabolic _ _ _ _ P.parabolic
      Q.parabolic.isClosedSubgroup ha hs
  have hinc : SubgroupFunctor.range (r ≫ Q.p) ≤ SubgroupFunctor.range P.p := by
    intro T z hz
    obtain ⟨v, rfl⟩ := SubgroupFunctor.mem_range.mp hz
    obtain ⟨u, hu⟩ := SubgroupFunctor.mem_range.mp (hr' T (show v ≫ r.hom.hom ∈
      (SubgroupFunctor.range r).carrier T from ⟨v, rfl⟩))
    refine SubgroupFunctor.mem_range.mpr ⟨u, ?_⟩
    rw [← ha, Grp.comp_hom_hom, Grp.comp_hom_hom, ← Category.assoc, hu, Category.assoc]
  let hP : (SubgroupFunctor.range P.p).IsRepresentedBy P.p :=
    ⟨P.parabolic.isClosedSubgroup.mono_overHom, rfl⟩
  have he := P.height_unipotent_map_mul (hP.factorHom _ hinc) hr.isUnipotent b g
  rwa [hP.factorHom_comp] at he

end LocalParabolic

namespace Facet.Inherited.Parabolic

variable {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {v₀ : ToralPoint D ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {Y : Inherited t S W v₀ e P} (J : Y.Parabolic T q)

private local instance rm : MeasurableSpace (t.relative e S T) := borel _
private local instance rb : BorelSpace (t.relative e S T) := ⟨rfl⟩

/-- Projected negative heights before subtracting the common reference vertex. -/
def faceVertices (g : rationalPoints Y.C.G) (a : J.Chambers) : t.relative e S T :=
  Y.parabolics.vertex (Y.M.project t e Y.height T) g a.val

theorem faceWeight_eq_hull (g : rationalPoints Y.C.G) :
    J.faceWeight g = arthurWeight volume (J.faceVertices g) := by
  simp only [faceWeight, sub_eq_neg_add]
  exact arthurWeight_add_const volume _ (J.faceVertices g)

theorem faceVertices_unipotent_mul (b : rationalPoints J.U) (g : rationalPoints Y.C.G) :
    J.faceVertices (J.unipotent b * g) = J.faceVertices g := by
  funext a
  unfold faceVertices LocalParabolics.vertex unipotent
  rw [(Y.parabolics.chart a.val).height_nested_radical_mul J.Q a.property J.u J.radical]

theorem faceWeight_unipotent_mul (b : rationalPoints J.U) (g : rationalPoints Y.C.G) :
    J.faceWeight (J.unipotent b * g) = J.faceWeight g := by
  rw [faceWeight_eq_hull, faceWeight_eq_hull, faceVertices_unipotent_mul]

omit [FiniteDimensional ℝ V] in
theorem levi_mul_unipotent (l : rationalPoints J.L.G) (b : rationalPoints J.U) :
    ∃ c : rationalPoints J.U, rationalPoints.map J.l l * J.unipotent b =
      J.unipotent c * rationalPoints.map J.l l := by
  let u := rationalPoints.map J.u
  let x := rationalPoints.map J.Q.l l
  have hc : x * u b * x⁻¹ ∈ u.range :=
    J.radical.isNormal _ x (u b) (Subgroup.mem_top _) ⟨b, rfl⟩
  obtain ⟨c, hc⟩ := hc
  refine ⟨c, ?_⟩
  have hx : rationalPoints.map J.Q.p x = rationalPoints.map J.l l := by
    conv => rhs; rw [← J.Q.inclusion]
    simp only [x, rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
  have hu (a : rationalPoints J.U) : rationalPoints.map J.Q.p (u a) = J.unipotent a := by
    simp only [u, unipotent, rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
  rw [← hx, ← hu, ← hu, hc, map_mul, map_mul, map_inv, inv_mul_cancel_right]

theorem weight_unipotent_mul (z : RationalLie.Space Y.M.G)
    (hz : J.centralizer z ≤ (rationalPoints.map J.j).range)
    (b : rationalPoints J.U) (g : rationalPoints Y.C.G) (a : LeftQuotient (J.centralizer z)) :
    J.weight z hz (J.unipotent b * g) a = J.weight z hz g a := by
  induction a using Quotient.inductionOn with
  | _ l =>
    obtain ⟨c, hc⟩ := J.levi_mul_unipotent l b
    rw [weight_mk, weight_mk, ← mul_assoc, hc, mul_assoc, faceWeight_unipotent_mul]

end Facet.Inherited.Parabolic
end Langlands.Endoscopy.Weighted
