import Langlands.Stabilization.Local.WeightedPadic.SchemeParabolic
import Langlands.Stabilization.Local.WeightedPadic.TwistedParabolicModelProof
import Langlands.Endoscopy.SimultaneousTransfer.LeviCentralizer
import Langlands.GroupScheme.Rational.CentralTorusFixedness
import Langlands.GroupScheme.Rational.LocalFieldDensity
import Langlands.AlgebraicGeometry.PointTopology.RationalDensityExt
import Langlands.AlgebraicGeometry.SmoothReducedProof
import Langlands.GroupScheme.Rational.LeviAmbientTransport
import Langlands.GroupScheme.Derived.RelativeMaximalTorusProduct

/-! # Dynamic parabolics and equality of rational radicals -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy.SimultaneousTransfer Langlands.AlgebraicGeometry.PointTopology
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ X.G} {t : T.toGrp ⟶ M.G} {ξ : cocharacterLattice T}
  {j : M.G ⟶ X.G} {z : rationalPoints X.G}

namespace SchemeParabolic

/-- The scheme parabolic and its radical represent both dynamic subgroups
for the same cocharacter of the ambient group. -/
structure IsDynamic (A : SchemeParabolic X M j z)
    (ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ X.G) : Prop where
  parabolic : (Dynamic.parabolic ν).IsRepresentedBy A.incl
  radical : (Dynamic.unipotent ν).IsRepresentedBy (A.radical ≫ A.incl)

theorem IsDynamic.points {A : SchemeParabolic X M j z}
    {ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ X.G} (h : A.IsDynamic ν) :
    A.points = (Dynamic.unipotent ν).carrier (Over.mk (𝟙 _)) := by
  rw [← h.radical.2]
  rfl

/-- A fixed central cocharacter of the Levi realizes a scheme parabolic
whenever the given Levi represents its centralizer in the ambient group. -/
theorem exists_dynamic (L : SourceLevi X M) (ht : t ≫ L.L.levi ≫ L.L.incl = i)
    (hc : IsCentral (CommGroupScheme.groupHom ξ ≫ t))
    (hf : (CommGroupScheme.groupHom ξ ≫ t) ≫ M.α.hom = CommGroupScheme.groupHom ξ ≫ t)
    (hj : (Dynamic.centralizer (CommGroupScheme.groupHom ξ ≫ i)).IsRepresentedBy
      (L.L.levi ≫ L.L.incl)) :
    ∃ A : SchemeParabolic X M (L.L.levi ≫ L.L.incl) L.L.z,
      A.IsDynamic (CommGroupScheme.groupHom ξ ≫ i) := by
  let ν := CommGroupScheme.groupHom ξ ≫ i
  obtain ⟨D⟩ := twistedParabolicModel (L.L.levi ≫ L.L.incl) ν X.D.reductive hj
  have hfix (m : rationalPoints M.G) : ν ≫ (adjointAt X.α (L.L.chart.j m)).hom = ν := by
    have he : (CommGroupScheme.groupHom ξ ≫ t) ≫ (adjointAt M.α m).hom =
        CommGroupScheme.groupHom ξ ≫ t := by
      rw [adjointAt, Iso.trans_hom, ← Category.assoc, hf, hc.comp_innerIso_hom]
    have hν : ν = (CommGroupScheme.groupHom ξ ≫ t) ≫ L.L.levi ≫ L.L.incl := by
      rw [Category.assoc, ht]
    rw [hν, Category.assoc, ← L.L.leviSquare m, ← Category.assoc, he]
  choose act hact using fun m => D.action _ (hfix m)
  refine ⟨{
    P := D.P
    U := D.U
    incl := D.p
    levi := D.l
    radical := D.r
    parabolic := D.parabolic
    rational := D.levi
    unipotent := D.unipotent
    decomposition := D.decomposition
    inclusion := D.comp
    twist := L.L.twist
    action := act
    square := ?_ }, D.parabolic_rep, D.radical_rep⟩
  intro m
  simpa only [L.L.origin, L.L.points] using hact m

private theorem radical_range {P Q U V : GroupScheme (Spec (CommRingCat.of F))}
    {r : U ⟶ P} {s : V ⟶ Q} {p : P ⟶ X.G} {q : Q ⟶ X.G}
    (hr : LeviSubgroup.IsGeometricUnipotentRadical r)
    (hs : LeviSubgroup.IsGeometricUnipotentRadical s)
    (e : P ≅ Q) (he : e.hom ≫ q = p) :
    (rationalPoints.map (r ≫ p)).range = (rationalPoints.map (s ≫ q)).range := by
  have h := SubgroupFunctor.range_comp_eq_of_range_eq _ _ q
    ((hr.comp_iso e).1.range_eq hs.1)
  rw [Category.assoc, he] at h
  exact congrArg (fun U => U.carrier (Over.mk (𝟙 _))) h

/-- Identifying the parabolic inclusions identifies the radical points. -/
theorem points_eq (A : SchemeParabolic X M j z) (J : LeviCoordinates X.α M.α)
    (e : A.P ≅ J.P) (he : e.hom ≫ J.incl = A.incl) : A.points = J.chart.U := by
  rw [J.range]
  exact radical_range A.unipotent J.unipotent e he

end SchemeParabolic

/-- Equality of point inclusions determines the actual Levi map by density. -/
theorem leviMap_eq (L : SourceLevi X M) (J : LeviCoordinates X.α M.α)
    (hi : J.chart.i = L.L.chart.i) : J.levi ≫ J.incl = L.L.levi ≫ L.L.incl := by
  have := M.D.reductive.smooth
  have := M.D.reductive.connectedSpace
  have : IsReduced M.G.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field F _ M.G.X.hom
  apply Grp.hom_ext
  apply hom_ext_of_denseRationalPoints (hasDenseRationalPoints_of_localField F M.G)
  intro m
  exact (J.points m).symm.trans ((DFunLike.congr_fun hi m).trans (L.L.points m))

/-- Matching parabolic subgroups have the same radical in the ambient rational points. -/
theorem chartRadical_eq (L : SourceLevi X M) (J : LeviCoordinates X.α M.α)
    (e : J.P ≅ L.L.P) (he : e.hom ≫ L.L.incl = J.incl) : J.chart.U = L.L.chart.U := by
  rw [J.range, L.L.range]
  exact SchemeParabolic.radical_range J.unipotent L.L.unipotent e he

end Langlands.Stabilization.Local.WeightedPadic
