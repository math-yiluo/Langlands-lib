import Langlands.Endoscopy.Cover.GeometricLift
import Langlands.Endoscopy.Cover.GeometricPreimageProof
import Langlands.Endoscopy.Cover.PreimageLatticeProof
import Langlands.Endoscopy.Cover.BorelPresentationProof
import Langlands.Endoscopy.Cover.RationalFactorizationProof
import Langlands.Endoscopy.Cover.RationalLiftProof

/-! # Evaluating the geometric preimage and descending the lift -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace Langlands.Endoscopy.Cover

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality _root_.Topology
open _root_.CategoryTheory.CartesianMonoidalCategory
open GroupScheme.AlgebraicFundamentalGroup
open scoped _root_.CategoryTheory.MonObj SemidirectProduct

universe u v l

namespace GeometricPreimage

variable {k : Type u} [Field k] [TopologicalSpace k] [IsTopologicalRing k]
  {G : GroupScheme (Spec (CommRingCat.of k))} {a b : Choice k G}
  {A : AutomorphicAction a.torus.toGrp a.cover} {R : CommGroupScheme (Spec (CommRingCat.of k))}
  (D : GeometricPreimage a A b R)

/-- Evaluate both coordinates of the map to the semidirect product. -/
def points : TorusPoints k R →ₜ*
    (ReductivePoints k a.cover ⋊[torusConjugationPoints k G a A] TorusPoints k a.torus) := by
  let j : TorusPoints k R → ReductivePoints k a.cover ⋊[torusConjugationPoints k G a A]
      TorusPoints k a.torus := fun x => ⟨x ≫ D.y, torusPointsHom k D.t x⟩
  refine ⟨MonoidHom.mk' j (fun x z => SemidirectProduct.ext (D.mul x z)
    (map_mul (torusPointsHom k D.t) x z)), ?_⟩
  let : TopologicalSpace (CommAlgCat.of k k) := inferInstanceAs (TopologicalSpace k)
  let : IsTopologicalRing (CommAlgCat.of k k) := inferInstanceAs (IsTopologicalRing k)
  let y : TorusPoints k R → ReductivePoints k a.cover := fun x => x ≫ D.y
  have hy : Continuous y :=
    GroupScheme.continuous_affinePointPostcomp R.toGrp (H := a.cover) (CommAlgCat.of k k) D.y
  exact (SemidirectProduct.homeomorphProd (torusConjugationPoints k G a A)).symm.continuous.comp
    (hy.prodMk (torusPointsHom k D.t).continuous)

/-- The defining square on rational points. -/
theorem points_eq (x : TorusPoints k R) :
    derivedPointsMap k G a (D.points x).left * maximalInclusion k G a (D.points x).right =
      maximalInclusion k G b (torusPointsHom k D.r x) := by
  have he := D.pb.w
  rw [subgroupProductMap,MonObj.comp_mul,← Category.assoc,← Category.assoc,lift_fst,lift_snd] at he
  have hx := congrArg (fun f => x ≫ f) he
  dsimp only at hx
  rw [MonObj.comp_mul,← Category.assoc,← Category.assoc,← Category.assoc] at hx
  exact hx

/-- Rational factorization lifts through the defining pullback of `R`. -/
theorem surjective (hs : HasRationalFactorization k G a) :
    Function.Surjective (torusPointsHom k D.r) := by
  intro s
  obtain ⟨c,t,he⟩ := hs (maximalInclusion k G b s)
  have hw : lift c t ≫ subgroupProductMap (a.covering ≫ a.derivedInclusion) a.inclusion =
      s ≫ b.inclusion.hom.hom := by
    rw [subgroupProductMap,MonObj.comp_mul,← Category.assoc,← Category.assoc,lift_fst,lift_snd]
    exact he
  exact ⟨D.pb.lift _ _ hw,D.pb.lift_snd _ _ hw⟩

theorem ri_points (u : TorusPoints k a.scTorus) :
    torusPointsHom k D.r (torusPointsHom k D.i u) = 1 := by
  change (u ≫ (CommGroupScheme.groupHom D.i).hom.hom) ≫ (CommGroupScheme.groupHom D.r).hom.hom = _
  rw [Category.assoc]
  change u ≫ (CommGroupScheme.groupHom (D.i ≫ D.r)).hom.hom = _
  rw [D.ri]
  exact MonObj.comp_one u

theorem yi_points (u : TorusPoints k a.scTorus) :
    (D.points (torusPointsHom k D.i u)).left = (scTorusPointsMap k G a u)⁻¹ := by
  change (u ≫ (CommGroupScheme.groupHom D.i).hom.hom) ≫ D.y = _
  rw [Category.assoc,D.yi,GrpObj.comp_inv]
  rfl

theorem ti_points (u : TorusPoints k a.scTorus) :
    (D.points (torusPointsHom k D.i u)).right = scPointsMap k G a u := by
  change (u ≫ (CommGroupScheme.groupHom D.i).hom.hom) ≫ (CommGroupScheme.groupHom D.t).hom.hom = _
  rw [Category.assoc]
  change u ≫ (CommGroupScheme.groupHom (D.i ≫ D.t)).hom.hom = _
  rw [D.ti]
  rfl

/-- Exactness follows from the two pullback squares, with the inverse on
    the simply connected coordinate of the diagonal. -/
theorem exact_points : (torusPointsHom k D.r).toMonoidHom.ker =
    (torusPointsHom k D.i).toMonoidHom.range := by
  ext x
  constructor
  · intro hx
    change torusPointsHom k D.r x = 1 at hx
    have he := D.points_eq x
    rw [hx,map_one] at he
    have hw : derivedPointsMap k G a (D.points x).left⁻¹ = maximalInclusion k G a (D.points x).right := by
      rw [map_inv,eq_inv_of_mul_eq_one_right he]
    obtain ⟨u,hu,ht⟩ := (scTorusPoints_pullback k G a).2 _ _ hw
    refine ⟨u,D.pb.hom_ext ?_ ?_⟩
    · rw [comp_lift,comp_lift]
      have h₁ := D.yi_points u
      rw [hu,inv_inv] at h₁
      exact congrArg₂ lift h₁ ((D.ti_points u).trans ht)
    · exact (D.ri_points u).trans hx.symm
  · rintro ⟨u,rfl⟩
    exact D.ri_points u

variable [T2Space k] [LocallyCompactSpace k] [SecondCountableTopology k]

/-- The projection is an open quotient for the rational-point topologies. -/
theorem open_quotient (hR : IsTorus R.toGrp) (hs : HasRationalFactorization k G a) :
    IsOpenQuotientMap (torusPointsHom k D.r) := by
  let : TopologicalSpace (CommAlgCat.of k k) := inferInstanceAs (TopologicalSpace k)
  let : IsTopologicalRing (CommAlgCat.of k k) := inferInstanceAs (IsTopologicalRing k)
  let : T2Space (CommAlgCat.of k k) := inferInstanceAs (T2Space k)
  let : LocallyCompactSpace (CommAlgCat.of k k) := inferInstanceAs (LocallyCompactSpace k)
  let : SecondCountableTopology (CommAlgCat.of k k) := inferInstanceAs (SecondCountableTopology k)
  have := hR.isConnectedReductive_of_fieldSplitting.smooth
  have := hR.isConnectedReductive_of_fieldSplitting.isAffineHom
  have : IsAffine R.toGrp.X.left := isAffine_of_isAffineHom R.toGrp.X.hom
  have : IsTopologicalGroup (TorusPoints k R) :=
    GroupScheme.affinePointsIsTopologicalGroup R.toGrp (CommAlgCat.of k k)
  have : LocallyCompactSpace (TorusPoints k R) :=
    GroupScheme.affinePointsLocallyCompactSpace R.toGrp (CommAlgCat.of k k)
  have : SecondCountableTopology (TorusPoints k R) :=
    GroupScheme.affinePointsSecondCountableTopology R.toGrp (CommAlgCat.of k k)
  have := b.isMaximal.1.isConnectedReductive_of_fieldSplitting.smooth
  have := b.isMaximal.1.isConnectedReductive_of_fieldSplitting.isAffineHom
  have : IsAffine b.torus.toGrp.X.left := isAffine_of_isAffineHom b.torus.toGrp.X.hom
  have : IsTopologicalGroup (TorusPoints k b.torus) :=
    GroupScheme.affinePointsIsTopologicalGroup b.torus.toGrp (CommAlgCat.of k k)
  have : T2Space (TorusPoints k b.torus) :=
    GroupScheme.affinePointsT2Space b.torus.toGrp (CommAlgCat.of k k)
  have : LocallyCompactSpace (TorusPoints k b.torus) :=
    GroupScheme.affinePointsLocallyCompactSpace b.torus.toGrp (CommAlgCat.of k k)
  have hf := D.surjective hs
  have hc := (torusPointsHom k D.r).continuous
  exact ⟨hf,hc,(torusPointsHom k D.r).toMonoidHom.isOpenMap_of_sigmaCompact hf hc⟩

/-- Assemble the point and lattice maps of the same pullback torus. -/
theorem realizes (hR : IsTorus R.toGrp) (hs : HasRationalFactorization k G a)
    (hG : IsConnectedReductive G)
    (P : TorusPresentation (TorusPoints k a.scTorus)
      (ReductivePoints k a.cover ⋊[torusConjugationPoints k G a A] TorusPoints k a.torus)
      (ReductivePoints k G) (TorusPoints k a.torus))
    (hT : P.torus = SemidirectProduct.rightHom)
    (hi : ∀ u, P.row.inl u = ⟨scTorusPointsMap k G a u, (scPointsMap k G a u)⁻¹⟩)
    (hr : ∀ x, P.row.rightHom x = derivedPointsMap k G a x.left * maximalInclusion k G a x.right)
    (K : Type u) [Field K] [Algebra k K] [IsSepClosure k K] :
    RealizesPreimage.{u,v} k K G hG a b A R D P := by
  intro W _ _ _ q L J V I hni hnr hnt
  obtain ⟨h₀,h₁,h₂⟩ := preimageLattice k K G hG a b A R hR D
  refine ⟨⟨torusPointsHom k D.i,torusPointsHom k D.r,D.points,torusPointsHom k D.t,
    D.open_quotient hR hs,D.exact_points,?_,?_,?_,torusLatticeHom k K D.i,torusLatticeHom k K D.r,
    torusLatticeHom k K D.t,h₀,h₁,h₂,hni,hnr,hnt⟩,rfl,rfl,rfl,fun _ => rfl,rfl,rfl,rfl⟩
  · intro x
    rw [hr]
    exact D.points_eq x
  · intro x
    rw [hT]
    rfl
  · intro u
    rw [hi,map_inv,map_inv,inv_inv]
    exact SemidirectProduct.ext (D.yi_points u) (D.ti_points u)

end GeometricPreimage

/-- The presentation, ordinary diagram and lift, starting from a quasi-split group. -/
theorem geometricLift : GeometricLiftStatement.{u,v,l} := by
  intro k _ _ _ _ _ _ G hG
  obtain ⟨ha,hp⟩ := borelPresentation.{u,v} k G hG
  refine ⟨ha,?_⟩
  intro a ha
  obtain ⟨A,hA,hb⟩ := geometricPreimage k G a
  refine ⟨A,hA,?_⟩
  intro α H
  have hα : IsTorusConjugation k G a α := by
    have := a.isCover.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive.isAffineHom
    obtain ⟨h₁,h₂,h₃⟩ := hA (X := (algSpec (CommRingCat.of k)).obj (.op (CommAlgCat.of k k)))
    refine ⟨?_,h₁,h₂,fun u => MulEquiv.ext (h₃ u)⟩
    let : TopologicalSpace (CommAlgCat.of k k) := inferInstanceAs (TopologicalSpace k)
    let : IsTopologicalRing (CommAlgCat.of k k) := inferInstanceAs (IsTopologicalRing k)
    have := a.isMaximal.1.isConnectedReductive_of_fieldSplitting.isAffineHom
    exact TorusConjugation.continuous_action a.torus.toGrp a.cover (CommAlgCat.of k k) A
  have hs := (rationalFactorization k G a ha).2
  obtain ⟨ht,h₂,hl,P,e,hP,hT,hS,he,hi,hr,_⟩ := hp a ha hs α hα
  refine ⟨hα,ht,h₂,hl,P,e,hP,hT,hS,he,hi,hr,?_⟩
  intro b
  obtain ⟨R,hR,⟨D⟩⟩ := hb b
  refine ⟨R,hR,D,?_⟩
  intro K _ _ _
  exact ⟨D.realizes hR hs hG.isConnectedReductive P hT hi hr K,
    (rationalLift.{u,v,u,l} k K G hG a b).2 H P e hP⟩

end Langlands.Endoscopy.Cover
