import Langlands.Endoscopy.SimultaneousTransfer.NormDensity
import Langlands.Endoscopy.SimultaneousTransfer.NormClass

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits CategoryTheory.CartesianMonoidalCategory
open CategoryTheory.MonoidalCategory AlgebraicGeometry Topology TopologicalSpace
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open scoped PointInstances
open private exists_point_lift_in_open from Langlands.GroupScheme.Absolute.StronglyRegularGroupOpen
open private conj_at_origin from Langlands.Endoscopy.SimultaneousTransfer.NormClass

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace NormChart
variable {K : Type u} [Field K] {G H : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {θ : H ≅ H}
  (N : NormChart α θ)

/-- Generic strong regularity in the pinned source torus, before taking norms. -/
def RegularTorus : Prop :=
  ∃ U : Set N.P.torus.X.left, IsOpen U ∧ U.Nonempty ∧
    ∀ t : rationalPoints N.P.torus.toGrp, Set.range t.left ⊆ U →
      Nonempty (RegularModel α (N.sourceT t * N.e))

variable [IsAlgClosed K]

private theorem open_lifts {X : Over (Spec (CommRingCat.of K))}
    {Y : GroupScheme (Spec (CommRingCat.of K))} (f : X ⟶ Y.X)
    [LocallyOfFinitePresentation f.left] [IsNoetherian X.left] [IsNoetherian Y.X.left]
    [Nonempty Y.X.left] (hf : DenseRange f.left)
    {U : Set X.left} (ho : IsOpen U) (hd : Dense U) :
    ∃ V : Set Y.X.left, IsOpen V ∧ V.Nonempty ∧
      ∀ y : rationalPoints Y, Set.range y.left ⊆ V →
        ∃ x : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ X, x ≫ f = y ∧ Set.range x.left ⊆ U := by
  have hc : IsConstructible (f.left '' U) :=
    f.left.isConstructible_image ((NoetherianSpace.isCompact U).isConstructible ho)
  obtain ⟨V, hv, hn, hs⟩ := ClosedOrbit.exists_isOpen_subset_of_dense hc
    (hf.dense_image f.left.continuous hd)
  refine ⟨V, hv, hn, fun y hy => ?_⟩
  obtain ⟨z, hz, hzu⟩ := exists_point_lift_in_open f.left U ho y.left
    (hs (hy ⟨IsLocalRing.closedPoint K, rfl⟩))
  have hb : z ≫ X.hom = 𝟙 _ := by
    rw [← Over.w f, ← Category.assoc, hz, Over.w y]
    rfl
  exact ⟨Over.homMk z hb, Over.OverMorphism.ext hz, hzu⟩

private theorem norm_open (hr : N.RegularTorus) :
    ∃ V : Set N.Q.torus.X.left, IsOpen V ∧ V.Nonempty ∧
      ∀ s : rationalPoints N.Q.torus.toGrp, Set.range s.left ⊆ V →
        ∃ t, N.ξPoints t = s ∧ Nonempty (RegularModel α (N.sourceT t * N.e)) := by
  let S := N.P.torus
  let T := N.Q.torus
  have hs := N.P.isMaximalTorus
  have ht := N.Q.isMaximalTorus
  let : Smooth S.X.hom := hs.1.smooth
  let : IsIntegral S.X.left := hs.1.isIntegral
  let : IsAffine S.X.left := isAffine_of_isAffineHom S.X.hom
  let : IsLocallyNoetherian S.X.left := LocallyOfFiniteType.isLocallyNoetherian S.X.hom
  let : IsNoetherian S.X.left := AlgebraicGeometry.IsNoetherian.mk
  let : Smooth T.X.hom := ht.1.smooth
  let : IsIntegral T.X.left := ht.1.isIntegral
  let : IsAffineHom T.X.hom := ht.2.1.isAffineHom
  let : IsAffine T.X.left := isAffine_of_isAffineHom T.X.hom
  let : IsLocallyNoetherian T.X.left := LocallyOfFiniteType.isLocallyNoetherian T.X.hom
  let : IsNoetherian T.X.left := AlgebraicGeometry.IsNoetherian.mk
  let f : S.X ⟶ T.X := (CommGroupScheme.groupHom N.ξ).hom.hom
  have : LocallyOfFinitePresentation f.left :=
    Langlands.AlgebraicGeometry.TangentSmoothness.locallyOfFinitePresentation_of_comp_eq
      f.left (Over.w f)
  have : JacobsonSpace T.X.left := LocallyOfFiniteType.jacobsonSpace T.X.hom
  have hf : DenseRange f.left := by
    apply dense_iff_inter_open.mpr
    intro W hw hn
    obtain ⟨c, hc, hcl⟩ := nonempty_inter_closedPoints hn hw.isLocallyClosed
    let y : rationalPoints T.toGrp :=
      Over.homMk (pointOfClosedPoint T.X.hom c hcl) (pointOfClosedPoint_comp T.X.hom c hcl)
    obtain ⟨x, hx⟩ := N.onto y
    change x ≫ f = y at hx
    refine ⟨c, hc, x.left (IsLocalRing.closedPoint K), ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, hx]
    exact pointOfClosedPoint_apply _ _ _ _
  obtain ⟨U, ho, hn, hu⟩ := hr
  obtain ⟨V, hv, hne, hl⟩ := open_lifts (Y := T.toGrp) f hf ho (ho.dense hn)
  refine ⟨V, hv, hne, fun s h => ?_⟩
  obtain ⟨x, hx, hxU⟩ := hl s h
  exact ⟨x, hx, hu x hxU⟩

/-- The conjugates of the norm image, translated by the endoscopic origin,
contain all geometric points of a nonempty open. -/
theorem strong_open (hr : N.RegularTorus) :
    ∃ V : Set H.X.left, IsOpen V ∧ V.Nonempty ∧
      ∀ y : rationalPoints H, Set.range y.left ⊆ V → N.Strong y := by
  obtain ⟨U, ho, hn, hu⟩ := N.norm_open hr
  have hH := N.Q.isConnectedReductive
  let : Smooth H.X.hom := hH.smooth
  let : ConnectedSpace H.X.left := hH.connectedSpace
  let : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  let : IsLocallyNoetherian H.X.left := LocallyOfFiniteType.isLocallyNoetherian H.X.hom
  let : IsNoetherian H.X.left := AlgebraicGeometry.IsNoetherian.mk
  let T := N.Q.torus
  let j := N.Q.inclusion
  have hj := N.Q.isMaximalTorus
  let : Smooth T.X.hom := hj.1.smooth
  let : IsIntegral T.X.left := hj.1.isIntegral
  let : IsAffineHom T.X.hom := hj.2.1.isAffineHom
  let : IsAffine T.X.left := isAffine_of_isAffineHom T.X.hom
  let Z := H.X ⊗ T.X
  let s := snd H.X T.X
  let con := BorelPointContainment.conjugation j
  have : Smooth s.left := inferInstanceAs (Smooth (pullback.snd H.X.hom T.X.hom))
  have : Smooth Z.hom := smooth_tensor H.X T.X inferInstance inferInstance
  let : IsAffine Z.left := inferInstanceAs (IsAffine (pullback H.X.hom T.X.hom))
  let : IsLocallyNoetherian Z.left := LocallyOfFiniteType.isLocallyNoetherian Z.hom
  let : IsNoetherian Z.left := AlgebraicGeometry.IsNoetherian.mk
  have : LocallyOfFinitePresentation con.left :=
    Langlands.AlgebraicGeometry.TangentSmoothness.locallyOfFinitePresentation_of_comp_eq
      con.left (Over.w con)
  obtain ⟨A, -, hAd, hAcon⟩ := CartanConjugacyDensity.exists_isOpen_dense_subset_range_conjugation
    (hj.isCartanSubgroup_of_centralizerStatement maximalTorusCentralizer hH)
  have dc : DenseRange con.left := hAd.mono hAcon
  obtain ⟨W, hw, hne, hl⟩ := open_lifts (Y := H) con dc (ho.preimage s.left.continuous)
    ((ho.dense hn).preimage s.left.isOpenMap)
  let r := GrpObj.mulRight (A := H.X) N.e'
  have hn' : (r.inv.left ⁻¹' W).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    refine ⟨r.hom.left x, ?_⟩
    change r.inv.left (r.hom.left x) ∈ W
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, r.hom_inv_id, Over.id_left]
    exact hx
  refine ⟨_, hw.preimage r.inv.left.continuous, hn', fun y hy => ?_⟩
  obtain ⟨p, hp, hpU⟩ := hl (y ≫ r.inv) (by
    rintro _ ⟨a, rfl⟩
    exact hy ⟨a, rfl⟩)
  let g : rationalPoints H := p ≫ fst H.X T.X
  let t : rationalPoints T.toGrp := p ≫ s
  have ht : Set.range t.left ⊆ U := by
    rintro _ ⟨a, rfl⟩
    exact hpU ⟨a, rfl⟩
  obtain ⟨x, hxt, hx⟩ := hu t ht
  refine ⟨_, ⟨x, 1, g⁻¹, TwistedSpace.conj_one _ _, ?_⟩, hx⟩
  rw [hxt, conj_at_origin, N.central, Iso.refl_hom, rationalPoints.map_apply (𝟙 H),
    Grp.id_hom_hom, Category.comp_id, inv_inv]
  have he : p ≫ con = g * N.targetT t * g⁻¹ := by
    simp only [con, BorelPointContainment.conjugation, MonObj.comp_mul, GrpObj.comp_inv,
      ← Category.assoc]
    rfl
  rw [← he, hp]
  have hmul (b : rationalPoints H) : b * N.e' = b ≫ r.hom := by
    simp only [r, GrpObj.mulRight, Hom.mul_def, comp_lift_assoc, Category.comp_id,
      comp_toUnit_assoc]
    rfl
  rw [hmul, Category.assoc, r.inv_hom_id, Category.comp_id]

end NormChart

namespace NormData
variable {F : Type u} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {θ : H ≅ H}
  (N : NormData α θ)

/-- The image under the field extension projection controls the strong
locus on rational points, since the fibre over a rational point is a singleton. -/
theorem strong_open (hr : N.chart.RegularTorus) :
    ∃ V : Set H.X.left, IsOpen V ∧ V.Nonempty ∧
      ∀ p : rationalPoints H, p.left (IsLocalRing.closedPoint F) ∈ V → N.Strong p := by
  let K := AlgebraicClosure F
  let B := (GroupScheme.baseChange (toAlgebraicClosure F)).obj H
  let π := pullback.fst H.X.hom (toAlgebraicClosure F)
  obtain ⟨U, ho, hn, hu⟩ := N.chart.strong_open hr
  refine ⟨π '' U, π.isOpenMap _ ho, hn.image π, fun p hp => ?_⟩
  obtain ⟨y, hy, hpy⟩ := hp
  let p' : rationalPoints B := geometricRationalPoint (K := K) H.X p
  have hyr : y ∈ Set.range p'.left := by
    change y ∈ Set.range (geometricRationalPoint (K := K) H.X p).left
    rw [range_geometricRationalPoint]
    exact ⟨_, hpy.symm⟩
  obtain ⟨z, hz⟩ := hyr
  have hp' : baseChangeBasePoint (toAlgebraicClosure F) H p = p' :=
    geometricRationalPointHom_apply (K := K) H p
  rw [Strong, hp']
  apply hu p'
  rintro _ ⟨a, rfl⟩
  have az : a = z := @Subsingleton.elim (PrimeSpectrum K) inferInstance _ _
  rwa [az, hz]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]

/-- The open norm image meets every analytic open set of rational points. -/
theorem dense_of_regularTorus (hH : IsConnectedReductive H) (hr : N.chart.RegularTorus) :
    Dense (interior N.strongLocus) := by
  have : Smooth H.X.hom := hH.smooth
  have : ConnectedSpace H.X.left := hH.connectedSpace
  have : IsLocallyNoetherian H.X.left := LocallyOfFiniteType.isLocallyNoetherian H.X.hom
  have : IsIntegral H.X.left := CharacterLatticeProof.isIntegral_of_smooth F H.X.hom
  obtain ⟨U, ho, hn, hu⟩ := N.strong_open hr
  obtain ⟨hc, hd⟩ := rationalLocalDensity F H.X
  refine Dense.mono (interior_maximal (fun p hp => hu p hp) (ho.preimage hc)) ?_
  rw [dense_iff_inter_open]
  intro V hv hne
  obtain ⟨_, hx, p, hp, rfl⟩ := dense_iff_inter_open.mp (hd V hv hne) U ho hn
  exact ⟨p, hp, hx⟩

end NormData

end Langlands.Endoscopy.SimultaneousTransfer
