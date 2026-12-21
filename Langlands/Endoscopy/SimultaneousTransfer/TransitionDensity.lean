import Langlands.Endoscopy.SimultaneousTransfer.TransitionOrbit
import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryAction
import Langlands.Endoscopy.SimultaneousTransfer.StableCentralizer
import Langlands.GroupScheme.Absolute.StronglyRegularGroupOpen
import Langlands.GroupScheme.Absolute.BorelContaining
import Langlands.GroupScheme.Rational.GeometricPointHom
import Langlands.GroupScheme.Rational.CharacterLatticeProof
import Langlands.AlgebraicGeometry.PointTopology.RationalLocalDensityProof

/-! # Dense regular pairs in a change of auxiliary data -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open scoped PointInstances

namespace TransitionDensity

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G}

local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)

/-- A maximal torus representing the geometric centralizer supplies both
an invariant Borel pair and a torus model of the full fixed group over the base. -/
private theorem regular_of_centralizer (hG : IsConnectedReductive G) (p : rationalPoints G)
    (s : rationalPoints ((bc).obj G))
    (hs : ((bc).mapIso (adjointAt θ p)).hom = (((bc).obj G).innerIso s).hom)
    {T : CommGroupScheme (Spec (CommRingCat.of (AlgebraicClosure F)))}
    (j : T.toGrp ⟶ (bc).obj G) (hj : IsMaximalTorus j)
    (he : SubgroupFunctor.range j = ((bc).obj G).pointCentralizer s) :
    Nonempty (RegularModel θ p) := by
  let H := (bc).obj G
  have hH := hG.baseChange_toAlgebraicClosure
  have : IsAffineHom H.X.hom := hH.isAffineHom
  have : Smooth H.X.hom := hH.smooth
  have hmem : s ∈ (SubgroupFunctor.range j).carrier (Over.mk (𝟙 _)) := by
    rw [he, mem_pointCentralizer]
    change s * (𝟙 _ ≫ s) = (𝟙 _ ≫ s) * s
    rw [Category.id_comp]
  obtain ⟨t, ht⟩ := SubgroupFunctor.mem_range.mp hmem
  obtain ⟨B, i, f, hi, hf⟩ := BorelExistence.exists_isBorelSubgroup_containing j
    ⟨hj.2.1, hj.1.smooth, hj.1.connectedSpace, isSolvableGroupScheme_of_commutative⟩
  have hss : TwistedSemisimple θ p := by
    refine ⟨B, T, i, j, ⟨hi, hj, f, hf⟩, B.innerIso (t ≫ f.hom.hom), GroupScheme.innerIso T.toGrp t,
      ?_, ?_⟩
    · rw [hs, innerIso_hom_comp, Category.assoc, ← Grp.comp_hom_hom, hf, ht]
    · rw [hs, innerIso_hom_comp, ht]
  have : IsAffineHom G.X.hom := hG.isAffineHom
  obtain ⟨Z, iZ, hZ, hclosed⟩ := endomorphismFixedSubgroup_isClosedRepresentable (adjointAt θ p).hom
  have hb : (endomorphismFixedSubgroup ((bc).mapIso (adjointAt θ p)).hom).IsRepresentedBy
      ((bc).map iZ) := by
    rw [Functor.mapIso_hom, FiniteOrderFixed.endomorphismFixedSubgroup_baseChange]
    exact hZ.baseChange _
  have : IsClosedImmersion j.hom.hom.left := hj.2.1
  have hj' : (endomorphismFixedSubgroup ((bc).mapIso (adjointAt θ p)).hom).IsRepresentedBy j := by
    refine ⟨Over.mono_of_mono_left _, ?_⟩
    rw [he, hs]
    refine SubgroupFunctor.ext fun U => Subgroup.ext fun x => ?_
    rw [mem_pointCentralizer, mem_endomorphismFixedSubgroup, comp_innerIso_hom,
      mul_inv_eq_iff_eq_mul]
    exact eq_comm
  have htor : IsTorus Z := IsTorus.of_baseChange (K := AlgebraicClosure F)
    (IsTorus.of_iso (hb.isoOfIsRepresentedBy hj') hj.1)
  have : Smooth Z.X.hom := htor.smooth
  have : IsAffineHom Z.X.hom := hclosed.isAffineHom
  have : ConnectedSpace Z.X.left := htor.connectedSpace
  have : IsOpenImmersion ((Iso.refl Z).hom).hom.hom.left :=
    inferInstanceAs (IsOpenImmersion (𝟙 Z.X.left))
  have : IsClosedImmersion ((Iso.refl Z).hom).hom.hom.left :=
    inferInstanceAs (IsClosedImmersion (𝟙 Z.X.left))
  let e := IdentityComponent.isoOfIsOpenImmersion Z (Iso.refl Z).hom
  exact ⟨{ semisimple := hss, Z := Z, i := iZ, represents := hZ, commutative := htor.isCommMonObj,
           torus := IsTorus.of_iso e.symm htor }⟩

/-- Translate the ordinary strongly regular open by the geometric twist.
Projecting the resulting open controls all rational sections in its image. -/
private theorem regular_open (hG : IsConnectedReductive G) (hθ : GeometricallyInner θ) :
    ∃ U : Set G.X.left, IsOpen U ∧ U.Nonempty ∧
      ∀ p : rationalPoints G, p.left (IsLocalRing.closedPoint F) ∈ U →
        Nonempty (RegularModel θ p) := by
  let K := AlgebraicClosure F
  let H := (bc).obj G
  let π := pullback.fst G.X.hom (toAlgebraicClosure F)
  obtain ⟨t, ht⟩ := hθ
  obtain ⟨U, ho, hn, hr⟩ := stronglyRegularGroupOpen K H hG.baseChange_toAlgebraicClosure
  let r := GrpObj.mulRight (A := H.X) t
  let W := r.hom.left ⁻¹' U
  have hw : IsOpen W := ho.preimage r.hom.left.continuous
  have hnw : W.Nonempty := by
    obtain ⟨x, hx⟩ := hn
    refine ⟨r.inv.left x, ?_⟩
    change r.hom.left (r.inv.left x) ∈ U
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, r.inv_hom_id, Over.id_left]
    exact hx
  refine ⟨π '' W, π.isOpenMap _ hw, hnw.image π, fun p hp => ?_⟩
  obtain ⟨y, hy, hpy⟩ := hp
  let p' : rationalPoints H := geometricRationalPoint (K := K) G.X p
  have hyr : y ∈ Set.range p'.left := by
    change y ∈ Set.range (geometricRationalPoint (K := K) G.X p).left
    rw [range_geometricRationalPoint]
    exact ⟨_, hpy.symm⟩
  obtain ⟨z, hz⟩ := hyr
  have hs : Set.range (p' * t).left ⊆ U := by
    have hmul : p' ≫ r.hom = p' * t := by
      simp only [r, GrpObj.mulRight, Hom.mul_def, comp_lift_assoc, Category.comp_id,
        comp_toUnit_assoc]
      rfl
    rw [← hmul]
    rintro _ ⟨a, rfl⟩
    have az : a = z := @Subsingleton.elim (PrimeSpectrum K) inferInstance _ _
    rw [Over.comp_left, Scheme.Hom.comp_apply, az, hz]
    exact hy
  obtain ⟨T, j, hj, he⟩ := hr (p' * t) hs
  refine regular_of_centralizer hG p (p' * t) ?_ j hj he
  have hp' : baseChangeBasePoint (toAlgebraicClosure F) G p = p' :=
    geometricRationalPointHom_apply (K := K) G p
  rw [Functor.mapIso_hom, adjointAt, Iso.trans_hom, Functor.map_comp, baseChange_innerIso_hom,
    hp', ← Functor.mapIso_hom, ht, innerIso_mul_hom]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffine G.X.left]

/-- The rational strongly regular locus contains an analytically dense open set. -/
theorem dense_regular (hG : IsConnectedReductive G) (hθ : GeometricallyInner θ) :
    Dense (interior {p : rationalPoints G | Nonempty (RegularModel θ p)}) := by
  have : Smooth G.X.hom := hG.smooth
  have : ConnectedSpace G.X.left := hG.connectedSpace
  have : IsLocallyNoetherian G.X.left := LocallyOfFiniteType.isLocallyNoetherian G.X.hom
  have : IsIntegral G.X.left := CharacterLatticeProof.isIntegral_of_smooth F G.X.hom
  obtain ⟨U, ho, hn, hr⟩ := regular_open hG hθ
  obtain ⟨hc, hd⟩ := rationalLocalDensity F G.X
  refine Dense.mono (interior_maximal (fun p hp => hr p hp) (ho.preimage hc)) ?_
  rw [dense_iff_inter_open]
  intro V hv hne
  obtain ⟨_, hx, p, hp, rfl⟩ := dense_iff_inter_open.mp (hd V hv hne) U ho hn
  exact ⟨p, hp, hx⟩

/-- Restrict one projection of a fibre product to points admitting a partner.
The three loci need only contain dense open sets. -/
private theorem dense_partners {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {P : X → Prop} {Q : Y → Prop} {R : Z → Prop}
    (hp : Dense (interior {x | P x})) (hq : Dense (interior {y | Q y}))
    (hr : Dense (interior {z | R z}))
    {f : X → Z} {g : Y → Z} (cf : Continuous f) (of' : IsOpenMap f)
    (cg : Continuous g) (og : IsOpenMap g) (sg : Function.Surjective g)
    {S : Set (Subtype P)} (h : ∀ x : Subtype P, ∀ y : Subtype Q,
      f x.val = g y.val → R (f x.val) → x ∈ S) : Dense (interior S) := by
  let W := interior {z | R z} ∩ g '' interior {y | Q y}
  have ow : IsOpen W := isOpen_interior.inter (og _ isOpen_interior)
  have dw : Dense W := hr.inter_of_isOpen_left (sg.denseRange.dense_image cg hq) isOpen_interior
  have hsub : (fun x : Subtype P => f x.val) ⁻¹' W ⊆ S := by
    rintro x ⟨hx, y, hy, he⟩
    exact h x ⟨y, interior_subset hy⟩ he.symm (interior_subset hx)
  refine Dense.mono (interior_maximal hsub (ow.preimage (cf.comp continuous_subtype_val))) ?_
  have ind : Topology.IsInducing (Subtype.val : Subtype P → X) := ⟨rfl⟩
  apply ind.dense_iff.mpr
  intro x
  refine closure_mono ?_ ((hp.inter_of_isOpen_left (dw.preimage of') isOpen_interior) x.val)
  rintro a ⟨ha, haw⟩
  exact ⟨⟨a, interior_subset ha⟩, haw, rfl⟩

end TransitionDensity

open TransitionDensity in
/-- Both projections of the paired regular locus have dense interior. -/
theorem transitionDensity : TransitionDensityStatement.{u} := by
  intro F _ _ _ _ _ H J K V _ _ _ _ θ φ σ ψ E B I
  have hH := E.downstairs.isConnectedReductive
  have hK := B.downstairs.isConnectedReductive
  have : IsAffineHom H.X.hom := hH.isAffineHom
  have : IsAffineHom K.X.hom := hK.isAffineHom
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  have : IsAffine K.X.left := isAffine_of_isAffineHom K.X.hom
  have : Smooth H.X.hom := hH.smooth
  have : Smooth K.X.hom := hK.smooth
  have dH := dense_regular hH E.innerDown
  have dJ := dense_regular E.upstairs.isConnectedReductive E.innerUp
  have dV := dense_regular B.upstairs.isConnectedReductive B.innerUp
  let e := I.points.toHomeomorph.trans (Homeomorph.mulRight I.offset)
  let g := e.symm ∘ B.project
  have cg : Continuous g := e.symm.continuous.comp B.continuous_project
  have og : IsOpenMap g := e.symm.isOpenMap.comp B.isOpenMap_project
  have sg : Function.Surjective g := e.symm.surjective.comp B.project_surjective
  constructor
  · refine dense_partners dJ dV dH E.continuous_project E.isOpenMap_project cg og sg ?_
    intro p q he hr
    exact ⟨q, e.eq_symm_apply.mp he, hr⟩
  · refine dense_partners dV dJ dH cg og E.continuous_project E.isOpenMap_project
      E.project_surjective ?_
    intro q p he hr
    exact ⟨p, e.eq_symm_apply.mp he.symm, he ▸ hr⟩

end Langlands.Endoscopy.SimultaneousTransfer
