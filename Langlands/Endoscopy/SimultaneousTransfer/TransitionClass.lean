import Langlands.Endoscopy.SimultaneousTransfer.Transition
import Langlands.Endoscopy.SimultaneousTransfer.StableRepresentatives
import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryAction
import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryProjectionFixes
import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryProjectionSemisimple
import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryProjectionTorus
import Langlands.GroupScheme.HomImage
import Langlands.GroupScheme.Torus.CentralSurjectionMaximalImage
import Langlands.GroupScheme.Torus.SplitOfDomination
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Torus.InducedQuotientPointSurjectivityProof
import Langlands.GroupScheme.Rational.ScalarExtensionNaturality
import Langlands.AlgebraicGeometry.SurjectiveReducedEpi

/-!
# Pairing stable transversals under a change of auxiliary data

Proof of `TransitionClassStatement` (Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, I.4.11(i)). The key lemma `Auxiliary.fixes_of_project_fixes` compares
stabilizers over an algebraic closure upstairs and downstairs at a regular point. It is proved
with group schemes only: a stable maximal torus upstairs maps onto a maximal torus downstairs,
and the centralizer of that torus is the torus. Rational partners are then produced by Galois
descent.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section Generic

/-- A homomorphism intertwining two automorphisms intertwines the twisted conjugations
of rational points. -/
theorem map_conj_of_comm {k : Type u} [Field k] {G G' : GroupScheme (Spec (CommRingCat.of k))}
    {α : G ≅ G} {α' : G' ≅ G'} (f : G ⟶ G') (h : α.hom ≫ f = f ≫ α'.hom)
    (g x : rationalPoints G) :
    rationalPoints.map f ((rationalTwist α).conj g x) =
      (rationalTwist α').conj (rationalPoints.map f g) (rationalPoints.map f x) := by
  change rationalPoints.map f (g⁻¹ * x * rationalPoints.map α.hom g) =
    (rationalPoints.map f g)⁻¹ * rationalPoints.map f x *
      rationalPoints.map α'.hom (rationalPoints.map f g)
  rw [map_mul, map_mul, map_inv]
  congr 1
  change (g ≫ α.hom.hom.hom) ≫ f.hom.hom = (g ≫ f.hom.hom) ≫ α'.hom.hom.hom
  have h' := congrArg (fun m : G ⟶ G' => g ≫ m.hom.hom) h
  simpa only [Grp.comp_hom_hom, Category.assoc] using h'

theorem map_hom_map_inv {k : Type u} [Field k] {G G' : GroupScheme (Spec (CommRingCat.of k))}
    (e : G ≅ G') (x : rationalPoints G') :
    rationalPoints.map e.hom (rationalPoints.map e.inv x) = x := by
  rw [rationalPoints.map_apply, rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom,
    e.inv_hom_id]
  exact Category.comp_id x

theorem map_inv_map_hom {k : Type u} [Field k] {G G' : GroupScheme (Spec (CommRingCat.of k))}
    (e : G ≅ G') (x : rationalPoints G) :
    rationalPoints.map e.inv (rationalPoints.map e.hom x) = x :=
  map_hom_map_inv e.symm x

/-- Homomorphisms of group schemes agreeing after an epimorphic homomorphism agree. -/
theorem grp_hom_cancel_epi {S : Scheme.{u}} {A D G : GroupScheme S} (r : A ⟶ D)
    [Epi r.hom.hom] {f g : D ⟶ G} (h : r ≫ f = r ≫ g) : f = g := by
  have h2 : f.hom.hom = g.hom.hom := by
    rw [← cancel_epi r.hom.hom, ← Grp.comp_hom_hom, ← Grp.comp_hom_hom, h]
  apply hom_ext_points
  intro U x
  rw [h2]

/-- Fixed subgroups correspond under an isomorphism intertwining the endomorphisms. -/
theorem fixed_comap_inv {S : Scheme.{u}} {G G' : GroupScheme S} (e : G ≅ G') (f : G ⟶ G)
    (g : G' ⟶ G') (h : e.inv ≫ f = g ≫ e.inv) :
    SubgroupFunctor.comap e.inv (endomorphismFixedSubgroup f) = endomorphismFixedSubgroup g := by
  refine SubgroupFunctor.ext fun U => Subgroup.ext fun x => ?_
  have : IsIso e.inv.hom.hom := (Grp.forget _).map_isIso e.inv
  rw [SubgroupFunctor.mem_comap, mem_endomorphismFixedSubgroup, mem_endomorphismFixedSubgroup,
    Category.assoc, ← Grp.comp_hom_hom, h, Grp.comp_hom_hom, ← Category.assoc, cancel_mono]

end Generic

namespace ChartIso

variable {F : Type u} [Field F] {H K : GroupScheme (Spec (CommRingCat.of F))}
  {θ : H ≅ H} {σ : K ≅ K} (I : ChartIso θ σ)

local notation "β" => baseMap F (AlgebraicClosure F)
local notation "ext" => rationalExtend F (AlgebraicClosure F)

theorem map_adjoint (g : rationalPoints H) :
    rationalPoints.map I.group.hom (rationalPoints.map θ.hom g) =
      I.offset * rationalPoints.map σ.hom (rationalPoints.map I.group.hom g) * I.offset⁻¹ := by
  change (g ≫ θ.hom.hom.hom) ≫ I.group.hom.hom.hom = _
  rw [Category.assoc, ← Grp.comp_hom_hom, I.transports, adjointAt, Iso.trans_hom,
    Grp.comp_hom_hom, Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc,
    comp_innerIso_hom, constantPoint_self]
  rfl

/-- The chart identification intertwines the twisted conjugations. -/
theorem map_conj (g x : rationalPoints H) :
    I.map ((rationalTwist θ).conj g x) =
      (rationalTwist σ).conj (rationalPoints.map I.group.hom g) (I.map x) := by
  change rationalPoints.map I.group.hom (g⁻¹ * x * rationalPoints.map θ.hom g) * I.offset =
    (rationalPoints.map I.group.hom g)⁻¹ * (rationalPoints.map I.group.hom x * I.offset) *
      rationalPoints.map σ.hom (rationalPoints.map I.group.hom g)
  rw [map_mul, map_mul, map_inv, I.map_adjoint]
  group

theorem map_injective : Function.Injective I.map := by
  intro x y h
  have h' : rationalPoints.map I.group.hom x = rationalPoints.map I.group.hom y :=
    mul_right_cancel h
  rw [← map_inv_map_hom I.group x, h', map_inv_map_hom]

/-- The group isomorphism carries the twisted adjoint action at a point to the one at its
image. -/
theorem adjointAt_comp (P : rationalPoints H) :
    (adjointAt θ P).hom ≫ I.group.hom = I.group.hom ≫ (adjointAt σ (I.map P)).hom := by
  rw [adjointAt, adjointAt, Iso.trans_hom, Iso.trans_hom, Category.assoc, innerIso_hom_comp,
    ← Category.assoc, I.transports, adjointAt, Iso.trans_hom, Category.assoc, Category.assoc,
    ← innerIso_mul_hom]
  rfl

/-- Transport of a model of the fixed subgroup of the twisted adjoint action. -/
theorem represents {Z : GroupScheme (Spec (CommRingCat.of F))} {i : Z ⟶ H}
    (P : rationalPoints H)
    (hi : (endomorphismFixedSubgroup (adjointAt θ P).hom).IsRepresentedBy i) :
    (endomorphismFixedSubgroup (adjointAt σ (I.map P)).hom).IsRepresentedBy
      (i ≫ I.group.hom) := by
  have h := hi.comp_iso I.group
  rwa [fixed_comap_inv I.group _ _ (by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← I.adjointAt_comp, Category.assoc, Iso.hom_inv_id,
      Category.comp_id])] at h

/-- The chart identification after extension of scalars to an algebraic closure. -/
def baseChange :
    ChartIso ((GroupScheme.baseChange β).mapIso θ) ((GroupScheme.baseChange β).mapIso σ) where
  group := (GroupScheme.baseChange β).mapIso I.group
  offset := ext K I.offset
  transports := by
    simp only [Functor.mapIso_hom]
    rw [← Functor.map_comp, I.transports, Functor.map_comp, adjointAt, adjointAt, Iso.trans_hom,
      Iso.trans_hom, Functor.map_comp, baseChange_innerIso_hom,
      rationalExtend_eq_baseChangeBasePoint]
    rfl

theorem baseChange_map_ext (x : rationalPoints H) :
    I.baseChange.map (ext H x) = ext K (I.map x) := by
  change rationalPoints.map ((GroupScheme.baseChange β).map I.group.hom) (ext H x) *
      ext K I.offset = ext K (rationalPoints.map I.group.hom x * I.offset)
  rw [map_mul, GaloisPointComparison.rationalExtend_map]

end ChartIso

section Points

variable {F : Type u} [Field F] {H J : GroupScheme (Spec (CommRingCat.of F))}
  {θ : H ≅ H} {φ : J ≅ J}

local notation "Fb" => AlgebraicClosure F
local notation "β" => baseMap F (AlgebraicClosure F)
local notation "BC" => CategoryTheory.Functor.map (GroupScheme.baseChange β)
local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)
local notation "ext" => rationalExtend F (AlgebraicClosure F)
local notation "gal" => rationalConjugate F (AlgebraicClosure F)
local notation "tw" => StableRepresentatives.twistK

theorem map_gal {G G' : GroupScheme (Spec (CommRingCat.of F))} (f : G ⟶ G')
    (τ : Fb ≃ₐ[F] Fb) (x : rationalPoints (baseChanged F Fb G)) :
    rationalPoints.map (BC f) (gal G τ x) = gal G' τ (rationalPoints.map (BC f) x) := by
  rw [rationalPoints.map_apply, rationalPoints.map_apply, rationalConjugate_naturality]

/-- A geometric conjugate of an extended rational point is Galois fixed as soon as the
coboundary of the conjugator stabilizes the point. -/
theorem gal_fix_of {p : rationalPoints J} {x : rationalPoints (baseChanged F Fb J)}
    (τ : Fb ≃ₐ[F] Fb) (h : (tw φ).conj (x * (gal J τ x)⁻¹) (ext J p) = ext J p) :
    gal J τ ((tw φ).conj x (ext J p)) = (tw φ).conj x (ext J p) := by
  rw [StableRepresentatives.gal_conj, rationalConjugate_rationalExtend]
  rw [TwistedSpace.conj_mul] at h
  conv_lhs => rw [← h]
  rw [← TwistedSpace.conj_mul, inv_mul_cancel, twistedSpace_conj_one]

/-- Geometric conjugacy is preserved by rational twisted conjugation. -/
theorem geometricConjugate_conj {p a : rationalPoints J} (ha : geometricConjugate φ p a)
    (x : rationalPoints J) : geometricConjugate φ p ((rationalTwist φ).conj x a) := by
  obtain ⟨y, hy⟩ := (StableRepresentatives.geometricConjugate_iff φ p a).mp ha
  refine (StableRepresentatives.geometricConjugate_iff φ p _).mpr ⟨y * ext J x, ?_⟩
  rw [TwistedSpace.conj_mul, hy, StableRepresentatives.conj_ext]

namespace Auxiliary

variable (E : Auxiliary θ φ)

/-- The projection over the algebraic closure intertwines the twisted conjugations. -/
theorem projBar_conj (v : rationalPoints (baseChanged F Fb J)) (p : rationalPoints J) :
    rationalPoints.map (BC E.π) ((tw φ).conj v (ext J p)) =
      (tw θ).conj (rationalPoints.map (BC E.π) v) (ext H (E.project p)) := by
  rw [map_conj_of_comm (BC E.π) ?_, ← GaloisPointComparison.rationalExtend_map F Fb E.π p]
  simp only [Functor.mapIso_hom, ← Functor.map_comp, E.intertwines]

/-- The projection is surjective on points over the algebraic closure. -/
theorem projectBar_surjective : Function.Surjective (rationalPoints.map (BC E.π)) := by
  intro y
  obtain ⟨x, hx⟩ := inducedTorusQuotientPointSurjectivity F Fb E.C J H E.i E.π E.induced
    E.closed E.central E.upstairs.isConnectedReductive E.downstairs.isConnectedReductive
    E.quotient (baseChangeCoeffEquiv F Fb H y)
  refine ⟨(baseChangeCoeffEquiv F Fb J).symm x, ?_⟩
  apply (baseChangeCoeffEquiv F Fb H).injective
  rw [baseChangeCoeffEquiv_map, MulEquiv.apply_symm_apply, hx]

/-- Key lemma.  Let `q` be twisted semisimple upstairs and suppose the fixed group of the
twisted adjoint action at the projected point has a commutative model.  Then a point over
the algebraic closure fixes the extension of `q` as soon as its projection fixes the
extension of the projected point. -/
theorem fixes_of_project_fixes (q : rationalPoints J) (hq : TwistedSemisimple φ q)
    {Z : GroupScheme (Spec (CommRingCat.of F))} [IsCommMonObj Z.X] (i : Z ⟶ H)
    (hi : (endomorphismFixedSubgroup (adjointAt θ (E.project q)).hom).IsRepresentedBy i)
    (w : rationalPoints (baseChanged F Fb J))
    (hw : (tw θ).conj (rationalPoints.map (BC E.π) w) (ext H (E.project q)) =
      ext H (E.project q)) :
    (tw φ).conj w (ext J q) = ext J q := by
  have hJ := E.upstairs.isConnectedReductive
  have hH := E.downstairs.isConnectedReductive
  have hJ' := hJ.baseChange_toAlgebraicClosure
  have hH' := hH.baseChange_toAlgebraicClosure
  rw [StableRepresentatives.conj_eq_self_iff] at hw ⊢
  -- the projected point lies in the image of the commutative model
  obtain ⟨z, hz⟩ := StableRepresentatives.mem_range_of_fixed hi _ hw
  -- the twisted adjoint action upstairs is inner over the closure
  obtain ⟨t, ht⟩ := E.innerUp
  have ha : (bc).map (adjointAt φ q).hom =
      (((bc).obj J).innerIso (baseChangeBasePoint (toAlgebraicClosure F) J q * t)).hom := by
    rw [adjointAt, Iso.trans_hom, Functor.map_comp, baseChange_innerIso_hom,
      ← Functor.mapIso_hom, ht, ← innerIso_mul_hom]
  obtain ⟨Bo, T, ib, j, hij, e, d, he, hd⟩ := hq
  rw [Functor.mapIso_hom, ha] at he hd
  obtain ⟨t₀, hs⟩ := mem_torus_of_preserves_borelPair hJ' hij _ e d he hd
  have hjA : j ≫ (bc).map (adjointAt φ q).hom = j := by
    rw [ha, hs]
    apply hom_ext_points
    intro U x
    rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, ← constantPoint_comp,
      ← GrpObj.inv_comp, ← MonObj.mul_comp, ← MonObj.mul_comp, (Commute.all _ x).eq,
      mul_inv_cancel_right]
  -- the image of the torus is a maximal torus downstairs
  obtain ⟨-, hj, -, -⟩ := hij
  have hπ : IsCentral (kernelι E.π) := by
    rw [isCentral_iff_range_le_center, E.quotient.2.2.2]
    exact (isCentral_iff_range_le_center E.i).mp E.central
  have hqc : IsCentral (kernelι ((bc).map E.π)) := by
    have hc := (hπ.baseChange (toAlgebraicClosure F)).comp
      (kernelBaseChangeIso (toAlgebraicClosure F) E.π).inv
    simpa only [kernelBaseChangeIso_inv_ι] using hc
  let : Flat ((bc).map E.π).hom.hom.left :=
    MorphismProperty.overPullbackMap (P := @Flat) (toAlgebraicClosure F) E.π.hom.hom E.quotient.1
  let : Surjective ((bc).map E.π).hom.hom.left :=
    MorphismProperty.overPullbackMap (P := @Surjective) (toAlgebraicClosure F) E.π.hom.hom
      E.quotient.2.1
  let : LocallyOfFinitePresentation ((bc).map E.π).hom.hom.left :=
    MorphismProperty.overPullbackMap (P := @LocallyOfFinitePresentation)
      (toAlgebraicClosure F) E.π.hom.hom E.quotient.2.2.1
  let : Smooth ((bc).obj J).X.hom := hJ'.smooth
  let : IsAffineHom ((bc).obj J).X.hom := hJ'.isAffineHom
  let : Smooth T.X.hom := hj.1.smooth
  let : IsAffineHom T.X.hom := hj.2.1.isAffineHom
  let : ConnectedSpace T.X.left := hj.1.connectedSpace
  let : Smooth ((bc).obj H).X.hom := hH'.smooth
  let : IsAffineHom ((bc).obj H).X.hom := hH'.isAffineHom
  obtain ⟨D, b, r, hb, hr, hrFlat, hrSurj, _, hrLfp, hDsm, _, hDaff⟩ :=
    HomImage.exists_image (j ≫ (bc).map E.π)
  let : IsReduced D.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field Fb D.X.left
      D.X.hom
  let : IsSchemeTheoreticallyDominant r.hom.hom.left :=
    IsSchemeTheoreticallyDominant.of_isDominant _
  have hT := hj.1.isSplitTorus_of_finiteGaloisSplitting torusFiniteGaloisSplitting
  have hD := hT.of_schematicallyDominant_hom r inferInstance
  let D' : CommGroupScheme (Spec (CommRingCat.of Fb)) := { D with comm := hD.isCommMonObj }
  have hb' : IsMaximalTorus (T := D') b :=
    @IsMaximalTorus.image_of_centralFppfHom Fb _ _ _ T D' j hj ((bc).map E.π) hJ' hH'
      inferInstance inferInstance inferInstance hqc b hb hD.isTorus (Additive.ofMul r)
      hrFlat hrSurj hrLfp hr
  -- the image torus is fixed by the downstairs twisted adjoint action
  have hrEpi : Epi r.hom.hom :=
    Langlands.AlgebraicGeometry.SurjectiveReducedEpi.over_epi_of_surjective r.hom.hom
  have hbA : b ≫ (bc).map (adjointAt θ (E.project q)).hom = b := by
    apply grp_hom_cancel_epi r
    rw [← Category.assoc, hr, Category.assoc, ← Functor.map_comp, ← E.adjointAt_hom_comp_π,
      Functor.map_comp, ← Category.assoc, hjA]
  have hiK : (endomorphismFixedSubgroup ((bc).map (adjointAt θ (E.project q)).hom)).IsRepresentedBy
      ((bc).map i) := by
    rw [FiniteOrderFixed.endomorphismFixedSubgroup_baseChange]
    exact hi.baseChange _
  have hle : SubgroupFunctor.range b ≤ SubgroupFunctor.range ((bc).map i) := by
    rw [hiK.2]
    exact (range_le_endomorphismFixedSubgroup_iff _ b).mpr hbA
  -- hence the projected point centralizes the image torus, so lies in it
  let Zc : CommGroupScheme (Spec (CommRingCat.of F)) := { Z with comm := ‹IsCommMonObj Z.X› }
  have : IsCommMonObj ((bc).obj Z).X :=
    ((CommGroupScheme.baseChange (toAlgebraicClosure F)).obj Zc).comm
  have hcent : rationalPoints.map (BC E.π) w ∈
      (torusCentralizer (T := D') b).carrier (Over.mk (𝟙 _)) := by
    intro V a s
    obtain ⟨v, hv⟩ := SubgroupFunctor.mem_range.mp (hle V (SubgroupFunctor.mem_range.mpr ⟨s, rfl⟩))
    rw [← hz, rationalPoints.map_apply, ← hv, ← Category.assoc]
    exact (Commute.all (a ≫ z) v).map ((yonedaGrp.map ((bc).map i)).app (Opposite.op V)).hom
  rw [maximalTorusCentralizer Fb ((bc).obj H) hH' D' b hb'] at hcent
  obtain ⟨dp, hdp⟩ := SubgroupFunctor.mem_range.mp hcent
  -- lift to the torus upstairs and compare in the fibres of the projection
  obtain ⟨T', q', w', hq', hw'⟩ := exists_epi_lift_of_surjective r dp
  have hquot : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range ((bc).map E.i))
      ((bc).map E.π) := by
    rw [SubgroupFunctor.range_baseChangeHom]
    exact E.quotient.baseChange _
  have : IsClosedImmersion E.i.hom.hom.left := E.closed
  have : Mono E.i.hom.hom := Over.mono_of_mono_left _
  have : Mono ((bc).map E.i).hom.hom :=
    Functor.map_mono (Over.pullback (toAlgebraicClosure F)) E.i.hom.hom
  let xT : T' ⟶ ((bc).obj J).X := q' ≫ w
  let wT : T' ⟶ ((bc).obj J).X := w' ≫ j.hom.hom
  have hfib : xT ≫ ((bc).map E.π).hom.hom = wT ≫ ((bc).map E.π).hom.hom := by
    have h1 : w ≫ ((bc).map E.π).hom.hom = dp ≫ b.hom.hom := hdp.symm
    calc xT ≫ ((bc).map E.π).hom.hom = q' ≫ (w ≫ ((bc).map E.π).hom.hom) :=
          Category.assoc _ _ _
      _ = (q' ≫ dp) ≫ b.hom.hom := by rw [h1, Category.assoc]
      _ = (w' ≫ r.hom.hom) ≫ b.hom.hom := by rw [hw']
      _ = w' ≫ (j ≫ (bc).map E.π).hom.hom := by rw [Category.assoc, ← Grp.comp_hom_hom, hr]
      _ = wT ≫ ((bc).map E.π).hom.hom := by rw [Grp.comp_hom_hom, ← Category.assoc]
  obtain ⟨c, hc⟩ := SubgroupFunctor.mem_range.mp
    ((hquot.fibers_iff ⟨inferInstance, rfl⟩ T' xT wT).mp hfib)
  have hwT : wT = xT * (c ≫ ((bc).map E.i).hom.hom) := by
    rw [hc, mul_inv_cancel_left]
  have hσw : wT ≫ ((bc).map (adjointAt φ q).hom).hom.hom = wT := by
    change (w' ≫ j.hom.hom) ≫ _ = _
    rw [Category.assoc, ← Grp.comp_hom_hom, hjA]
  have hσc : (c ≫ ((bc).map E.i).hom.hom) ≫ ((bc).map (adjointAt φ q).hom).hom.hom =
      c ≫ ((bc).map E.i).hom.hom := by
    rw [Category.assoc, ← Grp.comp_hom_hom, ← Functor.map_comp, E.i_comp_adjointAt_hom]
  have hσx : q' ≫ (w ≫ ((bc).map (adjointAt φ q).hom).hom.hom) = q' ≫ w := by
    have h := hσw
    rw [hwT, MonObj.mul_comp, hσc] at h
    rw [← Category.assoc]
    exact mul_right_cancel h
  exact (cancel_epi q').mp hσx

end Auxiliary

end Points

section Main

variable {F : Type u} [Field F] {H J K V : GroupScheme (Spec (CommRingCat.of F))}
  {θ : H ≅ H} {φ : J ≅ J} {σ : K ≅ K} {ψ : V ≅ V}

local notation "Fb" => AlgebraicClosure F
local notation "β" => baseMap F (AlgebraicClosure F)
local notation "BC" => CategoryTheory.Functor.map (GroupScheme.baseChange β)
local notation "ext" => rationalExtend F (AlgebraicClosure F)
local notation "gal" => rationalConjugate F (AlgebraicClosure F)
local notation "tw" => StableRepresentatives.twistK

/-- Given the key lemma at `p`, two rational points of the geometric class of `p` with the
same projection are equal. -/
theorem eq_of_project_eq (E : Auxiliary θ φ) {p : rationalPoints J}
    (hfix : ∀ w : rationalPoints (baseChanged F Fb J),
      (tw θ).conj (rationalPoints.map (BC E.π) w) (ext H (E.project p)) = ext H (E.project p) →
        (tw φ).conj w (ext J p) = ext J p)
    {a b : rationalPoints J} (ha : geometricConjugate φ p a) (hb : geometricConjugate φ p b)
    (hab : E.project a = E.project b) : a = b := by
  have : IsAffineHom J.X.hom := E.upstairs.isConnectedReductive.isAffineHom
  obtain ⟨xa, hxa⟩ := (StableRepresentatives.geometricConjugate_iff φ p a).mp ha
  obtain ⟨xb, hxb⟩ := (StableRepresentatives.geometricConjugate_iff φ p b).mp hb
  have h1 : (tw θ).conj (rationalPoints.map (BC E.π) xa) (ext H (E.project p)) =
      (tw θ).conj (rationalPoints.map (BC E.π) xb) (ext H (E.project p)) := by
    rw [← E.projBar_conj xa p, ← E.projBar_conj xb p, hxa, hxb,
      ← GaloisPointComparison.rationalExtend_map F Fb E.π a,
      ← GaloisPointComparison.rationalExtend_map F Fb E.π b]
    exact congrArg (ext H) hab
  have h2 := hfix (xa * xb⁻¹) (by
    rw [map_mul, map_inv, TwistedSpace.conj_mul, h1, ← TwistedSpace.conj_mul, mul_inv_cancel,
      twistedSpace_conj_one])
  rw [TwistedSpace.conj_mul] at h2
  apply StableRepresentatives.ext_injective
  rw [← hxa, ← hxb]
  conv_rhs => rw [← h2]
  rw [← TwistedSpace.conj_mul, inv_mul_cancel, twistedSpace_conj_one]

/-- Given the key lemma at `p`, a rational twisted conjugation downstairs between the
projections of two points of the geometric class of `p` lifts to one upstairs. -/
theorem lift_conj (E : Auxiliary θ φ) {p : rationalPoints J}
    (hfix : ∀ w : rationalPoints (baseChanged F Fb J),
      (tw θ).conj (rationalPoints.map (BC E.π) w) (ext H (E.project p)) = ext H (E.project p) →
        (tw φ).conj w (ext J p) = ext J p)
    {a b : rationalPoints J} (ha : geometricConjugate φ p a) (hb : geometricConjugate φ p b)
    (h : rationalPoints H) (hab : (rationalTwist θ).conj h (E.project a) = E.project b) :
    ∃ x, (rationalTwist φ).conj x a = b := by
  obtain ⟨x, hx⟩ := E.project_surjective h
  exact ⟨x, eq_of_project_eq E hfix (geometricConjugate_conj ha x) hb
    (by rw [E.project_conj, hx, hab])⟩

/-- Over the algebraic closure, projections related by the chart identification fix the
two base points simultaneously. -/
theorem chart_fix_iff (E : Auxiliary θ φ) (B : Auxiliary σ ψ) (I : ChartIso θ σ)
    {p : rationalPoints J} {q : rationalPoints V} (hpq : I.map (E.project p) = B.project q)
    (v : rationalPoints (baseChanged F Fb J)) (u : rationalPoints (baseChanged F Fb V))
    (huv : rationalPoints.map (BC I.group.hom) (rationalPoints.map (BC E.π) v) =
      rationalPoints.map (BC B.π) u) :
    (tw θ).conj (rationalPoints.map (BC E.π) v) (ext H (E.project p)) = ext H (E.project p) ↔
      (tw σ).conj (rationalPoints.map (BC B.π) u) (ext K (B.project q)) =
        ext K (B.project q) := by
  have h1 : I.baseChange.map (ext H (E.project p)) = ext K (B.project q) := by
    rw [I.baseChange_map_ext, hpq]
  have key : I.baseChange.map
      ((tw θ).conj (rationalPoints.map (BC E.π) v) (ext H (E.project p))) =
      (tw σ).conj (rationalPoints.map (BC B.π) u) (ext K (B.project q)) := by
    rw [ChartIso.map_conj, h1, ← huv]
    all_goals rfl
  rw [← I.baseChange.map_injective.eq_iff, key, h1]

/-- Every rational point in the geometric class of `p` has a partner in the geometric class
of `q`, with matching projections and simultaneous geometric conjugators. -/
theorem exists_partner [CharZero F] (E : Auxiliary θ φ) (B : Auxiliary σ ψ) (I : ChartIso θ σ)
    {p : rationalPoints J} {q : rationalPoints V} (hpq : I.map (E.project p) = B.project q)
    (hfix : ∀ u : rationalPoints (baseChanged F Fb V),
      (tw σ).conj (rationalPoints.map (BC B.π) u) (ext K (B.project q)) = ext K (B.project q) →
        (tw ψ).conj u (ext V q) = ext V q)
    {r : rationalPoints J} (hr : geometricConjugate φ p r) :
    ∃ z, geometricConjugate ψ q z ∧ I.map (E.project r) = B.project z ∧
      I.joint E B p q r z := by
  have : IsAffineHom V.X.hom := B.upstairs.isConnectedReductive.isAffineHom
  have : IsAffineHom K.X.hom := B.downstairs.isConnectedReductive.isAffineHom
  obtain ⟨x, hx⟩ := (StableRepresentatives.geometricConjugate_iff φ p r).mp hr
  obtain ⟨y, hy⟩ := B.projectBar_surjective
    (rationalPoints.map (BC I.group.hom) (rationalPoints.map (BC E.π) x))
  have hgal : ∀ τ : Fb ≃ₐ[F] Fb,
      gal V τ ((tw ψ).conj y (ext V q)) = (tw ψ).conj y (ext V q) := by
    intro τ
    apply gal_fix_of
    apply hfix
    rw [← chart_fix_iff E B I hpq (x * (gal J τ x)⁻¹) (y * (gal V τ y)⁻¹) (by
      simp only [map_mul, map_inv, map_gal, hy]), ← E.projBar_conj,
      StableRepresentatives.conj_mul_inv_gal φ hx τ]
    exact (GaloisPointComparison.rationalExtend_map F Fb E.π p).symm
  obtain ⟨z, hz⟩ := TorusTransporter.exists_rationalExtend_of_fixed F Fb _ hgal
  refine ⟨z, (StableRepresentatives.geometricConjugate_iff ψ q z).mpr ⟨y, hz.symm⟩, ?_, ?_⟩
  · apply StableRepresentatives.ext_injective
    rw [← I.baseChange_map_ext, GaloisPointComparison.rationalExtend_map F Fb E.π r, ← hx,
      E.projBar_conj, ChartIso.map_conj, I.baseChange_map_ext, hpq,
      GaloisPointComparison.rationalExtend_map F Fb B.π z, hz, B.projBar_conj, hy]
    all_goals rfl
  · simp only [ChartIso.joint]
    refine ⟨x, y, ?_, ?_, ?_⟩
    · simpa only [rationalPoints.map_apply, Functor.map_comp, Grp.comp_hom_hom,
        Category.assoc] using hy.symm
    · have h := hx
      simp only [rationalExtend_eq_baseChangeBasePoint] at h
      exact h
    · have h := hz.symm
      simp only [rationalExtend_eq_baseChangeBasePoint] at h
      exact h

/-- Every rational point in the geometric class of `q` has, up to the chart identification,
the projection of a rational point in the geometric class of `p`. -/
theorem exists_preimage [CharZero F] (E : Auxiliary θ φ) (B : Auxiliary σ ψ) (I : ChartIso θ σ)
    {p : rationalPoints J} {q : rationalPoints V} (hpq : I.map (E.project p) = B.project q)
    (hfix : ∀ w : rationalPoints (baseChanged F Fb J),
      (tw θ).conj (rationalPoints.map (BC E.π) w) (ext H (E.project p)) = ext H (E.project p) →
        (tw φ).conj w (ext J p) = ext J p)
    {z : rationalPoints V} (hz : geometricConjugate ψ q z) :
    ∃ r, geometricConjugate φ p r ∧ I.map (E.project r) = B.project z := by
  have : IsAffineHom J.X.hom := E.upstairs.isConnectedReductive.isAffineHom
  have : IsAffineHom K.X.hom := B.downstairs.isConnectedReductive.isAffineHom
  obtain ⟨y, hy⟩ := (StableRepresentatives.geometricConjugate_iff ψ q z).mp hz
  obtain ⟨x, hx⟩ := E.projectBar_surjective
    (rationalPoints.map (BC I.group.inv) (rationalPoints.map (BC B.π) y))
  have hxy : rationalPoints.map (BC I.group.hom) (rationalPoints.map (BC E.π) x) =
      rationalPoints.map (BC B.π) y := by
    rw [hx]
    exact map_hom_map_inv ((GroupScheme.baseChange β).mapIso I.group) _
  have hgal : ∀ τ : Fb ≃ₐ[F] Fb,
      gal J τ ((tw φ).conj x (ext J p)) = (tw φ).conj x (ext J p) := by
    intro τ
    apply gal_fix_of
    apply hfix
    rw [chart_fix_iff E B I hpq (x * (gal J τ x)⁻¹) (y * (gal V τ y)⁻¹) (by
      simp only [map_mul, map_inv, map_gal, hxy]), ← B.projBar_conj,
      StableRepresentatives.conj_mul_inv_gal ψ hy τ]
    exact (GaloisPointComparison.rationalExtend_map F Fb B.π q).symm
  obtain ⟨r, hr⟩ := TorusTransporter.exists_rationalExtend_of_fixed F Fb _ hgal
  refine ⟨r, (StableRepresentatives.geometricConjugate_iff φ p r).mpr ⟨x, hr.symm⟩, ?_⟩
  apply StableRepresentatives.ext_injective
  rw [← I.baseChange_map_ext, GaloisPointComparison.rationalExtend_map F Fb E.π r, hr,
    E.projBar_conj, ChartIso.map_conj, I.baseChange_map_ext, hpq,
    GaloisPointComparison.rationalExtend_map F Fb B.π z, ← hy, B.projBar_conj, ← hxy]
  all_goals rfl

/-- The transversal of the geometric class of `q` paired with a given transversal of the
geometric class of `p`. -/
theorem exists_pairedTransversal [CharZero F] (E : Auxiliary θ φ) (B : Auxiliary σ ψ)
    (I : ChartIso θ σ) (p : Regular φ) (q : Regular ψ)
    (hpq : I.map (E.project p.val) = B.project q.val)
    (hmH : Nonempty (RegularModel θ (E.project p.val))) (R : StableRepresentatives φ p) :
    ∃ U : StableRepresentatives ψ q, ∃ e : ↥R.reps ≃ ↥U.reps, ∀ r : ↥R.reps,
      I.map (E.project r.val.val) = B.project (e r).val.val ∧
      I.joint E B p.val q.val r.val.val (e r).val.val := by
  classical
  obtain ⟨mH⟩ := hmH
  obtain ⟨mp⟩ := p.2
  obtain ⟨mq⟩ := q.2
  have := mH.commutative
  have hV := B.upstairs.isConnectedReductive
  have hEfix := fun w => E.fixes_of_project_fixes p.val mp.semisimple mH.i mH.represents w
  have hBfix := fun u => B.fixes_of_project_fixes q.val mq.semisimple (mH.i ≫ I.group.hom)
    (by rw [← hpq]; exact I.represents _ mH.represents) u
  have hpart : ∀ r : ↥R.reps, ∃ z : Regular ψ, I.map (E.project r.val.val) = B.project z.val ∧
      I.joint E B p.val q.val r.val.val z.val ∧ geometricConjugate ψ q.val z.val := by
    intro r
    obtain ⟨z, hz, h1, h2⟩ := exists_partner E B I hpq hBfix (R.stable _ r.2)
    exact ⟨⟨z, StableRepresentatives.regular_of_geometric hV mq
      (StableRepresentatives.full_torus hV B.innerUp mq) hz⟩, h1, h2, hz⟩
  choose f hfm hfj hfg using hpart
  have hproj : ∀ {r r' : ↥R.reps}, E.project r.val.val = E.project r'.val.val → r = r' := by
    intro r r' h
    exact Subtype.ext (Subtype.ext
      (eq_of_project_eq E hEfix (R.stable _ r.2) (R.stable _ r'.2) h))
  have hinj : Function.Injective f := by
    intro r r' h
    apply hproj
    apply I.map_injective
    rw [hfm, hfm, h]
  have hunique : ∀ r r' : ↥R.reps, ∀ g : rationalPoints V,
      (rationalTwist ψ).conj g (f r).val = (f r').val → r = r' := by
    intro r r' g hg
    have h1 : I.map ((rationalTwist θ).conj (rationalPoints.map I.group.inv (B.project g))
        (E.project r.val.val)) = I.map (E.project r'.val.val) := by
      rw [I.map_conj, map_hom_map_inv, hfm, hfm, ← hg, B.project_conj]
    obtain ⟨x, hx⟩ := lift_conj E hEfix (R.stable _ r.2) (R.stable _ r'.2) _
      (I.map_injective h1)
    exact Subtype.ext (R.unique _ r.2 _ r'.2 x hx)
  have hcovers : ∀ z : rationalPoints V, geometricConjugate ψ q.val z →
      ∃ r : ↥R.reps, ∃ g : rationalPoints V, (rationalTwist ψ).conj g (f r).val = z := by
    intro z hz
    obtain ⟨r₀, hr₀, hm⟩ := exists_preimage E B I hpq hEfix hz
    obtain ⟨r, hr, g, hg⟩ := R.covers r₀ hr₀
    obtain ⟨g', hg'⟩ := lift_conj B hBfix (hfg ⟨r, hr⟩) hz
      (rationalPoints.map I.group.hom (E.project g)) (by
        rw [← hfm, ← I.map_conj, ← E.project_conj, hg, hm])
    exact ⟨⟨r, hr⟩, g', hg'⟩
  let U : StableRepresentatives ψ q :=
    { reps := Finset.univ.image f
      stable := by
        intro z hz
        obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hz
        exact hfg r
      covers := by
        intro z hz
        obtain ⟨r, g, hg⟩ := hcovers z hz
        exact ⟨f r, Finset.mem_image_of_mem f (Finset.mem_univ r), g, hg⟩
      unique := by
        intro z hz z' hz' g hg
        obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨r', -, rfl⟩ := Finset.mem_image.mp hz'
        rw [hunique r r' g hg] }
  refine ⟨U, Equiv.ofBijective
    (fun r => ⟨f r, Finset.mem_image_of_mem f (Finset.mem_univ r)⟩) ⟨?_, ?_⟩, ?_⟩
  · intro r r' h
    exact hinj (congrArg Subtype.val h)
  · rintro ⟨z, hz⟩
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨r, rfl⟩
  · intro r
    exact ⟨hfm r, hfj r⟩

end Main

/-- MW I.4.11(i): on the regular downstairs locus, every transversal of the rational classes
in the geometric class of `p` is paired with a transversal for `q` through simultaneous
geometric conjugates. -/
theorem transitionClass : TransitionClassStatement.{u} := by
  intro F _ _ H J K V θ φ σ ψ E B I p q hpq hmH R
  exact exists_pairedTransversal E B I p q hpq hmH R

end Langlands.Endoscopy.SimultaneousTransfer
