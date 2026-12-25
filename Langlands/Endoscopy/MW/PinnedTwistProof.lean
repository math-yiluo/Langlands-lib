import Langlands.Endoscopy.MW.PinnedTwist
import Langlands.GroupScheme.Reductive.InnerFormStarForward
import Langlands.GroupScheme.Rational.SubgroupConjugacyDescent
import Langlands.GroupScheme.Descent.FppfCoverIsomorphism

/-! # Computing the pinned action by inner correction -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open SimultaneousTransfer

universe u

set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom]

namespace pinningProjection

variable (p : SplitPinning G)

theorem lift (a : p.basedRootDatumAut) :
    pinningProjection p (p.basedRootDatumAutLift a) = a := by
  let h := adjointQuotientExistence F G p.isConnectedReductive
  exact (pinnedAutomorphismGroup F G h.choose p h.choose_spec.choose
    h.choose_spec.choose_spec).choose_spec.choose_spec.2.2.2 a

variable [IsAlgClosed F]

theorem eq_one_iff (f : Aut G) : pinningProjection p f = 1 ↔
    ∃ x : rationalPoints G, G.innerIso x = f.asIso := by
  let h := adjointQuotientExistence F G p.isConnectedReductive
  let q := h.choose_spec.choose
  have hq : IsAdjointQuotient q := h.choose_spec.choose_spec
  let R := pinnedAutomorphismGroup F G h.choose p q hq
  obtain ⟨hact, _, hker, _⟩ := R.choose_spec.choose_spec
  change f ∈ R.choose_spec.choose.ker ↔ _
  rw [hker]
  constructor
  · rintro ⟨a, rfl⟩
    rw [hact]
    exact (IsFppfLocallyInner.of_adjointPoint q hq.isFppfQuotient hq.innerAction
      hq.innerAction_restrict a rfl).exists_innerIso_of_isAlgClosed
  · rintro ⟨x, hx⟩
    refine ⟨x ≫ q.hom.hom, ?_⟩
    rw [hact, SplitPinning.innerAction_basePointIso_lift hq, hx]

theorem inner (x : rationalPoints G) : pinningProjection p (Aut.of (G.innerIso x)) = 1 :=
  (eq_one_iff p _).mpr ⟨x, rfl⟩

theorem translate (e : G ≅ G) (x : rationalPoints G) :
    pinningProjection p (Aut.of (e ≪≫ G.innerIso x)) = pinningProjection p (Aut.of e) := by
  change pinningProjection p (Aut.of (G.innerIso x) * Aut.of e) = _
  rw [map_mul, inner, one_mul]

theorem correction (e : G ≅ G) (a : p.basedRootDatumAut) :
    (∃ x : rationalPoints G, e ≪≫ G.innerIso x = (p.basedRootDatumAutLift a).asIso) ↔
    a = pinningProjection p (Aut.of e) := by
  constructor
  · rintro ⟨x, hx⟩
    rw [← translate p e x, hx]
    exact (lift p a).symm
  · intro ha
    have he : pinningProjection p (p.basedRootDatumAutLift a * (Aut.of e)⁻¹) = 1 := by
      rw [map_mul, lift, map_inv, ha, mul_inv_cancel]
    obtain ⟨x, hx⟩ := (eq_one_iff p _).mp he
    refine ⟨x, ?_⟩
    change G.innerIso x = e.symm ≪≫ (p.basedRootDatumAutLift a).asIso at hx
    rw [hx, ← Iso.trans_assoc, Iso.self_symm_id, Iso.refl_trans]

omit [IsAlgClosed F] in
theorem weight_lift (a : p.basedRootDatumAut) (χ : characterLattice p.torus) :
    a.val.weightMap χ = (p.basedRootDatumAutTorusLift a).asIso.inv ≫ χ := by
  rw [← RootPairing.Equiv.weightEquiv_apply, ← p.basedRootDatumAutTorusLift_character a]
  rfl

omit [IsAlgClosed F] in
private theorem based (e : G ≅ G) (t : p.torus ≅ p.torus)
    (hs : p.inclusion ≫ e.hom = CommGroupScheme.groupHom t.hom ≫ p.inclusion)
    (hb : ∀ χ : characterLattice p.torus, χ ∈ p.rootDatum.root '' p.base.support ↔
        t.inv ≫ χ ∈ p.rootDatum.root '' p.base.support) :
    ∃ a : p.basedRootDatumAut, ∀ χ : characterLattice p.torus, a.val.weightMap χ = t.inv ≫ χ := by
  have hsq : p.inclusion ≫ e.inv = CommGroupScheme.groupHom t.inv ≫ p.inclusion := by
    rw [Iso.comp_inv_eq, Category.assoc, hs, ← Category.assoc]
    change p.inclusion = CommGroupScheme.groupHom (t.inv ≫ t.hom) ≫ p.inclusion
    rw [Iso.inv_hom_id]
    exact (Category.id_comp _).symm
  let a : p.rootDatum.Aut :=
    rootDatumEquivOfTorusCompatibleIso p.isConnectedReductive p.isConnectedReductive
      p.isSplitTorus p.isSplitTorus p.isMaximalTorus p.isMaximalTorus
      e.symm t.symm hsq p.isRootDatum p.isRootDatum
  have hw (χ : characterLattice p.torus) : a.weightMap χ = t.inv ≫ χ :=
    rootDatumEquivOfTorusCompatibleIso_weightMap p.isConnectedReductive p.isConnectedReductive
      p.isSplitTorus p.isSplitTorus p.isMaximalTorus p.isMaximalTorus
      e.symm t.symm hsq p.isRootDatum p.isRootDatum χ
  refine ⟨⟨a, ?_⟩, hw⟩
  intro i
  have h := hb (p.rootDatum.root i)
  have hm (j : p.rootIndex) : p.rootDatum.root j ∈ p.rootDatum.root '' p.base.support ↔
      j ∈ p.base.support := by
    refine ⟨?_, fun hj => ⟨j, hj, rfl⟩⟩
    rintro ⟨k, hk, he⟩
    exact p.rootDatum.root.injective he ▸ hk
  rw [← hw, a.root_weightMap_apply, hm, hm] at h
  exact h

theorem weights (e : G ≅ G) (t : p.torus ≅ p.torus)
    (hs : p.inclusion ≫ e.hom = CommGroupScheme.groupHom t.hom ≫ p.inclusion)
    (hb : ∀ χ : characterLattice p.torus, χ ∈ p.rootDatum.root '' p.base.support ↔
        t.inv ≫ χ ∈ p.rootDatum.root '' p.base.support) (χ : characterLattice p.torus) :
    (pinningProjection p (Aut.of e)).val.weightMap χ = t.inv ≫ χ := by
  obtain ⟨a, ha⟩ := based p e t hs hb
  let L := p.basedRootDatumAutLift a
  let u := (p.basedRootDatumAutTorusLift a).asIso
  have hinv : p.inclusion ≫ L.asIso.inv = CommGroupScheme.groupHom u.inv ≫ p.inclusion := by
    rw [Iso.comp_inv_eq, Category.assoc, show p.inclusion ≫ L.asIso.hom =
      CommGroupScheme.groupHom u.hom ≫ p.inclusion from p.basedRootDatumAutLift_square a,
      ← Category.assoc]
    change p.inclusion = CommGroupScheme.groupHom (u.inv ≫ u.hom) ≫ p.inclusion
    rw [Iso.inv_hom_id]
    exact (Category.id_comp _).symm
  have hf : p.inclusion ≫ (Aut.of e * L⁻¹).asIso.hom =
      CommGroupScheme.groupHom (u.symm ≪≫ t).hom ≫ p.inclusion := by
    change p.inclusion ≫ L.asIso.inv ≫ e.hom = _
    rw [← Category.assoc, hinv, Category.assoc, hs, ← Category.assoc]
    rfl
  have hw (ψ : characterLattice p.torus) :
      (1 : p.rootDatum.Aut).weightMap ψ = (u.symm ≪≫ t).inv ≫ ψ := by
    change ψ = (t.inv ≫ u.hom) ≫ ψ
    have he : t.inv ≫ (u.hom ≫ ψ) = u.inv ≫ (u.hom ≫ ψ) :=
      (ha _).symm.trans (weight_lift p a _)
    rw [Category.assoc, he, Iso.inv_hom_id_assoc]
  obtain ⟨A, q, hq⟩ := adjointQuotientExistence F G p.isConnectedReductive
  obtain ⟨x, hx⟩ := (p.exists_adjointPoint_iff_mem_weylGroup hq _ _ hf 1 hw).mpr (one_mem _)
  have hi := IsFppfLocallyInner.of_adjointPoint q hq.isFppfQuotient hq.innerAction
    hq.innerAction_restrict x hx
  have h := (eq_one_iff p (Aut.of e * L⁻¹)).mpr hi.exists_innerIso_of_isAlgClosed
  rw [map_mul, map_inv, mul_inv_eq_one] at h
  rw [h, show pinningProjection p L = a from lift p a, ha]

end pinningProjection

namespace pinnedTwist

local notation "B" => GroupScheme.baseChange (toAlgebraicClosure F)

attribute [local instance] geometricAffine

variable (d : GaloisPinningData F (AlgebraicClosure F) G) (θ : G ≅ G)

theorem correction (a : d.toSplitPinning.basedRootDatumAut) :
    (∃ x : rationalPoints ((B).obj G), (B).mapIso θ ≪≫ ((B).obj G).innerIso x =
      (d.toSplitPinning.basedRootDatumAutLift a).asIso) ↔ a = pinnedTwist d θ :=
  pinningProjection.correction d.toSplitPinning _ a

theorem changeOrigin (x : rationalPoints G) : pinnedTwist d (adjointAt θ x) = pinnedTwist d θ := by
  have he : (B).mapIso (adjointAt θ x) = (B).mapIso θ ≪≫
      ((B).obj G).innerIso (baseChangeBasePoint (toAlgebraicClosure F) G x) := by
    apply Iso.ext
    rw [adjointAt, Functor.mapIso_trans, Iso.trans_hom, Functor.mapIso_hom,
      Functor.mapIso_hom, baseChange_innerIso_hom, Iso.trans_hom, Functor.mapIso_hom]
  rw [pinnedTwist, he, pinningProjection.translate]
  rfl

theorem weights (x : rationalPoints ((B).obj G))
    (τ : d.toSplitPinning.torus ≅ d.toSplitPinning.torus)
    (hs : d.toSplitPinning.inclusion ≫ ((B).mapIso θ ≪≫ ((B).obj G).innerIso x).hom =
      CommGroupScheme.groupHom τ.hom ≫ d.toSplitPinning.inclusion)
    (hb : ∀ χ : characterLattice d.toSplitPinning.torus,
      χ ∈ d.toSplitPinning.rootDatum.root '' d.toSplitPinning.base.support ↔
      τ.inv ≫ χ ∈ d.toSplitPinning.rootDatum.root '' d.toSplitPinning.base.support)
    (χ : characterLattice d.toSplitPinning.torus) :
    (pinnedTwist d θ).val.weightMap χ = τ.inv ≫ χ := by
  have hw := pinningProjection.weights d.toSplitPinning _ τ hs hb χ
  rw [pinningProjection.translate] at hw
  exact hw

theorem finiteOrder :
    FiniteGeometricOuterOrder θ ↔ ∃ n : ℕ, 0 < n ∧ pinnedTwist d θ ^ n = 1 := by
  unfold FiniteGeometricOuterOrder
  refine exists_congr fun n => and_congr_right fun _ => ?_
  let f := Aut.of ((B).mapIso θ)
  have he (m : ℕ) : (fun e : (B).obj G ≅ (B).obj G => e ≪≫ (B).mapIso θ)^[m]
      (Iso.refl _) = (f ^ m).asIso := by
    induction m with
    | zero => rw [pow_zero]; rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, pow_succ']; rfl
  change (∃ t : rationalPoints ((B).obj G), _ = _) ↔ (pinningProjection d.toSplitPinning f) ^ n = 1
  rw [he n, ← map_pow, pinningProjection.eq_one_iff]
  exact exists_congr fun _ => eq_comm

theorem comp (φ : G ≅ G) : pinnedTwist d (θ ≪≫ φ) = pinnedTwist d φ * pinnedTwist d θ := by
  unfold pinnedTwist
  rw [Functor.mapIso_trans, ← map_mul]
  rfl

theorem ordinary : pinnedTwist d (Iso.refl G) = 1 := by
  rw [pinnedTwist, Functor.mapIso_refl]
  exact map_one _

open Langlands.AlgebraicGeometry.PointTopology

theorem star [LocallyOfFiniteType G.X.hom] (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    Commute (pinnedTwist d θ) (d.starAction σ) := by
  let p := d.toSplitPinning
  let a := pinnedTwist d θ
  let L := (p.basedRootDatumAutLift a).asIso
  let E := (B).mapIso θ
  obtain ⟨x, hx⟩ := (correction d θ a).mpr rfl
  have hLE : IsFppfInnerEquivalent L E := by
    change IsFppfInnerEquivalent (p.basedRootDatumAutLift a).asIso E
    rw [← hx]
    simpa only [E, IsFppfInnerEquivalent, Iso.trans_assoc, Iso.symm_symm_eq] using
      (isFppfLocallyInner_innerIso _ x).transport E.symm
  have hE : IsFppfInnerEquivalent E (Descent.pullIso (galoisBaseMap F _ σ)
      (galoisBaseMap_over F _ σ) (galoisBaseMap_over F _ σ) E) := by
    unfold E
    rw [Descent.pullIso_mapIso]
    exact IsFppfInnerEquivalent.refl _
  apply Subtype.ext
  exact InnerFormStarForward.starAction_intertwine d d L (p.basedRootDatumAutTorusLift a).asIso
    (p.basedRootDatumAutLift_square a) a.val (pinningProjection.weight_lift p a) a.property σ
    (hLE.trans (hE.trans (hLE.pullIso (galoisBaseMap F _ σ) (galoisBaseMap_over F _ σ)).symm))

end pinnedTwist

theorem pinnedTwist_spec : PinnedTwistStatement.{u} := by
  intro F _ G _ _ d θ
  exact ⟨pinnedTwist.correction d θ, pinnedTwist.changeOrigin d θ, pinnedTwist.weights d θ,
    pinnedTwist.star d θ, pinnedTwist.finiteOrder d θ, pinnedTwist.comp d θ, pinnedTwist.ordinary d⟩

end Langlands.Endoscopy.MW
