import Langlands.Ngo.Hitchin.CameralDiscriminantSum
import Langlands.Ngo.Hitchin.DiscExistence
import Langlands.Ngo.Hitchin.LinearJetInterpolation
import Langlands.Ngo.Local.CameralRankProof
import Langlands.Ngo.Local.CameralArcProof
import Langlands.Ngo.ToralTwistCoverProof

/-! # The sum of local cameral Lie dimensions on the twisted curve -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
universe u v w z
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite IsLocalRing
open Langlands.GroupScheme Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard
open CommRingCat (ofHom)
open scoped Langlands.Ngo.Local

namespace Langlands.Ngo.Hitchin
open DeltaCodimension FramedFibre
attribute [local instance] finite_weylGroup

namespace DiscriminantSum
variable {k Ω : Type u} [Field k] [Field Ω] {X : Over (Spec (.of k))}
  {t : Spec (.of Ω) ⟶ Spec (.of k)}

lemma centre_eq (d : FormalDisc X t) (x : Over.mk t ⟶ X) (hx : d.point = x.left) :
    Spec.map (ofHom PowerSeries.constantCoeff) ≫ d.extend (RingHom.id Ω) spec_id_comp =
      mark X x := by
  rw [JetLifting.extend_id]
  apply pullback.hom_ext
  · change _ ≫ projection X (Over.mk t) = _ ≫ projection X (Over.mk t)
    rw [mark_projection, Category.assoc, d.over, ← Spec.map_comp]
    change _ = 𝟙 (Spec (.of Ω))
    rw [← Spec.map_id]
    congr 1
  · rw [Category.assoc, mark, pullback.lift_snd]
    exact hx

lemma finite_bad [SmoothOfRelativeDimension 1 X.hom] [QuasiCompact X.hom]
    [GeometricallyConnected X.hom] [IsAlgClosed Ω]
    (V : (family X (Over.mk t)).left.Opens) (hne : (V : Set (family X (Over.mk t)).left).Nonempty) :
    ∃ S : Finset (Over.mk t ⟶ X), ∀ x, x ∈ S ↔ mark X x (closedPoint Ω) ∉ V := by
  classical
  let p : (family X (Over.mk t)).left ⟶ Spec (.of Ω) := projection X (Over.mk t)
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  have : GeometricallyIntegral X.hom :=
    Langlands.AlgebraicGeometry.geometricallyIntegral_of_smooth_geometricallyConnected _
  have : IsIntegral (family X (Over.mk t)).left :=
    GeometricallyIntegral.isIntegral_of_subsingleton p
  have : AlgebraicGeometry.IsNoetherian (family X (Over.mk t)).left :=
    stacks_isNoetherian_of_locallyOfFiniteType p
  have hdim : topologicalKrullDim (family X (Over.mk t)).left ≤ 1 := by
    exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension p 1
  let f : (Over.mk t ⟶ X) → (family X (Over.mk t)).left := fun x => mark X x (closedPoint Ω)
  have hi : Function.Injective f := by
    intro x y h
    have e := ext_of_apply_closedPoint_eq p (mark_projection X x) (mark_projection X y) h
    apply Over.OverMorphism.ext
    have he := congrArg (· ≫ pullback.snd (Over.mk t).hom X.hom) e
    rwa [mark, mark, pullback.lift_snd, pullback.lift_snd] at he
  have hfin := (V.isOpen.finite_compl_of_topologicalKrullDim_le_one hdim hne).preimage hi.injOn
  exact ⟨hfin.toFinset, fun x => hfin.mem_toFinset⟩

variable {ι : Type v} [Finite ι] {M : Type u} {N : Type z} [AddCommGroup M] [AddCommGroup N]
  {P : RootDatum ι M N} {Θ : Type w} [Group Θ] {ρ : EtaleRightTorsor X.left Θ}
  {act : Θ →* P.Aut} {B : ToralTwist X.hom ρ act} {δ : ToralDilation k P}
  (E : B.Dilation δ) {D : LineBundle X.left}

lemma positive_iff [Algebra k Ω] (f : Spec (.of (PowerSeries Ω)) ⟶ X.left)
    (r : LineFrame D (Over.mk f)) (s : ρ.F.obj (op (Over.mk f))) (q : Over.mk f ⟶ E.twistedBase D)
    (α : toralInvariants Ω P →ₐ[Ω] PowerSeries Ω)
    (ha : DiscCover.discMap α ≫ Spec.map (ofHom (invariantScalarMap k Ω P)) =
      (E.baseCoords r s q).left ≫ pullback.fst _ _)
    (hne : α (rootDiscriminant Ω P) ≠ 0) :
    Spec.map (ofHom PowerSeries.constantCoeff) (closedPoint Ω) ∉ q.left ⁻¹ᵁ E.twistedRegular D ↔
      0 < Local.discriminantOrder α := by
  have h : q.left ⁻¹ᵁ E.twistedRegular D = PrimeSpectrum.basicOpen (α (rootDiscriminant Ω P)) := by
    rw [E.preimage_twistedRegular_coords r s, ← ha, DiscCover.discMap, ← Spec.map_comp]
    refine (SpecMap_preimage_basicOpen (ofHom (invariantScalarMap k Ω P) ≫ ofHom α.toRingHom)
      (rootDiscriminant k P)).trans ?_
    change PrimeSpectrum.basicOpen (α (invariantScalarMap k Ω P (rootDiscriminant k P))) = _
    rw [invariantScalarMap_discriminant]
  rw [h, PrimeSpectrum.mem_basicOpen, not_not]
  change PowerSeries.constantCoeff (α (rootDiscriminant Ω P)) ∈ maximalIdeal Ω ↔ _
  rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_ne_zero, not_not,
    ← PowerSeries.order_ne_zero_iff_constCoeff_eq_zero, Local.discriminantOrder,
    Nat.pos_iff_ne_zero, ne_eq, ne_eq, ENat.toNat_eq_zero, PowerSeries.order_eq_top, or_iff_left hne]

section Index
variable [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ N] [Module.Finite ℤ N]
  [P.IsReduced] (β : P.Base) [IsAlgClosed Ω]

include β in
lemma arc_exists [SmoothOfRelativeDimension 1 X.hom] (hΩ : GoodCharacteristic Ω β)
    (a : Parameter X (E.twistedBase D) (Over.mk t)) (x : Over.mk t ⟶ X) :
    ∃ α, IsSectionArc E a x α := by
  obtain ⟨d, hd⟩ := smoothCurveFormalDisc k X Ω t x.left (Over.w x)
  obtain ⟨G⟩ := toralPolynomiality Ω ι M N P β hΩ
  obtain ⟨r⟩ := DiscCover.lineFrame d.toCurve D
  obtain ⟨s⟩ := DiscCover.torsorFrame d.toCurve ρ
  obtain ⟨τ, hτ⟩ := toralDisc E d r s G
  obtain ⟨α, -, ha⟩ := hτ (RingHom.id Ω) spec_id_comp a
  exact ⟨α, d, hd, r, s, ha⟩

lemma local_index (hΩ : GoodCharacteristic Ω β) (α : toralInvariants Ω P →ₐ[Ω] PowerSeries Ω)
    (ha : α (rootDiscriminant Ω P) ≠ 0) :
    ∃ (_ : Module.Finite (PowerSeries Ω) (Local.cameralAlgebra α)) (c : ℕ),
      IsArcConductor α c ∧
      2 * Local.lieDefectDimension α + c = Local.discriminantOrder α := by
  obtain ⟨hf, -, hi⟩ := Local.lieDefectIndex Ω ι M N P β hΩ α ha
  obtain ⟨⟨y, hy⟩, hl⟩ := Local.cameralMonodromyOfRegularArc Ω ι M N P β hΩ α ha
  obtain ⟨h, -, -, -, he, -⟩ := hl y hy
  refine ⟨hf, _, ⟨⟨y, hy⟩, ?_, Local.cameralRank Ω ι M N P β hΩ α ha y hy h⟩, hi y hy h⟩
  intro z hz
  obtain ⟨hz', -⟩ := hl z hz
  exact ⟨hz', he z hz hz'⟩
end Index

lemma arc_value [SmoothOfRelativeDimension 1 X.hom] [GeometricallyConnected X.hom]
    (H : B.Weyl) {R : Over X.left} [Etale R.hom] (s : ρ.F.obj (op R))
    (F : DeckSections R H.group (weylAction act))
    (hs : ∀ Z : Over X.left, Function.Bijective fun f : Z ⟶ R => ρ.F.map f.op s)
    (hf : ∀ w : P.weylGroup, F.coord w = H.chart s (ConstantFinite.point R w))
    (σ : SchemeAction H.group (E.twistedSpace D))
    (hσ : ∀ (Z : Over X.left) (r : LineFrame D Z) (w : Z ⟶ H.group.X)
      (x : Z ⟶ E.twistedSpace D),
      let τ := scalarTwist (Dilation.ofGm E.spaceAction) D
      τ.chart r (σ.act w x) = H.action.act w (τ.chart r x))
    (a : Parameter X (E.twistedBase D) (Over.mk t))
    (hne : (regularOpen X (E.twistedRegular D) a : Set (family X (Over.mk t)).left).Nonempty)
    (x : Over.mk t ⟶ X) (α : toralInvariants Ω P →ₐ[Ω] PowerSeries Ω) (ha : IsSectionArc E a x α) :
    α (rootDiscriminant Ω P) ≠ 0 ∧
    (mark X x (closedPoint Ω) ∉ regularOpen X (E.twistedRegular D) a ↔
      0 < Local.discriminantOrder α) ∧
    ∀ _ : Module.Finite (PowerSeries Ω) (Local.cameralAlgebra α),
      IsValue σ (E.twistedCover D) F a x (Local.lieDefectDimension α) := by
  let := (Spec.preimage t).hom.toAlgebra
  obtain ⟨d, hd, r, u, hα⟩ := ha
  let f := Spec.map (ofHom (PowerSeries.map (RingHom.id Ω))) ≫ d.toCurve
  let r' := r.restrict (discMap d (RingHom.id Ω))
  let s' := ρ.F.map (discMap d (RingHom.id Ω)).op u
  let q := discPoint d (RingHom.id Ω) spec_id_comp a
  have hreg := d.extend_preimage_ne_bot (RingHom.id Ω) spec_id_comp
    (regularOpen X (E.twistedRegular D) a) hne
  have hn := DiscCover.discriminant_ne_zero E f r' s' q α hα hreg
  refine ⟨hn, ?_, ?_⟩
  · rw [← centre_eq d x hd]
    exact positive_iff E f r' s' q α hα hn
  · intro hfα
    obtain ⟨j, hj⟩ := (hs (Over.mk f)).surjective s'
    refine value_of_disc σ (E.twistedCover D) F a d (RingHom.id Ω) spec_id_comp x ?_ α hn hfα
      (DiscCover.framed_square E H σ hσ f r' s' q α hα s F hf j hj)
    rw [CommRingCat.ofHom_id, Spec.map_id, Category.id_comp, hd]

lemma sum_values {I : Type*} (S J : Finset I) (m d c : I → ℕ)
    (hs : ∀ x, x ∈ S ↔ 0 < d x) (he : ∀ x, 2 * m x + c x = d x)
    (n : ℕ) (hn : ∀ T : Finset I, J ⊆ T → n = ∑ x : T, m x) :
    n = ∑ x ∈ S, m x ∧ 2 * n = ∑ x ∈ S, (d x - c x) ∧
      2 * n + ∑ x ∈ S, c x = ∑ x ∈ S, d x := by
  classical
  have e : n = ∑ x ∈ S, m x := by
    rw [hn (J ∪ S) Finset.subset_union_left, Finset.sum_coe_sort]
    symm
    refine Finset.sum_subset Finset.subset_union_right ?_
    intro x _ hx
    have := he x
    rw [hs x] at hx
    omega
  refine ⟨e, ?_, ?_⟩
  · rw [e, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [← he x, Nat.add_sub_cancel]
  · rw [e, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => he x

end DiscriminantSum

open DiscriminantSum

theorem cameralDiscriminantSum : CameralDiscriminantSumStatement.{u,v,w,z} := by
  intro k _ X _ _ _ ι _ M N _ _ _ _ _ _ P _ β hk Θ _ _ ρ act B δ E H R _ _ s F hs ht hf
    D A a σ hπ hσ
  let : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  intro rs U Δ Ω _ _ b p I
  let t := b ≫ U.hom
  let := (Spec.preimage t).hom.toAlgebra
  have hΩ : GoodCharacteristic Ω β := by
    unfold GoodCharacteristic at hk ⊢
    rwa [← Algebra.ringChar_eq k Ω]
  have hne : (regularOpen X rs p : Set (family X (Over.mk t)).left).Nonempty := by
    have hw : closedPoint Ω ∈ genericallyRegular X rs p := by
      unfold p special
      rw [genericallyRegular_pullback, genericallyRegular_regularParameter]
      trivial
    obtain ⟨y, hy, -⟩ := (mem_genericallyRegular X rs p _).mp hw
    exact ⟨y, hy⟩
  obtain ⟨S, hS⟩ := finite_bad _ hne
  refine ⟨arc_exists E β hΩ p, S, hS, ?_⟩
  intro α hα
  have hv (x : I) := arc_value E H s F hs hf σ hσ p hne x (α x) (hα x)
  have hpos (x : I) := (hS x).trans (hv x).2.1
  choose hfin c hc using fun x => local_index β hΩ (α x) (hv x).1
  refine ⟨fun x => (hv x).1, hpos, hfin, c, hc, ?_⟩
  obtain ⟨_, _, _, _⟩ := toralTwistCover k P β hk X.hom ρ act B
  obtain ⟨J, hJ⟩ := fibre_sum rs a β hk σ (E.twistedCover D) hπ s F hs ht b
  exact sum_values S J (fun x => Local.lieDefectDimension (α x))
    (fun x => Local.discriminantOrder (α x)) c hpos (fun x => (hc x).2) (Δ Ω b)
    (fun T hT => hJ T hT _ fun x => (hv x).2.2 (hfin x))

end Langlands.Ngo.Hitchin
