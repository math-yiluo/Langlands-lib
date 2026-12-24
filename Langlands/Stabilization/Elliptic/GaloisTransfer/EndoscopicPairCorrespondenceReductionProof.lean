import Langlands.Stabilization.Elliptic.GaloisTransfer.EndoscopicPairCorrespondenceReduction
import Langlands.Stabilization.Elliptic.PairExtensionComparisonProof
import Langlands.Stabilization.Elliptic.StrongRepresentativeTransportProof
import Langlands.Stabilization.Elliptic.StrongRepresentativeDescent
import Langlands.Stabilization.Elliptic.GaloisTransfer.RegularTransferReduction

/-! # Preimages and the outer action on a regular pair fibre -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.GaloisTransfer

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.Parameter
open scoped CategoryTheory.MonObj Pointwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace PairCorrespondence

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {L : MatrixLGroup Gal(AlgebraicClosure F/F)}
local notation "K" => AlgebraicClosure F
local notation "TC" => CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))
local notation "BC" => GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))
local notation "GH" => CommGroupScheme.groupHom

/-- Keep the conjugator visible and allow any representative of the stable class. -/
private def Witness (M : DualModel F G L) (A : GaloisEllipticTriple F L)
    (r : StrongRepresentative F A.H) (p : RegularPair F G) (x : ComplexGL L.n) : Prop :=
  ∃ (f : r.a.torus ≅ p.1.rep.a.torus) (u : TorusDualPoints p.1.rep.a),
    rationalPoints.map (GH f.hom) r.t = p.1.rep.t ∧
    AdmissibleVia M A r.a p.1.rep.a ((TC).mapIso f) x ∧
    x * A.D.s * x⁻¹ = M.embed p.1.rep.a u ∧ toScDual p.1.rep.a u = p.2.val.val

variable {M : DualModel F G L} {A B : GaloisEllipticTriple F L} {p : RegularPair F G}
  {r s : StrongRepresentative F A.H} {x y : ComplexGL L.n}

private theorem comes_iff (z : EndoscopicClasses M A) :
    ComesFrom M A z p ↔ ∃ x, Witness M A z.val.rep p x := by
  constructor
  · rintro ⟨f, x, u, h⟩; exact ⟨x, f, u, h⟩
  · rintro ⟨x, f, u, h⟩; exact ⟨f, x, u, h⟩

private theorem Witness.strong (h : Witness M A r p x) : HasStrongImage M A r := by
  obtain ⟨f, u, hf, ha, -⟩ := h
  refine ⟨p.1.rep.a, (TC).mapIso f, x, ha, ?_⟩
  have he : rationalPoints.map ((BC).map p.1.rep.a.inclusion)
      (rationalPoints.map (GH ((TC).map f.hom))
        (baseChangeSectionHom (algebraBaseMap F K) r.a.torus.toGrp r.t)) =
      baseChangeSectionHom (algebraBaseMap F K) G p.1.rep.element := by
    change (baseChangeSectionHom (algebraBaseMap F K) r.a.torus.toGrp r.t ≫
      ((BC).map (GH f.hom)).hom.hom) ≫ ((BC).map p.1.rep.a.inclusion).hom.hom = _
    rw [← baseChangeSectionHom_naturality, ← baseChangeSectionHom_naturality]
    exact congrArg (fun t => baseChangeSectionHom (algebraBaseMap F K) G
      (rationalPoints.map p.1.rep.a.inclusion t)) hf
  have hc := StrongDescent.isRepresentedBy_baseChange p.1.rep
  rw [← he] at hc
  exact hc

private theorem Witness.parameter (h : Witness M A r p x) :
    ∃ u, PairLift.RealizesParameter M p.1.rep.a A.D x u ∧ toScDual p.1.rep.a u = p.2.val.val := by
  obtain ⟨f, u, -, ha, hs, he⟩ := h
  have hj : ∀ z, x * A.model.embed r.a (dualPullback r.a p.1.rep.a ((TC).map f.hom) z) * x⁻¹ =
      M.embed p.1.rep.a z := ha.2
  refine ⟨u, ⟨ha.1, hs, fun z => ?_, fun σ => ?_⟩, he⟩
  · rw [← hj]
    simpa only [inv_mul_cancel_left, mul_inv_cancel_right, mul_assoc, inv_mul_cancel, mul_one]
      using A.embed_mem_dual r.a (dualPullback r.a p.1.rep.a ((TC).map f.hom) z)
  · obtain ⟨g, hg, hgj⟩ := A.exists_lift_embed r.a σ
    refine ⟨x * g * x⁻¹, ?_, fun z => ?_⟩
    · rw [show x⁻¹ * (x * g * x⁻¹) * x = g by group]; exact hg
    · unfold PairLift.act
      rw [← hj (z.comp _), dualPullback_galois, ← hgj, ← hj z]
      group

private theorem Witness.equivalent {t : StrongRepresentative F B.H}
    (h : Witness M A r p x) (h' : Witness M B t p y) (hG : IsConnectedReductive G) :
    A.toGaloisEllipticDatum.IsIso B.toGaloisEllipticDatum (y⁻¹ * x) := by
  obtain ⟨u, hu, he⟩ := h.parameter
  obtain ⟨v, hv, he'⟩ := h'.parameter
  exact pairExtensionComparison M hG _ _ _ x y u v hu hv (he.trans he'.symm)

omit [NumberField F] in
private theorem inv_point {T T' : CommGroupScheme (Spec (CommRingCat.of F))} (f : T ≅ T')
    {t : rationalPoints T.toGrp} {t' : rationalPoints T'.toGrp}
    (h : rationalPoints.map (GH f.hom) t = t') : rationalPoints.map (GH f.inv) t' = t := by
  rw [← h, rationalPoints.map_apply, rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom,
    show GH f.hom ≫ GH f.inv = 𝟙 _ from congrArg Additive.toMul f.hom_inv_id,
    Grp.id_hom_hom, Category.comp_id]

/-- A conjugator in the dual group of the fixed triple gives geometric conjugacy
of the two representatives. -/
private theorem Witness.stable (h : Witness M A r p x) (h' : Witness M A s p y)
    (hm : x⁻¹ * y ∈ A.D.dual) : r.stable = s.stable := by
  obtain ⟨f, _, hf, ha, -⟩ := h
  obtain ⟨g, _, hg, hb, -⟩ := h'
  let d := ((TC).mapIso f.symm).symm ≪≫ (TC).mapIso g.symm
  have hc : ∃ k, r.a.IsConjugationComparison K s.a k d := by
    apply (A.model.compare r.a s.a d).mpr
    rw [← A.dual_eq] at hm
    refine ⟨x⁻¹ * y, hm, fun z => ?_⟩
    let w := dualPullback p.1.rep.a s.a ((TC).map g.inv) z
    have e₁ : x * A.model.embed r.a (dualPullback r.a s.a d.hom z) * x⁻¹ =
        M.embed p.1.rep.a w := by
      change x * A.model.embed r.a (dualPullback r.a s.a
        ((TC).map f.hom ≫ (TC).map g.inv) z) * x⁻¹ = _
      rw [← dualPullback_comp _ p.1.rep.a]
      exact ha.2 w
    have e₂ : y * A.model.embed s.a z * y⁻¹ = M.embed p.1.rep.a w := by
      have he : dualPullback s.a p.1.rep.a ((TC).map g.hom) w = z := by
        unfold w
        rw [dualPullback_comp, ← Functor.map_comp, g.hom_inv_id, (TC).map_id, dualPullback_id]
      rw [← he]
      exact hb.2 w
    rw [← e₁] at e₂
    calc _ = x⁻¹ * (y * A.model.embed s.a z * y⁻¹) * x := by group
      _ = _ := by rw [e₂]; group
  obtain ⟨k, hk⟩ := hc
  have hpt := conj_baseChange_element p.1.rep r s f.symm g.symm (inv_point f hf) (inv_point g hg) k hk
  exact ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_extendSection_of_conj _ _ k hpt)

/-- For a fixed representative, strong regularity forces the two torus maps
to coincide geometrically. Their matrix quotient belongs to the dual torus. -/
private theorem Witness.rigid (h : Witness M A r p x) (h' : Witness M A r p y) :
    x⁻¹ * y ∈ A.D.dual := by
  obtain ⟨u, hp, -⟩ := h.parameter
  obtain ⟨f, _, hf, ha, -⟩ := h
  obtain ⟨g, _, hg, hb, -⟩ := h'
  obtain ⟨k, hk⟩ := exists_isConjugationComparison M A ha hb
  have hpt := conj_baseChange_element r p.1.rep p.1.rep f g hf hg k hk
  have hi := StrongDescent.inclusion_innerIso_eq p.1.rep p.1.rep 1 k (by simp) hpt
  rw [innerIso_one_hom, Category.comp_id] at hi
  have : Mono ((BC).map p.1.rep.a.inclusion).hom.hom :=
    (StrongDescent.isRepresentedBy_baseChange p.1.rep).1
  let d := ((TC).mapIso f).symm ≪≫ (TC).mapIso g
  have he : GH d.hom = 𝟙 _ := by
    apply StrongDescent.cancel_mono_hom ((BC).map p.1.rep.a.inclusion)
    rw [Category.id_comp]
    unfold Choice.IsConjugationComparison at hk
    exact hk.symm.trans hi
  have he' : d.hom = 𝟙 _ := congrArg Additive.ofMul he
  have ht : x * y⁻¹ ∈ (M.embed p.1.rep.a).range := by
    rw [← (M.isDual p.1.rep.a).2.2.2.1]
    refine ⟨L.dual.mul_mem ha.1 (L.dual.inv_mem hb.1), Subgroup.mem_centralizer_iff.mpr ?_⟩
    rintro _ ⟨z, rfl⟩
    have hconj : x * y⁻¹ * M.embed p.1.rep.a z * (x * y⁻¹)⁻¹ =
        M.embed p.1.rep.a (dualPullback p.1.rep.a p.1.rep.a d.hom z) :=
      admissibleVia_conj M A ha hb z
    rw [he', dualPullback_id] at hconj
    exact (mul_inv_eq_iff_eq_mul.mp hconj).symm
  obtain ⟨z, hz⟩ := ht
  have hd := A.D.dual.inv_mem (hp.2.2.1 z)
  rw [hz, show (x⁻¹ * (x * y⁻¹) * x)⁻¹ = x⁻¹ * y by group] at hd
  exact hd

omit [NumberField F] in
private theorem dual_le (D : ExtensionDatum L) : D.dual ≤ L.dual := fun _ h => D.le h

omit [NumberField F] in
private theorem comm_s (D : ExtensionDatum L) {g : ComplexGL L.n} (h : g ∈ D.dual) :
    D.s * g = g * D.s := by
  have he : g ∈ connectedComponentIn {d | d ∈ L.dual ∧ D.s * d = d * D.s} 1 := by
    rw [← D.dual_eq]; exact h
  exact (connectedComponentIn_subset _ _ he).2

omit [NumberField F] in
private theorem dual_kernel (D : ExtensionDatum L) : D.dual ≤ D.outKernel := by
  intro d hd
  refine ⟨⟨dual_le D hd, ?_, 1, (Endoscopy.Data.center L).one_mem, ?_⟩, d, hd, fun _ _ => rfl⟩
  · exact Subgroup.conjAct_pointwise_smul_eq_self (D.group.le_normalizer hd)
  · rw [← comm_s D hd, mul_inv_cancel_right, one_mul]

omit [NumberField F] in
private theorem restrict_adjust (a : Choice F G) (u v : TorusDualPoints a)
    (h : toScDual a v = 1) : toScDual a (v⁻¹ * u) = toScDual a u := by
  apply MonoidHom.ext
  intro w
  change (toScDual a v w)⁻¹ * toScDual a u w = toScDual a u w
  rw [h, MonoidHom.one_apply, inv_one, one_mul]

/-- Transport along a torus isomorphism with a specified conjugator, accounting
for the central discrepancy between the two parameters. -/
private theorem Witness.move {s : StrongRepresentative F B.H} (h : Witness M A r p x)
    (hG : IsConnectedReductive G) (t : r.a.torus ≅ s.a.torus)
    (ht : rationalPoints.map (GH t.hom) r.t = s.t) {q : ComplexGL L.n} (hq : q ∈ L.dual)
    (hs : ∃ z ∈ Endoscopy.Data.center L, q * A.D.s * q⁻¹ = z * B.D.s)
    (hj : ∀ v, q * A.model.embed r.a (dualPullback r.a s.a ((TC).map t.hom) v) * q⁻¹ =
      B.model.embed s.a v) : Witness M B s p (x * q⁻¹) := by
  obtain ⟨f, u, hf, ha, hu, hk⟩ := h
  obtain ⟨z, hz, hs⟩ := hs
  obtain ⟨ζ, hζ⟩ := center_mem_range M p.1.rep.a hz
  have hζ' : toScDual p.1.rep.a ζ = 1 :=
    (dualModelCentre M hG _ _).mp (hζ.symm ▸ hz)
  let g := t.symm ≪≫ f
  refine ⟨g, ζ⁻¹ * u, ?_, ⟨L.dual.mul_mem ha.1 (L.dual.inv_mem hq), fun v => ?_⟩, ?_, ?_⟩
  · rw [← hf, ← inv_point t ht]
    rfl
  · let w := dualPullback s.a p.1.rep.a ((TC).map g.hom) v
    change x * q⁻¹ * B.model.embed s.a w * (x * q⁻¹)⁻¹ = _
    have hw : dualPullback r.a s.a ((TC).map t.hom) w =
        dualPullback r.a p.1.rep.a ((TC).map f.hom) v := by
      unfold w
      rw [dualPullback_comp, ← Functor.map_comp, show t.hom ≫ g.hom = f.hom by simp [g]]
    rw [← hj, hw]
    convert ha.2 v using 1
    dsimp only
    group
    rfl
  · have hc := Subgroup.mem_centralizer_iff.mp hz.2 (x * q⁻¹)
      (L.dual.mul_mem ha.1 (L.dual.inv_mem hq))
    rw [map_mul, show M.embed p.1.rep.a ζ⁻¹ = (M.embed p.1.rep.a ζ)⁻¹ from map_inv (M.embed p.1.rep.a) ζ,
      hζ, ← hu]
    apply mul_left_cancel (a := z)
    rw [← mul_assoc, ← mul_assoc, ← hc, mul_assoc (x * q⁻¹) z, ← hs]
    group
  · exact (restrict_adjust p.1.rep.a u ζ hζ').trans hk

private theorem Witness.change_rep (h : Witness M A r p x) (hG : IsConnectedReductive G)
    (he : r.stable = s.stable) : ∃ k ∈ A.D.dual, Witness M A s p (x * k) := by
  obtain ⟨t, g, ht, hcmp⟩ := StrongDescent.exists_descent r s he
  obtain ⟨k, hk, hkj⟩ := (A.model.compare r.a s.a ((TC).mapIso t)).mp ⟨g, hcmp⟩
  change k ∈ A.galoisL.dual at hk
  rw [A.dual_eq] at hk
  refine ⟨k, hk, ?_⟩
  have hs : ∃ z ∈ Endoscopy.Data.center L, k⁻¹ * A.D.s * (k⁻¹)⁻¹ = z * A.D.s :=
    ⟨1, (Endoscopy.Data.center L).one_mem, by
      rw [← comm_s A.D (A.D.dual.inv_mem hk), mul_inv_cancel_right, one_mul]⟩
  have hh := h.move (B := A) (s := s) hG t ht (L.dual.inv_mem (dual_le A.D hk)) hs
  rw [inv_inv] at hh
  refine hh fun v => ?_
  change k⁻¹ * A.model.embed r.a (dualPullback r.a s.a ((TC).mapIso t).hom v) * k = _
  rw [← hkj]; group

private theorem Witness.transport (h : Witness M A r p x) (hG : IsConnectedReductive G)
    {e : A.H ≅ B.H} (he : A.Realizes B e y) :
    ∃ (s : StrongRepresentative F B.H) (k : ComplexGL L.n), k ∈ B.D.dual ∧
      Witness M B s p (x * y⁻¹ * k) ∧ s.element = rationalPoints.map e.hom r.element := by
  obtain ⟨t, f, hf, d, hd, hdj⟩ := he.2 r.a
  obtain ⟨hel, hc, hpt⟩ := strongRepresentativeTransport r t e f hf
  let s : StrongRepresentative F B.H := ⟨t, rationalPoints.map (GH f.hom) r.t, hel, hc⟩
  refine ⟨s, d⁻¹, B.D.dual.inv_mem hd, ?_, hpt⟩
  have hq := L.dual.mul_mem (dual_le B.D hd) he.1.1
  have hs : ∃ z ∈ Endoscopy.Data.center L, d * y * A.D.s * (d * y)⁻¹ = z * B.D.s := by
    obtain ⟨z, hz, hs⟩ := he.1.2.2
    have hz' := Subgroup.mem_centralizer_iff.mp hz.2 d (dual_le B.D hd)
    refine ⟨z, hz, ?_⟩
    calc _ = d * (y * A.D.s * y⁻¹) * d⁻¹ := by group
      _ = _ := by rw [hs, ← mul_assoc d z, hz', mul_assoc z d, ← comm_s B.D hd]; group
  rw [mul_assoc x, ← mul_inv_rev]
  apply h.move (B := B) (s := s) hG f rfl hq hs
  intro v
  convert hdj v using 1
  dsimp only
  group
  rfl

variable {z : EndoscopicClasses M A} {w : EndoscopicClasses M B}

private theorem Witness.of_carries (h : Witness M A z.val.rep p x) (hG : IsConnectedReductive G)
    {e : A.H ≅ B.H} (he : A.Realizes B e y) (hw : CarriesClass M A B z w e) :
    ∃ k ∈ B.D.dual, Witness M B w.val.rep p (x * y⁻¹ * k) := by
  obtain ⟨s, k, hk, hs, hpt⟩ := h.transport hG he
  have hstable : s.stable = w.val.rep.stable := by
    unfold StrongRepresentative.stable
    rw [hpt]
    exact hw.2.trans w.val.property.choose_spec.symm
  obtain ⟨k', hk', hs'⟩ := hs.change_rep hG hstable
  exact ⟨k * k', B.D.dual.mul_mem hk hk', by rwa [← mul_assoc]⟩

private theorem Witness.exists_image (h : Witness M A z.val.rep p x) (hG : IsConnectedReductive G)
    {e : A.H ≅ B.H} (he : A.Realizes B e y) :
    ∃ w : PairFibre M B p, CarriesClass M A B z w.val e := by
  obtain ⟨s, k, hk, hs, hpt⟩ := h.transport hG he
  let c : StrongClass F B.H := ⟨s.stable, s, rfl⟩
  obtain ⟨d, _, hd⟩ := hs.change_rep (s := c.rep) hG c.property.choose_spec.symm
  let w : EndoscopicClasses M B := ⟨c, hd.strong⟩
  refine ⟨⟨w, (comes_iff w).mpr ⟨_, hd⟩⟩, ⟨y, he⟩, ?_⟩
  change _ = s.stable
  rw [← hpt]; rfl

/-- Any second preimage comes by transport along a realizing isomorphism. -/
private theorem Witness.carries (h : Witness M A z.val.rep p x)
    (h' : Witness M B w.val.rep p y) (hG : IsConnectedReductive G)
    {e : A.H ≅ B.H} (he : A.Realizes B e (y⁻¹ * x)) : CarriesClass M A B z w e := by
  obtain ⟨s, k, hk, hs, hpt⟩ := h.transport hG he
  have hm : (x * (y⁻¹ * x)⁻¹ * k)⁻¹ * y ∈ B.D.dual := by
    rw [show (x * (y⁻¹ * x)⁻¹ * k)⁻¹ * y = k⁻¹ by group]
    exact B.D.dual.inv_mem hk
  refine ⟨⟨_, he⟩, ?_⟩
  rw [← hpt]
  exact (hs.stable h' hm).trans w.val.property.choose_spec

private theorem Witness.unique (h : Witness M A z.val.rep p x) (hG : IsConnectedReductive G)
    {e e' : A.H ≅ B.H} {y' : ComplexGL L.n} (he : A.Realizes B e y) (he' : A.Realizes B e' y')
    (hw : CarriesClass M A B z w e) (hw' : CarriesClass M A B z w e') :
    y' * y⁻¹ ∈ B.D.outKernel := by
  obtain ⟨k, hk, h₁⟩ := h.of_carries hG he hw
  obtain ⟨k', hk', h₂⟩ := h.of_carries hG he' hw'
  have hm := B.D.dual.mul_mem (B.D.dual.mul_mem hk' (h₂.rigid h₁)) (B.D.dual.inv_mem hk)
  apply dual_kernel B.D
  convert hm using 1
  group

private theorem stable_inner {e e' : A.H ≅ B.H} (he : A.InnerRelated B e e')
    (r : StrongRepresentative F A.H) :
    ConjClasses.mk (extendSection F B.H K (rationalPoints.map e.hom r.element)) =
      ConjClasses.mk (extendSection F B.H K (rationalPoints.map e'.hom r.element)) := by
  obtain ⟨g, hg⟩ := he
  apply ConjClasses.mk_eq_mk_iff_isConj.mpr
  apply isConj_extendSection_of_conj _ _ g
  rw [rationalPoints.map_apply, rationalPoints.map_apply, baseChangeSectionHom_naturality,
    baseChangeSectionHom_naturality, hg, Grp.comp_hom_hom, ← Category.assoc,
    comp_innerIso_hom, constantPoint_self]

private theorem class_ext {w w' : EndoscopicClasses M B} {e e' : A.H ≅ B.H}
    (he : A.InnerRelated B e e') (hw : CarriesClass M A B z w e)
    (hw' : CarriesClass M A B z w' e') : w = w' := by
  apply Subtype.ext
  apply Subtype.ext
  exact hw.2.symm.trans ((stable_inner he z.val.rep).trans hw'.2)

private theorem out_eq (y y' : A.D.aut) :
    (QuotientGroup.mk y : A.D.Out) = QuotientGroup.mk y' ↔
      y'.val * y.val⁻¹ ∈ A.D.outKernel := by
  rw [eq_comm, QuotientGroup.eq_iff_div_mem, div_eq_mul_inv]
  rfl

/-- Comparison with a fixed preimage, using only realization, comparison of
realizations and finiteness for the given datum. -/
theorem of_comparison (M : DualModel F G L) (hG : IsConnectedReductive G) (p : RegularPair F G)
    (A : GaloisEllipticTriple F L) (z : EndoscopicClasses M A) (hz : ComesFrom M A z p)
    (hfin : Finite A.D.Out)
    (hcmp : ∀ B : GaloisEllipticTriple F L,
      (∀ y, A.toGaloisEllipticDatum.IsIso B.toGaloisEllipticDatum y → ∃ e, A.Realizes B e y) ∧
      ∀ e e' y y', A.Realizes B e y → A.Realizes B e' y' →
        (A.InnerRelated B e e' ↔ y' * y⁻¹ ∈ B.D.outKernel)) :
    (∀ (B : GaloisEllipticTriple F L) (w : EndoscopicClasses M B),
      (ComesFrom M B w p ↔ ∃ e, CarriesClass M A B z w e) ∧
      ∀ e e', CarriesClass M A B z w e → CarriesClass M A B z w e' → A.InnerRelated B e e') ∧
    Finite A.D.Out ∧ Finite (PairFibre M A p) ∧
    Nat.card (PairFibre M A p) = Nat.card A.D.Out ∧
    ∃ φ : A.D.Out ≃ PairFibre M A p, ∀ u w, φ u = w ↔ OuterTransport M A z w.val u := by
  obtain ⟨x, h⟩ := (comes_iff z).mp hz
  have forward (B : GaloisEllipticTriple F L) (w : EndoscopicClasses M B)
      (hw : ComesFrom M B w p) : ∃ e, CarriesClass M A B z w e := by
    obtain ⟨y, h'⟩ := (comes_iff w).mp hw
    obtain ⟨e, he⟩ := (hcmp B).1 _ (h.equivalent h' hG)
    exact ⟨e, h.carries h' hG he⟩
  refine ⟨?_, hfin, ?_⟩
  · intro B w
    refine ⟨⟨forward B w, ?_⟩, ?_⟩
    · rintro ⟨e, hw⟩
      obtain ⟨y, he⟩ := hw.1
      obtain ⟨k, _, hk⟩ := h.of_carries hG he hw
      exact (comes_iff w).mpr ⟨_, hk⟩
    · intro e e' hw hw'
      obtain ⟨y, he⟩ := hw.1
      obtain ⟨y', he'⟩ := hw'.1
      exact ((hcmp B).2 _ _ _ _ he he').mpr (h.unique hG he he' hw hw')
  have total (u : A.D.Out) : ∃ w : PairFibre M A p, OuterTransport M A z w.val u := by
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective u
    obtain ⟨e, he⟩ := (hcmp A).1 y.val y.property
    obtain ⟨w, hw⟩ := h.exists_image (z := z) hG he
    exact ⟨w, y, hy, e, he, hw⟩
  choose f hf using total
  have graph (u : A.D.Out) (w : PairFibre M A p) :
      f u = w ↔ OuterTransport M A z w.val u := by
    constructor
    · rintro rfl
      exact hf u
    · rintro ⟨y', hy', e', he', hw'⟩
      obtain ⟨y, hy, e, he, hw⟩ := hf u
      have hk := (out_eq (A := A) y y').mp (hy.trans hy'.symm)
      exact Subtype.ext (class_ext (((hcmp A).2 _ _ _ _ he he').mpr hk) hw hw')
  have inj : Function.Injective f := by
    intro u u' hu
    obtain ⟨y, hy, e, he, hw⟩ := hf u
    obtain ⟨y', hy', e', he', hw'⟩ := (graph u' (f u)).mp hu.symm
    exact hy.symm.trans (((out_eq (A := A) y y').mpr (h.unique hG he he' hw hw')).trans hy')
  have surj : Function.Surjective f := by
    intro w
    obtain ⟨e, hw⟩ := forward A w.val w.property
    obtain ⟨y, he⟩ := hw.1
    let a : A.D.aut := ⟨y, he.1⟩
    exact ⟨QuotientGroup.mk a, (graph _ _).mpr ⟨a, rfl, e, he, hw⟩⟩
  let φ := Equiv.ofBijective f ⟨inj, surj⟩
  exact ⟨Finite.of_equiv _ φ, Nat.card_congr φ.symm, φ, graph⟩

end PairCorrespondence

/-- The regular pair correspondence from the comparison of Galois triples. -/
theorem endoscopicPairCorrespondenceReduction : EndoscopicPairCorrespondenceReductionStatement := by
  intro hT F _ _ G L M hqs _ p A z hz
  obtain ⟨hfin, hcmp⟩ := hT hqs ⟨M⟩
  exact PairCorrespondence.of_comparison M hqs.isConnectedReductive p A z hz
    (hfin A.toGaloisEllipticDatum).1 (hcmp A)

end Langlands.Stabilization.Elliptic.GaloisTransfer
