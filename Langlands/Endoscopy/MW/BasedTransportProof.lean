import Langlands.Endoscopy.MW.BasedTransport

/-! # Functoriality of transport in based coordinates -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Endoscopy.MW

universe u

section Split
variable {k : Type u} [Field k] {G H J : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]
  {p : SplitPinning G} {q : SplitPinning H} {r : SplitPinning J}
  {E F : G ≅ H} {D : H ≅ J} {e f : RootPairing.Equiv p.rootDatum q.rootDatum}
  {d : RootPairing.Equiv q.rootDatum r.rootDatum}

theorem basedTransport_induces (p : SplitPinning G) (q : SplitPinning H) (E : G ≅ H) :
    InducesBased p q E (basedTransport p q E) := by
  let h := p.exists_inner_comp_based q E
  let A := E ≪≫ H.innerIso h.choose
  have hAE : IsFppfInnerEquivalent A E := by
    simpa only [A, IsFppfInnerEquivalent, Iso.trans_assoc, Iso.symm_symm_eq] using
      (isFppfLocallyInner_innerIso _ h.choose).transport E.symm
  exact ⟨A, h.choose_spec.choose, hAE, h.choose_spec.choose_spec.choose_spec⟩

namespace InducesBased

theorem change (he : InducesBased p q E e) (h : IsFppfInnerEquivalent E F) :
    InducesBased p q F e := by
  obtain ⟨A, t, ha, ht⟩ := he
  exact ⟨A, t, ha.trans h, ht⟩

theorem comp (hf : InducesBased q r D d) (he : InducesBased p q E e) :
    InducesBased p r (E ≪≫ D) (d.comp e) := by
  obtain ⟨A, t, ha, ht, hw, hb⟩ := he
  obtain ⟨B, s, hB, hs, hv, hc⟩ := hf
  refine ⟨A ≪≫ B, t ≪≫ s, ha.comp hB, ?_, ?_, fun i => (hb i).trans (hc _)⟩
  · rw [Iso.trans_hom, ← Category.assoc, ht, Category.assoc, hs, ← Category.assoc]
    rfl
  · intro χ
    change d.weightMap (e.weightMap χ) = (s.inv ≫ t.inv) ≫ χ
    rw [hv, hw, Category.assoc]

theorem symm (he : InducesBased p q E e) :
    InducesBased q p E.symm (RootPairing.Equiv.symm _ _ e) := by
  obtain ⟨A, t, ha, ht, hw, hb⟩ := he
  refine ⟨A.symm, t.symm, ha.inv, ?_, ?_, ?_⟩
  · rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, ht, ← Category.assoc]
    change q.inclusion = CommGroupScheme.groupHom (t.inv ≫ t.hom) ≫ q.inclusion
    rw [Iso.inv_hom_id]
    exact (Category.id_comp _).symm
  · intro χ
    change e.weightEquiv.symm χ = t.hom ≫ χ
    apply e.weightEquiv.injective
    rw [LinearEquiv.apply_symm_apply]
    change χ = e.weightMap (t.hom ≫ χ)
    rw [hw, Iso.inv_hom_id_assoc]
  · intro i
    change i ∈ q.base.support ↔ e.indexEquiv.symm i ∈ p.base.support
    rw [hb, Equiv.apply_symm_apply]

theorem trivial {A : G ≅ G} {a : p.rootDatum.Aut}
    (ha : InducesBased p p A a) (hA : IsFppfLocallyInner A) : a = 1 := by
  obtain ⟨B, t, hB, ht, hw, hb⟩ := ha
  have hi : IsFppfLocallyInner B := by
    unfold IsFppfInnerEquivalent at hB
    simpa only [Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl] using hB.trans hA
  exact p.eq_one_of_weyl_of_based a (p.mem_weylGroup_of_locallyInner B t ht a hw hi) hb

theorem unique (he : InducesBased p q E e) (hf : InducesBased p q E f) : e = f := by
  have h := (hf.symm.comp he).trivial (IsFppfInnerEquivalent.refl E)
  apply StarActionIndependence.equiv_ext_of_weightMap
  intro χ
  have hx := congrArg (fun a : p.rootDatum.Aut => a.weightMap χ) h
  change f.weightEquiv.symm (e.weightMap χ) = χ at hx
  exact (LinearEquiv.symm_apply_eq f.weightEquiv).mp hx

end InducesBased

theorem inducesBased_iff : InducesBased p q E e ↔ e = basedTransport p q E :=
  ⟨fun h => h.unique (basedTransport_induces p q E), fun h => h.symm ▸ basedTransport_induces p q E⟩

theorem basedTransport_inner (p : SplitPinning G) (q : SplitPinning H)
    (h : IsFppfInnerEquivalent E F) : basedTransport p q E = basedTransport p q F :=
  inducesBased_iff.mp ((basedTransport_induces p q E).change h)

theorem basedTransport_comp (p : SplitPinning G) (q : SplitPinning H) (r : SplitPinning J)
    (E : G ≅ H) (D : H ≅ J) :
    basedTransport p r (E ≪≫ D) = (basedTransport q r D).comp (basedTransport p q E) :=
  (inducesBased_iff.mp ((basedTransport_induces q r D).comp (basedTransport_induces p q E))).symm

end Split

attribute [local instance] affine

theorem basedTransport_star {k K : Type u} [Field k] [Field K] [Algebra k K]
    {G H : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (d : GaloisPinningData k K G) (d' : GaloisPinningData k K H)
    (E : (GroupScheme.baseChange (algebraBaseMap k K)).obj G ≅
      (GroupScheme.baseChange (algebraBaseMap k K)).obj H)
    (hE : InnerGalois E) (σ : K ≃ₐ[k] K) :
    let e := basedTransport d.toSplitPinning d'.toSplitPinning E
    e.comp (d.starAction σ).val = (d'.starAction σ).val.comp e := by
  obtain ⟨A, t, ha, ht, hw, hb⟩ := basedTransport_induces d.toSplitPinning d'.toSplitPinning E
  apply InnerFormStarForward.starAction_intertwine d d' A t ht _ hw hb σ
  exact ha.trans ((hE σ).trans
    ((ha.pullIso (galoisBaseMap k K σ) (galoisBaseMap_over k K σ)).symm))

theorem basedTransport_spec : BasedTransportStatement.{u} := by
  refine ⟨?_, fun d d' E hE => basedTransport_star d d' E hE⟩
  intro k _ G H _ _ p q E
  exact ⟨fun _ => inducesBased_iff, fun _ => basedTransport_inner p q,
    (basedTransport_induces p p (Iso.refl G)).trivial (IsFppfLocallyInner.refl G),
    fun r D => basedTransport_comp p q r E D⟩

end Langlands.Endoscopy.MW
