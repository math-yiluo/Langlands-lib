import Langlands.Stabilization.Local.WeightedPadic.TwistedSliceChart
import Langlands.Endoscopy.Transfer.FixedSlice
import Langlands.Endoscopy.SimultaneousTransfer.SemisimpleSlice
import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryProjectionBasic
import Langlands.TraceFormula.Local.RaoLogarithmProof
import Langlands.TraceFormula.Local.TwistedCentralizerReductiveProof
import Langlands.GroupScheme.Unipotent.CharZeroConnectedProof
import Langlands.BaseChange.TwistedCharacter.Saturation

/-! # The translated semisimple slice and its principal chart -/

noncomputable section
open Set Topology CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj
namespace Langlands.Stabilization.Local.WeightedPadic.SliceTopology
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.Weighted
open Endoscopy.Transfer.Exponential Endoscopy.Transfer.Descent GeometricTransfer
open Langlands.AlgebraicGeometry.PointTopology TraceFormula.Local
open scoped Endoscopy.SimultaneousTransfer.PointInstances GroupScheme.Lie.FieldLie
  Endoscopy.Weighted.RationalLie Endoscopy.LieKernel.Instances

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] {J G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- A unipotent of the full centralizer belongs to the neutral component. -/
lemma neutral_unipotent [CharZero F] {θ : G ≅ G} {p : rationalPoints G}
    (m : SemisimpleModel θ p) (hm : IsClosedSubgroup m.i) (z : rationalPoints G)
    (hz : z ∈ (rationalTwist θ).centralizer p) (hu : unipotentPoint z) :
    z ∈ neutralPoints m.i := by
  rw [← (schemeCentralizer G θ p m.Z m.i m.represents).1] at hz
  obtain ⟨w,rfl⟩ := hz
  obtain ⟨n,ρ,hρ⟩ := affineLinearEmbeddingStatement F G inferInstance inferInstance
  have hnil : IsNilpotent (((ρ.restrict m.i).rationalMatrix w : Matrix (Fin n) (Fin n) F) - 1) := by
    rw [MatrixRepresentation.rationalMatrix_restrict]
    exact hu n ρ
  obtain ⟨U,i,hi,hU,v,hv⟩ := RaoLog.exists_subgroup (ρ.restrict m.i) (hm.comp hρ) w hnil
  have : ConnectedSpace U.X.left := charZeroUnipotentConnected F U hi.isAffineHom
    hi.locallyOfFiniteType hU
  refine ⟨rationalPoints.map (IdentityComponent.factor m.Z i) v, ?_⟩
  rw [← hv]
  simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
  rw [← Grp.comp_hom_hom, ← Grp.comp_hom_hom, IdentityComponent.factor_identityComponentι_assoc,
    Grp.comp_hom_hom]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffine G.X.left]

/-- Twisted conjugation with the semisimple base translated to the identity. -/
def translated (θ : G ≅ G) (p : rationalPoints G) : Action (rationalPoints G) (rationalPoints G) where
  act q := (rationalTwist θ).conj q.1 (q.2 * p) * p⁻¹
  continuous := by
    have ht : Continuous (rationalPoints.map θ.hom) := continuous_rationalPointMap F θ.hom.hom.hom
    exact ((continuous_fst.inv.mul (continuous_snd.mul continuous_const)).mul
      (ht.comp continuous_fst)).mul continuous_const
  one x := by
    change (1 : rationalPoints G)⁻¹ * (x * p) * rationalPoints.map θ.hom 1 * p⁻¹ = x
    simp
  mul g h x := by rw [TwistedSpace.conj_mul, inv_mul_cancel_right]

omit [IsAffineHom G.X.hom] in
lemma restore (θ : G ≅ G) (p g z : rationalPoints G) :
    (translated θ p).act (g,z) * p = (rationalTwist θ).conj g (z * p) := by
  exact inv_mul_cancel_right _ _

omit [IsAffineHom G.X.hom] in
lemma translated_centralizer (θ : G ≅ G) (p g : rationalPoints G)
    (hg : g ∈ (rationalTwist θ).centralizer p) (z : rationalPoints G) :
    (translated θ p).act (g,z) = g⁻¹ * z * g := by
  change g⁻¹ * p * rationalPoints.map θ.hom g = p at hg
  rw [mul_assoc, inv_mul_eq_iff_eq_mul] at hg
  change g⁻¹ * (z * p) * rationalPoints.map θ.hom g * p⁻¹ = _
  simp only [mul_assoc]
  rw [← mul_assoc p, hg, mul_inv_cancel_right]

omit [IsAffineHom G.X.hom] in
lemma translated_forward (θ : G ≅ G) (p g z : rationalPoints G) :
    (Homeomorph.mulRight p) ((translated θ p).act (g⁻¹,z)) =
      BaseChange.twistedConjugationHomeomorph (rationalPoints.map θ.hom) g
        ((Homeomorph.mulRight p) z) := by
  change (translated θ p).act (g⁻¹,z) * p = _
  rw [restore]
  change g⁻¹⁻¹ * (z * p) * rationalPoints.map θ.hom g⁻¹ = _
  rw [inv_inv,map_inv]
  rfl

variable [IsAffineHom J.X.hom] [IsAffine J.X.left] [LocallyOfFiniteType J.X.hom]

lemma good_piece [CharZero F] (fixed : FixedSliceStatement.{0}) (small : SmallInvariantChartStatement.{0})
    (red : IsConnectedReductive G) {θ : G ≅ G} (order : FiniteGeometricOuterOrder θ)
    {p : rationalPoints G} (m : SemisimpleModel θ p)
    (j : J ⟶ G) (hj : IsClosedSubgroup j) (hJ : IsConnectedReductive J)
    (chart : Nonempty (Chart (Iso.refl J)))
    (le : (rationalPoints.map j).range ≤ (rationalTwist θ).centralizer p)
    (fin : Finite (((rationalTwist θ).centralizer p) ⧸
      (rationalPoints.map j).range.subgroupOf ((rationalTwist θ).centralizer p)))
    (lift : ∀ z ∈ (rationalTwist θ).centralizer p, unipotentPoint z → z ∈ (rationalPoints.map j).range) :
    let a := translated θ p
    let C := (rationalTwist θ).centralizer p
    ∃ P : Piece C j,
      (∀ x ∈ range P.e, ∀ g, a.act (g, x) ∈ range P.e → g ∈ C) ∧
      (IsOpenMap fun q : rationalPoints G × P.U => a.act (q.1, P.e q.2)) ∧
      IsClosed (a.tube (range P.e)) := by
  intro a C
  have : IsClosedImmersion j.hom.hom.left := hj
  have emb : IsClosedEmbedding (rationalPoints.map j) := isClosedEmbedding_rationalPointMap F j.hom.hom
  have pieces := fun {W : Set (rationalPoints G)} (hw : W ∈ 𝓝 1) =>
    exists_piece small C j hj hJ chart emb le fin lift hw
  obtain ⟨W,ho,h1,hinv,htr,hbound⟩ := fixed F G θ p m red order
  obtain ⟨B,hB⟩ := pieces (ho.mem_nhds h1)
  obtain ⟨R,hR,hBR⟩ := B.relative
  have hBC : range B.e ⊆ C := hBR ▸ inter_subset_left
  have hBW : range B.e ⊆ W := by
    intro x hx
    obtain ⟨c,hc,h⟩ := hB x hx
    simpa only [inv_inv, mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left] using
      hinv c⁻¹ (C.inv_mem hc) _ h
  have stable (P : Piece C j) : ∀ c ∈ C, ∀ z ∈ range P.e, a.act (c,z) ∈ range P.e := by
    intro c hc z hz
    rw [show a.act _ = _ from translated_centralizer θ p c hc z]
    exact P.stable c hc z hz
  have bound : a.bounded C (range B.e) := by
    intro K hK
    obtain ⟨T,ht,h⟩ := hbound C (schemeCentralizer G θ p m.Z m.i m.represents).2.1 _
      (hK.image (Homeomorph.mulRight p).continuous)
    refine ⟨T,ht,fun z hz g hg => h _ (hBW hz) (hBC hz) g ?_⟩
    exact ⟨_,hg,restore θ p g z⟩
  have transport (x) (hx : x ∈ range B.e) (g) (hg : a.act (g,x) ∈ range B.e) : g ∈ C :=
    htr x (hBW hx) (hBC hx) _ (hBW hg) (hBC hg) g (restore θ p g x).symm
  have h1R : (1 : rationalPoints G) ∈ R := (show 1 ∈ (C : Set _) ∩ R from hBR ▸ B.one).2
  have h1T : 1 ∈ interior (a.tube (range B.e)) := by
    have ht : Tendsto (fun x => x * p) (𝓝 (1 : rationalPoints G)) (𝓝 p) := by
      simpa only [one_mul] using
        (show Continuous (fun x => x * p) from continuous_id.mul continuous_const).tendsto 1
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [ht.eventually (m.near red order (hR.mem_nhds h1R))] with y hy
    obtain ⟨z,hz,hc,g,hg⟩ := hy
    refine ⟨(g,z), ⟨trivial,show z ∈ range B.e by rw [hBR]; exact ⟨hc,hz⟩⟩,?_⟩
    exact mul_right_cancel ((restore θ p g z).trans hg)
  obtain ⟨P,hP⟩ := pieces (inter_mem (hR.mem_nhds h1R) (isOpen_interior.mem_nhds h1T))
  have sub (x) (hx : x ∈ range P.e) : x ∈ range B.e ∧ x ∈ interior (a.tube (range B.e)) := by
    obtain ⟨c,hc,h,ht⟩ := hP x hx
    have hcx := P.stable c hc x hx
    have hxc : c⁻¹ * x * c ∈ C := by rw [(P.relative.choose_spec).2] at hcx; exact hcx.1
    have hb : c⁻¹ * x * c ∈ range B.e := by rw [hBR]; exact ⟨hxc,h⟩
    have eq : a.act (c⁻¹, c⁻¹ * x * c) = x := by
      rw [show a.act _ = _ from translated_centralizer θ p c⁻¹ (C.inv_mem hc) _]
      simp [mul_assoc]
    exact ⟨eq ▸ stable B _ (C.inv_mem hc) _ hb, eq ▸ a.mem_interior_tube ht c⁻¹⟩
  obtain ⟨D,hd,he⟩ := P.relative
  have incl : range P.e ⊆ range B.e := fun _ h => (sub _ h).1
  have ep : range P.e = range B.e ∩ D := by
    apply Set.Subset.antisymm (subset_inter incl (he ▸ inter_subset_right))
    rw [he]
    exact fun _ h => ⟨hBC h.1,h.2⟩
  refine ⟨P,fun _ h g hg => transport _ (incl h) g (incl hg),
    a.open_chart C B.embedding.isClosed_range (stable B) bound transport P.embedding.isEmbedding
      hd ep (fun _ h => (sub _ h).2), a.closed_tube C P.embedding.isClosed_range (stable P) ?_⟩
  intro K hK
  obtain ⟨T,hT,h⟩ := bound K hK
  exact ⟨T,hT,fun z hz => h z (incl hz)⟩

end Langlands.Stabilization.Local.WeightedPadic.SliceTopology
