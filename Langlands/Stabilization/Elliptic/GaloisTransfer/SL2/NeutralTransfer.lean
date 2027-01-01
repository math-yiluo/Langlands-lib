import Langlands.Stabilization.Elliptic.GaloisTransfer.PrincipalTriple
import Langlands.Stabilization.Elliptic.GaloisTransfer.SL2.Transfer
import Langlands.Stabilization.Elliptic.SL2.StrongIndex
import Langlands.Stabilization.Elliptic.SL2.DualProof
import Langlands.Stabilization.Elliptic.SL2.RealizationProof
import Langlands.Stabilization.Elliptic.GaloisTransfer.EndoscopicPairCorrespondence
import Langlands.Covering.BrylinskiDeligne.SplitK2CoverRankOne
import Langlands.GroupScheme.IntegralModel.SimplyConnectedCoverModelReduction

/-! # The identity triple of `SL₂` and the transfer of the unit -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.GaloisTransfer.SL2

open _root_.Langlands.Stabilization.Elliptic.SL2
  hiding NeutralTransfer TorusTransfer TransferIndex TransferStatement

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.Parameter Endoscopy.Data
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type} [Field F] [NumberField F]

/-- A choice for a group isomorphic to `SL₂` whose derived subgroup and simply connected
cover are `SL₂` itself, embedded by the isomorphism. -/
def coverChoice {H : GroupScheme (Spec (CommRingCat.of F))} (φ : group F ≅ H)
    (hH : IsConnectedReductive H) (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (i : T.toGrp ⟶ H) (hi : IsMaximalTorus i) : Choice F H where
  torus := T
  inclusion := i
  isMaximal := hi
  derived := group F
  cover := group F
  derivedInclusion := 𝟙 _ ≫ φ.hom
  covering := 𝟙 _
  isCover :=
    { isConnectedReductive := hH
      isDerivedSubgroup :=
        (SpecialLinear.isSimplyConnectedDerivedCover_id (Fin 2) F).isDerivedSubgroup
          |>.comp_iso_via_comap φ
      isSimplyConnectedCover :=
        (SpecialLinear.isSimplyConnectedDerivedCover_id (Fin 2) F).isSimplyConnectedCover }

omit [NumberField F] in
theorem isIso_scToTorus_coverChoice {H : GroupScheme (Spec (CommRingCat.of F))}
    (φ : group F ≅ H) (hH : IsConnectedReductive H)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ H) (hi : IsMaximalTorus i) :
    IsIso (coverChoice φ hH T i hi).scToTorus :=
  isIso_scToTorus_of_isIso _ (by
    change IsIso (𝟙 (group F) ≫ 𝟙 (group F) ≫ φ.hom)
    infer_instance)

/-- The chosen representative of a strong class lies in that class. -/
theorem _root_.Langlands.Stabilization.Elliptic.StrongClass.rep_stable
    {G : GroupScheme (Spec (CommRingCat.of F))} (s : StrongClass F G) :
    s.rep.stable = s.geometric :=
  s.property.choose_spec

omit [NumberField F] in
/-- Every elliptic trace has a torus point above it. -/
theorem exists_tr {p : ∀ E : Quadratics F, Presentation E} (I : TraceIndex p)
    (t : EllipticTrace F) : ∃ v : TorusPoints p, I.tr v = t := by
  have h : 0 < Nat.card {v : TorusPoints p // I.tr v = t} := by
    rw [I.card t]
    norm_num
  obtain ⟨⟨v, hv⟩⟩ := (Nat.card_pos_iff.mp h).1
  exact ⟨v, hv⟩

/-- A choice whose torus is isomorphic to the torus of a strongly regular elliptic
representative of `SL₂` is elliptic as soon as its cover maps isomorphically onto the
derived subgroup over the torus. -/
theorem isEllipticTorus_of_stable (hS : StrongIndexStatement)
    {p : ∀ E : Quadratics F, Presentation E} (I : TraceIndex p)
    (r : StrongRepresentative F (group F)) (hr : ∃ t, r.stable = I.cl t)
    {H : GroupScheme (Spec (CommRingCat.of F))} (a : Choice F H) (u : a.torus ≅ r.a.torus)
    (h : IsIso a.scToTorus) : IsEllipticTorus a := by
  obtain ⟨t, ht⟩ := hr
  obtain ⟨⟨E, z⟩, hz⟩ := exists_tr I t
  have hrz : r.stable = geometric z.val := by
    rw [ht, ← hz, I.cl_spec]
  obtain ⟨⟨v⟩, -⟩ := (hS F p I).2.2 E z r hrz
  let : Fact (¬ IsSquare (p E).d) := ⟨(p E).nonsquare⟩
  exact (normOne_kottwitzGroup F (p E).d a (u ≪≫ v) h).1

/-- The Kottwitz group of a strongly regular elliptic representative of `SL₂` has a
nontrivial element. -/
theorem exists_kottwitz_ne_one (hS : StrongIndexStatement)
    {p : ∀ E : Quadratics F, Presentation E} (I : TraceIndex p)
    (r : StrongRepresentative F (group F)) (hr : ∃ t, r.stable = I.cl t) :
    ∃ κ : kottwitzGroup r.a, κ ≠ 1 := by
  obtain ⟨t, ht⟩ := hr
  obtain ⟨⟨E, z⟩, hz⟩ := exists_tr I t
  have hrz : r.stable = geometric z.val := by
    rw [ht, ← hz, I.cl_spec]
  obtain ⟨-, hcard⟩ := (hS F p I).2.2 E z r hrz
  obtain ⟨x, y, hxy, -⟩ := Nat.card_eq_two_iff.mp hcard
  by_cases hx : x = 1
  · exact ⟨y, fun hy => hxy (hx.trans hy.symm)⟩
  · exact ⟨x, hx⟩

/-- The strongly regular representative of `H` obtained from one of `SL₂` through an
isomorphism, with the cover data of `coverChoice`. -/
def transportRep (hS : StrongIndexStatement) {p : ∀ E : Quadratics F, Presentation E}
    (I : TraceIndex p) {H : GroupScheme (Spec (CommRingCat.of F))} (φ : group F ≅ H)
    (hH : IsConnectedReductive H) (r : StrongRepresentative F (group F))
    (hr : ∃ t, r.stable = I.cl t) : StrongRepresentative F H :=
  r.transport φ (coverChoice φ hH r.a.torus (r.a.inclusion ≫ φ.hom) (r.a.isMaximal.comp_iso φ))
    (isEllipticTorus_of_stable hS I r hr _ (Iso.refl _)
      (isIso_scToTorus_coverChoice φ hH r.a.torus (r.a.inclusion ≫ φ.hom)
        (r.a.isMaximal.comp_iso φ)))

theorem transportRep_element (hS : StrongIndexStatement) {p : ∀ E : Quadratics F, Presentation E}
    (I : TraceIndex p) {H : GroupScheme (Spec (CommRingCat.of F))} (φ : group F ≅ H)
    (hH : IsConnectedReductive H) (r : StrongRepresentative F (group F))
    (hr : ∃ t, r.stable = I.cl t) :
    (transportRep hS I φ hH r hr).element = rationalPoints.map φ.hom r.element :=
  r.transport_element φ _ _

theorem transportRep_stable (hS : StrongIndexStatement) {p : ∀ E : Quadratics F, Presentation E}
    (I : TraceIndex p) {H : GroupScheme (Spec (CommRingCat.of F))} (φ : group F ≅ H)
    (hH : IsConnectedReductive H) (r : StrongRepresentative F (group F))
    (hr : ∃ t, r.stable = I.cl t) :
    (transportRep hS I φ hH r hr).stable = GeometricClass.map φ.hom r.stable :=
  r.stable_transport φ _ _

variable {L : MatrixLGroup Gal(AlgebraicClosure F/F)}

/-- The class of a triple isomorphic to the identity triple that is carried by a strongly
regular elliptic class of `SL₂`. -/
def neutralClass (hS : StrongIndexStatement) {p : ∀ E : Quadratics F, Presentation E}
    (I : TraceIndex p) (M : DualModel F (group F) L) {B : GaloisEllipticTriple F L}
    {φ : group F ≅ B.H} {x : ComplexGL L.n}
    (hR : (principalTriple M isQuasiSplit_group).Realizes B φ x)
    (s : StrongClass F (group F)) (hs : ∃ t, s.geometric = I.cl t) : EndoscopicClasses M B :=
  ⟨⟨(transportRep hS I φ B.quasiSplit.isConnectedReductive s.rep
      (by rw [s.rep_stable]; exact hs)).stable, _, rfl⟩,
    hasStrongImage_of_realizes M isQuasiSplit_group B φ x hR _⟩

theorem neutralClass_geometric (hS : StrongIndexStatement)
    {p : ∀ E : Quadratics F, Presentation E} (I : TraceIndex p) (M : DualModel F (group F) L)
    {B : GaloisEllipticTriple F L} {φ : group F ≅ B.H} {x : ComplexGL L.n}
    (hR : (principalTriple M isQuasiSplit_group).Realizes B φ x)
    (s : StrongClass F (group F)) (hs : ∃ t, s.geometric = I.cl t) :
    (neutralClass hS I M hR s hs).val.geometric = classVia φ s.rep.element := by
  change ConjClasses.mk (extendSection F B.H (AlgebraicClosure F)
    (transportRep hS I φ B.quasiSplit.isConnectedReductive s.rep _).element) = _
  rw [transportRep_element]
  rfl

theorem neutralClass_map (hS : StrongIndexStatement)
    {p : ∀ E : Quadratics F, Presentation E} (I : TraceIndex p) (M : DualModel F (group F) L)
    {B : GaloisEllipticTriple F L} {φ : group F ≅ B.H} {x : ComplexGL L.n}
    (hR : (principalTriple M isQuasiSplit_group).Realizes B φ x)
    (s : StrongClass F (group F)) (hs : ∃ t, s.geometric = I.cl t) :
    (neutralClass hS I M hR s hs).val.geometric = GeometricClass.map φ.hom s.geometric := by
  change (transportRep hS I φ B.quasiSplit.isConnectedReductive s.rep _).stable = _
  rw [transportRep_stable, s.rep_stable]

theorem simplyConnected_of_strongIndex (hS : StrongIndexStatement)
    {p : ∀ E : Quadratics F, Presentation E} (I : TraceIndex p) (a : Choice F (group F)) :
    IsSimplyConnected a.derived :=
  ((hS F p I).2.1 a).1

/-- The transported class comes from the pair of the original class and the unit. -/
theorem comesFrom_neutralClass (hS : StrongIndexStatement)
    (hC : EndoscopicPairCorrespondenceStatement)
    {p : ∀ E : Quadratics F, Presentation E} (I : TraceIndex p) (M : DualModel F (group F) L)
    {B : GaloisEllipticTriple F L} {φ : group F ≅ B.H} {x : ComplexGL L.n}
    (hR : (principalTriple M isQuasiSplit_group).Realizes B φ x)
    (s : StrongClass F (group F)) (hs : ∃ t, s.geometric = I.cl t) :
    ComesFrom M B (neutralClass hS I M hR s hs) ⟨s, 1⟩ := by
  have hP := comesFrom_principal M isQuasiSplit_group s
  refine ((hC M isQuasiSplit_group (simplyConnected_of_strongIndex hS I) ⟨s, 1⟩ _ _ hP).1
    B _).1.mpr ⟨φ, ⟨x, hR⟩, ?_⟩
  rw [neutralClass_geometric]
  rfl

/-- The only pair from which the transported class comes. -/
theorem eq_of_comesFrom_neutralClass (hS : StrongIndexStatement)
    (hT : RegularTransferStatement) (hC : EndoscopicPairCorrespondenceStatement)
    {p : ∀ E : Quadratics F, Presentation E} (I : TraceIndex p) (M : DualModel F (group F) L)
    {B : GaloisEllipticTriple F L} {φ : group F ≅ B.H} {x : ComplexGL L.n}
    (hR : (principalTriple M isQuasiSplit_group).Realizes B φ x)
    (s : StrongClass F (group F)) (hs : ∃ t, s.geometric = I.cl t) (q : RegularPair F (group F))
    (hq : ComesFrom M B (neutralClass hS I M hR s hs) q) : q = ⟨s, 1⟩ :=
  (hT M isQuasiSplit_group (simplyConnected_of_strongIndex hS I) B _).unique hq
    (comesFrom_neutralClass hS hC I M hR s hs)

theorem neutral_injective (hS : StrongIndexStatement)
    (hT : RegularTransferStatement) (hC : EndoscopicPairCorrespondenceStatement)
    {p : ∀ E : Quadratics F, Presentation E} (I : TraceIndex p)
    (e : EllipticTrace F ≃ StrongClass F (group F)) (he : ∀ t, (e t).geometric = I.cl t)
    (M : DualModel F (group F) L) {B : GaloisEllipticTriple F L} {φ : group F ≅ B.H}
    {x : ComplexGL L.n} (hR : (principalTriple M isQuasiSplit_group).Realizes B φ x) :
    Function.Injective (fun t => neutralClass hS I M hR (e t) ⟨t, he t⟩) := by
  intro t t' h
  have h1 := comesFrom_neutralClass hS hC I M hR (e t') ⟨t', he t'⟩
  dsimp only at h
  rw [← h] at h1
  have h2 := eq_of_comesFrom_neutralClass hS hT hC I M hR (e t) ⟨t, he t⟩ _ h1
  exact e.injective (congrArg Sigma.fst h2).symm

theorem neutral_surjective (hS : StrongIndexStatement) (hT : RegularTransferStatement)
    {p : ∀ E : Quadratics F, Presentation E} (I : TraceIndex p)
    (e : EllipticTrace F ≃ StrongClass F (group F)) (he : ∀ t, (e t).geometric = I.cl t)
    (M : DualModel F (group F) L) {B : GaloisEllipticTriple F L} {φ : group F ≅ B.H}
    {x : ComplexGL L.n} (hR : (principalTriple M isQuasiSplit_group).Realizes B φ x) :
    Function.Surjective (fun t => neutralClass hS I M hR (e t) ⟨t, he t⟩) := by
  intro w
  obtain ⟨⟨s, κ⟩, hw, -⟩ :=
    hT M isQuasiSplit_group (simplyConnected_of_strongIndex hS I) B w
  obtain ⟨f, -⟩ := hw
  obtain ⟨c₀⟩ := nonempty_choice F (group F) isQuasiSplit_group.isConnectedReductive
  have hell : IsEllipticTorus (c₀.withTorus w.val.rep.a.torus
      (w.val.rep.a.inclusion ≫ φ.symm.hom) (w.val.rep.a.isMaximal.comp_iso φ.symm)) :=
    isEllipticTorus_of_stable hS I s.rep
      ⟨e.symm s, by rw [s.rep_stable, ← he, e.apply_symm_apply]⟩ _ f ((hS F p I).2.1 _).2
  let r₀ := w.val.rep.transport φ.symm c₀ hell
  let s₀ : StrongClass F (group F) := ⟨r₀.stable, r₀, rfl⟩
  refine ⟨e.symm s₀, Subtype.ext (Subtype.ext ?_)⟩
  change (neutralClass hS I M hR (e (e.symm s₀)) _).val.geometric = w.val.geometric
  rw [neutralClass_map, e.apply_symm_apply]
  change GeometricClass.map φ.hom r₀.stable = _
  rw [StrongRepresentative.stable_transport, ← w.val.rep_stable]
  exact GeometricClass.map_iso_symm φ _

/-- The neutral transfer on a triple isomorphic to the identity triple. -/
def neutralTransfer (hS : StrongIndexStatement) (hT : RegularTransferStatement)
    (hC : EndoscopicPairCorrespondenceStatement)
    {p : ∀ E : Quadratics F, Presentation E} (I : TraceIndex p)
    (e : EllipticTrace F ≃ StrongClass F (group F)) (he : ∀ t, (e t).geometric = I.cl t)
    (M : DualModel F (group F) L) {B : GaloisEllipticTriple F L} (φ : group F ≅ B.H)
    {x : ComplexGL L.n} (hR : (principalTriple M isQuasiSplit_group).Realizes B φ x) :
    NeutralTransfer e M B where
  iso := φ
  classes := Equiv.ofBijective (fun t => neutralClass hS I M hR (e t) ⟨t, he t⟩)
    ⟨neutral_injective hS hT hC I e he M hR, neutral_surjective hS hT I e he M hR⟩
  point t := neutralClass_geometric hS I M hR (e t) ⟨t, he t⟩
  pair t q := by
    constructor
    · intro hq
      have h := eq_of_comesFrom_neutralClass hS hT hC I M hR (e t) ⟨t, he t⟩ q hq
      subst h
      exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨s, κ⟩ := q
      dsimp only at h1 h2
      subst h1
      rw [h2]
      exact comesFrom_neutralClass hS hC I M hR (e t) ⟨t, he t⟩

end Langlands.Stabilization.Elliptic.GaloisTransfer.SL2
