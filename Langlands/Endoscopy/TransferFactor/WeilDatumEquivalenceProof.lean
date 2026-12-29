import Langlands.Endoscopy.TransferFactor.WeilDatumEquivalence
import Langlands.Endoscopy.TransferFactor.InnerForm
import Langlands.Endoscopy.TransferFactor.WeilRelativeIndependence
import Langlands.Endoscopy.TransferFactor.InvariantUniquenessProof
import Langlands.GroupScheme.SimplyConnected.SplitNecessity

/-! # Equivalent data give the same absolute transfer factor -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj
open Multiplicative

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

namespace EquivalenceTransport

section Matrices

variable {W : Type u} [Group W] {n : ℕ}
  {A B : Subgroup (ComplexGL n × W)} (e : MulAut (ComplexGL n))
  (he : ∀ g w, (g, w) ∈ A ↔ (e g, w) ∈ B)
  {I X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
  {P : RootPairing I ℤ X Y} {b : P.Base}
  {j : (Multiplicative Y →* ℂˣ) →* ComplexGL n}
  {x : I → Multiplicative ℂ →* ComplexGL n}
  {s : W → ComplexGL n}

include he

private theorem transport_root {y : Y} {f : Multiplicative ℂ →* ComplexGL n}
    (hf : IsDualRootHom A j y f) :
    IsDualRootHom B (e.toMonoidHom.comp j) y (e.toMonoidHom.comp f) := by
  refine ⟨fun c => (he _ _).mp (hf.1 c), fun t c => ?_⟩
  simpa only [map_mul, map_inv] using! congrArg e (hf.2 t c)

private theorem transport_splitting (h : IsDualSplitting A P b j x s) :
    IsDualSplitting B P b (e.toMonoidHom.comp j) (fun i => e.toMonoidHom.comp (x i)) (e ∘ s) := by
  refine ⟨fun t => (he _ _).mp (h.torus_mem t), e.injective.comp h.injective,
    ?_, ?_, fun i hi => transport_root e he (h.root_hom i hi),
    fun i hi => e.injective.comp (h.root_injective i hi),
    fun w => (he _ _).mp (h.section_mem w), ?_, ?_, ?_⟩
  · intro g hg hcomm
    obtain ⟨a, rfl⟩ := e.surjective g
    obtain ⟨t, rfl⟩ := h.centralizer_le a ((he _ _).mpr hg) fun t =>
      e.injective (by rw [map_mul, map_mul]; exact hcomm t)
    exact ⟨t, rfl⟩
  · intro y hy
    rw [← h.roots_eq y hy]
    constructor
    · rintro ⟨f, hf, hu⟩
      have he' : ∀ g w, (g, w) ∈ B ↔ (e.symm g, w) ∈ A := by
        intro g w
        rw [he, e.apply_symm_apply]
      refine ⟨e.symm.toMonoidHom.comp f, ?_, ?_⟩
      · intro h1
        exact hf (MonoidHom.ext fun c => e.symm.injective
          ((DFunLike.congr_fun h1 c).trans (map_one e.symm).symm))
      · have ht := transport_root e.symm he' hu
        have hj : e.symm.toMonoidHom.comp (e.toMonoidHom.comp j) = j :=
          MonoidHom.ext fun _ => e.symm_apply_apply _
        rw [hj] at ht
        exact ht
    · rintro ⟨f, hf, hu⟩
      refine ⟨_, ?_, transport_root e he hu⟩
      intro h1
      exact hf (MonoidHom.ext fun c => e.injective
        ((DFunLike.congr_fun h1 c).trans (map_one e).symm))
  · intro w w'
    exact (congrArg e (h.section_mul w w')).trans (map_mul e _ _)
  · intro w t
    obtain ⟨t', ht⟩ := h.section_torus w t
    exact ⟨t', by simpa only [map_mul, map_inv] using! congrArg e ht⟩
  · intro w i hi
    obtain ⟨k, hk, hroot⟩ := h.section_root w i hi
    exact ⟨k, hk, fun c => by simpa only [map_mul, map_inv] using! congrArg e (hroot c)⟩

private theorem transport_simple {i : I} {m : ComplexGL n}
    (h : IsDualSimpleTitsElement A P j x i m) :
    IsDualSimpleTitsElement B P (e.toMonoidHom.comp j) (fun i => e.toMonoidHom.comp (x i))
      i (e m) := by
  obtain ⟨f, hf, hm, ht⟩ := h
  refine ⟨_, transport_root e he hf, ?_, fun t => ?_⟩
  · simpa only [map_mul] using! congrArg e hm
  · simpa only [map_mul, map_inv] using! congrArg e (ht t)

private theorem transport_tits {ω : P.weylGroup} {m : ComplexGL n}
    (h : IsDualTitsElement A P b j x ω m) :
    IsDualTitsElement B P b (e.toMonoidHom.comp j) (fun i => e.toMonoidHom.comp (x i))
      ω (e m) := by
  obtain ⟨l, ms, hl, hmin, hf, rfl⟩ := h
  refine ⟨l, ms.map e, hl, hmin, ?_, map_list_prod e ms⟩
  rw [List.forall₂_map_right_iff]
  exact hf.imp fun _ _ hm => transport_simple e he hm

private theorem transport_chi [Fintype I] {Γ : Type u} [Group Γ]
    {ρX : Representation ℤ Γ X} {ρY : Representation ℤ Γ Y}
    {q : W →* Γ} {χ : X → W → ℂˣ} {c : W → ComplexGL n}
    (h : IsChiEmbedding A P b ρX ρY q χ j x s c) :
    IsChiEmbedding B P b ρX ρY q χ (e.toMonoidHom.comp j)
      (fun i => e.toMonoidHom.comp (x i)) (e ∘ s) (e ∘ c) := by
  obtain ⟨hχ, Λ, S, v₀, v₁, hch, hw⟩ := h
  refine ⟨hχ, Λ, S, v₀, v₁, hch, fun w => ?_⟩
  obtain ⟨ω, m, ⟨hm, ht⟩, hc⟩ := hw w
  refine ⟨ω, e m, ⟨transport_tits e he hm, fun t => ?_⟩, ?_⟩
  · simpa only [map_mul, map_inv] using! congrArg e (ht t)
  · simpa only [map_mul] using! congrArg e hc

end Matrices

section Central

variable {W : Type u} [Group W] {L : TwistedMatrixLGroup W}
  {I X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
  {P : RootPairing I ℤ X Y} {b : P.Base}
  {j : (Multiplicative Y →* ℂˣ) →* ComplexGL L.n}
  {x : I → Multiplicative ℂ →* ComplexGL L.n}
  {s : W → ComplexGL L.n}

private theorem central_coroot (h : IsDualSplitting L.group P b j x s)
    {t : Multiplicative Y →* ℂˣ} (ht : j t ∈ center L.toMatrixLGroup)
    (i : I) : t (ofAdd (P.coroot i)) = 1 := by
  obtain ⟨f, hne, hf⟩ := (h.roots_eq _ (P.ne_zero' i)).2 ⟨i, rfl⟩
  let r : ℂ := t (ofAdd (P.coroot i))
  by_contra hnot
  have hr : r - 1 ≠ 0 := sub_ne_zero.mpr fun eq => hnot (Units.ext eq)
  apply hne
  refine MonoidHom.ext fun d => ?_
  let a := toAdd d / (r - 1)
  have hcomm : f (ofAdd a) * j t = j t * f (ofAdd a) :=
    (Subgroup.mem_centralizer_iff.mp ht.2) _ (hf.1 (ofAdd a))
  have hfix : f (ofAdd (r * a)) = f (ofAdd a) := by
    have hact := hf.2 t (ofAdd a)
    rw [← hcomm, mul_inv_cancel_right, toAdd_ofAdd] at hact
    exact hact.symm
  have ha : r * a = a + toAdd d := by
    dsimp [a]
    field_simp
    ring
  rw [ha, ofAdd_add, ofAdd_toAdd, map_mul] at hfix
  exact mul_left_cancel (hfix.trans (mul_one _).symm)

open AlgebraicFundamentalGroup

private theorem restriction_trivial {F K : Type u} [Field F] [Field K] [Algebra F K]
    [IsSepClosure F K] {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (hG : IsConnectedReductive G) (a : Choice F G) [IsAffineHom a.cover.X.hom]
    [Finite I] (P : RootDatum I (splitCharacters F K a.torus) (a.lattice K))
    (hP : IsRootDatumOf (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus)
      ((GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion) P)
    (t : Multiplicative (a.lattice K) →* ℂˣ) (ht : ∀ i, t (ofAdd (P.coroot i)) = 1) :
    scRestriction F K a t = 1 := by
  have hC := a.isCover.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
  have : Smooth a.cover.X.hom := hC.smooth
  have hi := a.scInclusion_isMaximalTorus
  have hmax := (maximalTorusBaseChange F K a.cover a.scTorus a.scInclusion hi.1 hi.2.1).mp hi
  have hsplit := isSplitTorus_baseChange_of_isSepClosure (E := K) a.scTorus hi.1
  have hCK := hC.baseChange_fieldPoint (algebraBaseMap F K)
  obtain ⟨J, _, Q, hQ, hred⟩ := rootDatumExistence K _ hCK _ hsplit _ hmax
  obtain ⟨v, hv⟩ := scRootPullback F K G hG a I J P Q hP hQ
  have hsc := (a.isCover.fieldBaseChange K).isSimplyConnectedCover.isSimplyConnected
  have hspan := splitSimplyConnectedCorootSpan K _ hsc _ hsplit _ hmax J Q hQ hred
  refine MonoidHom.ext fun y => ?_
  have hy : toAdd y ∈ Submodule.span ℤ (Set.range Q.coroot) := by
    change toAdd y ∈ Q.corootSpan ℤ
    rw [hspan]
    trivial
  change scRestriction F K a t (ofAdd (toAdd y)) = 1
  generalize toAdd y = m at hy ⊢
  induction hy using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨k, rfl⟩ := hm
    obtain ⟨i, rfl⟩ := v.surjective k
    change t (ofAdd (a.corootMap K (Q.coroot (v i)))) = 1
    rw [(hv i).2, ht]
  | zero => simp
  | add m n _ _ hm hn => rw [ofAdd_add, map_mul, hm, hn, one_mul]
  | smul r m _ hm => rw [ofAdd_zsmul, map_zpow, hm, one_zpow]

end Central

open scoped Pointwise

private theorem group_transport {W : Type u} [Group W] [TopologicalSpace W]
    {L : TwistedMatrixLGroup W} {aL : W → ComplexGL L.n} {D D' : EndoscopicDatum L aL}
    {x : ComplexGL L.n} (hx : D.IsEquivalence D' x) :
    (∀ g w, (g, w) ∈ L.group ↔ ((MulAut.conj x).symm g, w) ∈ L.group) ∧
    (∀ g w, (g, w) ∈ D'.group ↔ ((MulAut.conj x).symm g, w) ∈ D.group) := by
  have tr : ∀ (A B : Subgroup (ComplexGL L.n × W)),
      ConjAct.toConjAct (x, (1 : W)) • A = B →
      ∀ g w, (g, w) ∈ B ↔ ((MulAut.conj x).symm g, w) ∈ A := by
    rintro A _ rfl g w
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
      ← map_inv ConjAct.toConjAct, ConjAct.toConjAct_smul]
    simp [MulAut.conj_symm_apply]
  exact ⟨tr _ _ (Subgroup.conjAct_pointwise_smul_eq_self (Subgroup.le_normalizer hx.1)),
    tr _ _ hx.2.1⟩

private theorem value_unique : DeltaIIITwoChoiceValueEqStatement.{u} := by
  have hPin := deltaIIITwoChoicePinnedFromRepin
    Cover.PinnedDualGroup.repin.{u, u, u} deltaIIITwoChoiceRootDatum
  have hCoh := deltaIIITwoChoiceCoherenceFromPinned ChiChoiceChange.chiChoiceChange
    Cover.PinnedDualGroup.simpleTitsExists
    Cover.PinnedDualGroup.simpleTitsUnique Cover.PinnedDualGroup.braid hPin
  exact (deltaIIITwoFromCoherence hCoh).2

/-- Change the dual torus, root maps and endoscopic element in one set of choices. -/
abbrev pull {F K : Type u} [Field F] [Field K] [Algebra F K]
    {W : Type u} [Group W] {L : TwistedMatrixLGroup W}
    {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (x : ComplexGL L.n) (c' : QuasiSplitChoice F K L G H)
    (t : Multiplicative (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj
      c'.torus)) →* ℂˣ) : QuasiSplitChoice F K L G H :=
  let e := (MulAut.conj x).symm
  { c' with
    sT := t * c'.sT
    dualTorus := e.toMonoidHom.comp c'.dualTorus
    rootHom := fun i => e.toMonoidHom.comp (c'.rootHom i)
    rootHomH := fun i => e.toMonoidHom.comp (c'.rootHomH i) }

set_option maxHeartbeats 1800000 in
/-- Transport back along an equivalence, retaining the simply connected
restriction as well as the quasi-split part and the absolute factor. -/
theorem pull_choice {F K : Type u} [Field F] [Field K] [Algebra F K]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsSepClosure F K]
    {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    {aL : W → ComplexGL L.n} {D D' : EndoscopicDatum L aL} {q : W →* (K ≃ₐ[F] K)}
    {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    {a₀ : AlgebraicFundamentalGroup.Choice F G} [IsAffineHom a₀.cover.X.hom]
    [LocallyOfFiniteType a₀.cover.X.hom] {dsc : GaloisPinningData F K a₀.cover}
    {dG : GaloisPinningData F K G} {dH : GaloisPinningData F K H}
    {ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus}
    {pair : TorusPairingFamily F K W} {art : Subgroup W → W → Kˣ}
    {jH : PinnedDualTorus dH →* ComplexGL L.n} {s₀ sH : W → ComplexGL L.n}
    (v : AbsoluteValue F ℝ) {x : ComplexGL L.n} (hx : D.IsEquivalence D' x)
    (hd : IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    {γH : affinePoints H (CommAlgCat.of F F)} {γG : affinePoints G (CommAlgCat.of F F)}
    {c' : QuasiSplitChoice F K L G H} (hreg : IsStronglyRegularPoint F K γG)
    (hc' : IsQuasiSplitChoice D' q a₀ dsc dG dH ℓ pair art (conjEmbedding x jH) (conjSection x s₀)
        (conjSection x sH) γH γG c') :
    ∃ t, let b := pull x c' t
         let a := choiceWithTorus a₀ c'.inclusion c'.isMaximal
         IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG b ∧
           scRestriction F K a b.sT = scRestriction F K a c'.sT ∧
           deltaQuasiSplitPart D q a₀ dsc pair s₀ sH v b =
             deltaQuasiSplitPart D' q a₀ dsc pair (conjSection x s₀) (conjSection x sH) v c' ∧
           deltaZero D q a₀ dsc pair s₀ sH v γG b =
             deltaZero D' q a₀ dsc pair (conjSection x s₀) (conjSection x sH) v γG c' := by
  let e := (MulAut.conj x).symm
  obtain ⟨hG, hH⟩ := group_transport hx
  have hsec (s : W → ComplexGL L.n) : e ∘ conjSection x s = s :=
    funext fun w => (MulAut.conj x).symm_apply_apply (s w)
  let k := deltaIIITwo D' c'.rootDatum c'.base c'.rootDatumH c'.baseH
    (characterLattice.galoisRepresentation F K c'.torus)
    (cocharacterLattice.galoisRepresentation F K c'.torus) q (pair c'.torus)
    (Abelianization.of c'.image) c'.weilChi c'.dualTorus c'.rootHom c'.rootHomH
    (conjSection x s₀) (conjSection x sH)
  obtain ⟨hgp, hgpH, hsub, hpair, u, ⟨hsG, hsH, fG, fH, hfG, hfH, hu⟩, hk⟩ :=
    isDeltaIIITwoValue_deltaIIITwo D' c'.rootDatum c'.base c'.rootDatumH c'.baseH
      (characterLattice.galoisRepresentation F K c'.torus)
      (cocharacterLattice.galoisRepresentation F K c'.torus) q (pair c'.torus)
      (Abelianization.of c'.image) c'.weilChi c'.dualTorus c'.rootHom c'.rootHomH
      (conjSection x s₀) (conjSection x sH) hc'.deltaIIITwo
  obtain ⟨z, hz, heq⟩ := hx.2.2
  obtain ⟨t, ht⟩ := hsG.centralizer_le z hz.1 fun r =>
    ((Subgroup.mem_centralizer_iff.mp hz.2) _ (hsG.torus_mem r)).symm
  let a := choiceWithTorus a₀ c'.inclusion c'.isMaximal
  have ht1 : scRestriction F K a t = 1 := restriction_trivial hd.reductive a c'.rootDatum
    hc'.rootDatum t (central_coroot (L := L) hsG (ht.symm ▸ hz))
  let b := pull x c' t
  have hres : scRestriction F K a b.sT = scRestriction F K a c'.sT := by
    change scRestriction F K a t * scRestriction F K a c'.sT = _
    rw [ht1]
    exact one_mul (scRestriction F K a c'.sT)
  have hi : IsDeltaIValue F K a dsc b.aData b.sT (deltaI F K a dsc c'.aData c'.sT) := by
    unfold IsDeltaIValue
    rw [hres]
    exact isDeltaIValue_deltaI F K a dsc c'.aData c'.sT hc'.deltaI
  have hj : IsDeltaIIIOneValue F K a γG b.image b.sT
      (deltaIIIOne F K a γG c'.image c'.sT) := by
    unfold IsDeltaIIIOneValue
    rw [hres]
    exact isDeltaIIIOneValue_deltaIIIOne F K a γG c'.image c'.sT hc'.deltaIIIOne
  have hval : IsDeltaIIITwoValue D b.rootDatum b.base b.rootDatumH b.baseH
      (characterLattice.galoisRepresentation F K b.torus)
      (cocharacterLattice.galoisRepresentation F K b.torus) q (pair b.torus)
      (Abelianization.of b.image) b.weilChi b.dualTorus b.rootHom b.rootHomH s₀ sH k := by
    have H₁ := transport_splitting e hG hsG
    have H₂ := transport_splitting e hH hsH
    have H₃ := transport_chi e hG hfG
    have H₄ := transport_chi e hH hfH
    rw [hsec] at H₁ H₂ H₃ H₄
    refine ⟨hgp, hgpH, hsub, hpair, u, ⟨H₁, H₂, _, _, H₃, H₄, fun w => ?_⟩, hk⟩
    exact (congrArg e (hu w)).trans (map_mul e _ _)
  have hb : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG b := by
    refine ⟨hc'.rational, hc'.admissible, hc'.point, hc'.aDatum, hc'.chiDatum, hc'.chi_weilChi,
      hc'.rootDatum, hc'.rootSubpairing, hc'.rootsH, ?_, ?_, ⟨_, hi⟩, ⟨_, hj⟩, ⟨_, hval⟩⟩
    · obtain ⟨h, φ, hφ, hjH⟩ := hc'.dualTorus_eq
      refine ⟨h, φ, hφ, fun r => ?_⟩
      exact (congrArg e (hjH r)).trans ((MulAut.conj x).symm_apply_apply _)
    · change e (c'.dualTorus (t * c'.sT)) = D.s
      rw [map_mul, ht, hc'.sT, ← heq]
      exact (MulAut.conj x).symm_apply_apply D.s
  have hii := deltaIChoiceValueEq F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH
    hd γH γG b hreg hb _ hi
  have hcent := choiceCentralizerLeTorus F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH
    s₀ sH hd γH γG b hreg hb
  have hjj := deltaIIIOneValueEq F K G a γG b.image b.sT _ hcent hj
  have hkk := value_unique F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hd γH γG
    b hreg hb k hval
  refine ⟨t, hb, hres, ?_, ?_⟩
  · unfold deltaQuasiSplitPart
    rw [hii, hkk]
  · unfold deltaZero
    change deltaIIIOne F K (choiceWithTorus a₀ b.inclusion b.isMaximal) γG b.image b.sT = _ at hjj
    rw [hii, hjj, hkk]

set_option maxHeartbeats 1800000 in
private theorem comparison : DeltaZeroEquivalenceStatement.{u} := by
  intro F K _ _ _ _ _ _ _ W _ _ L aL D D' q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art
    jH s₀ sH v x hx hd γH γG c c' hreg hc hc'
  obtain ⟨t, hb, -, -, he⟩ := pull_choice v hx hd hreg hc'
  exact (deltaZeroIndependence F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH v
    hd γH γG c (pull x c' t) hreg hc hb).trans he

end EquivalenceTransport

/-- LS §4.4, with the dual embeddings and sections transported by the equivalence. -/
theorem deltaZeroEquivalence : DeltaZeroEquivalenceStatement.{u} :=
  EquivalenceTransport.comparison

end Langlands.Endoscopy.TransferFactor.Weil
