import Langlands.Endoscopy.TransferFactor.ArchEquivalence
import Langlands.Endoscopy.TransferFactor.ArchInnerIndependenceProof
import Langlands.Endoscopy.TransferFactor.ArchLocalConjugacy
import Langlands.Endoscopy.TransferFactor.WeilPointCoordinates

/-! # Point transport and central equivalence at infinity -/

noncomputable section

open Langlands.Endoscopy.TransferFactor.Weil (IsPointTransport)
open Langlands.Endoscopy.TransferFactor.Weil.PointTransport (pull_point pull_roots coordinates admissible dual)

set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Arch.Weil

universe u

/-- Central change in the quasi-split comparison of Langlands–Shelstad §4.4.
An element `x` of the dual group carries the first extension to the second and
conjugates the endoscopic element to a central multiple of the second one.
Conjugating the fixed dual data by `x` preserves `Δ_0` at a strongly regular
pair. This comparison includes self-equivalences of this central type. -/
def DeltaZeroEquivalenceStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K]
    [CharZero F] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K]
    (W : Type u) [Group W] [TopologicalSpace W] (L : TwistedMatrixLGroup W)
    (aL : W → ComplexGL L.n) (D D' : EndoscopicDatum L aL) (q : W →* (K ≃ₐ[F] K))
    (G H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (a₀ : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a₀.cover.X.hom]
    [LocallyOfFiniteType a₀.cover.X.hom] (dsc : GaloisPinningData F K a₀.cover)
    (dG : GaloisPinningData F K G) (dH : GaloisPinningData F K H)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+
      cocharacterLattice dG.toSplitPinning.torus)
    (pair : TorusPairingFamily F K W) (art : Subgroup W → W → Kˣ)
    (jH : PinnedDualTorus dH →* ComplexGL L.n) (s₀ sH : W → ComplexGL L.n)
    (v : AbsoluteValue F ℝ) (x : ComplexGL L.n),
    D.IsEquivalence D' x →
    TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
    ∀ (γH : affinePoints H (CommAlgCat.of F F)) (γG : affinePoints G (CommAlgCat.of F F))
      (c c' : QuasiSplitChoice F K L G H),
      IsStronglyRegularPoint F K γG →
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c →
      IsQuasiSplitChoice D' q a₀ dsc dG dH ℓ pair art (conjEmbedding x jH) (conjSection x s₀)
        (conjSection x sH) γH γG c' →
      deltaZero D q a₀ dsc pair s₀ sH v γG c =
        deltaZero D' q a₀ dsc pair (conjSection x s₀) (conjSection x sH) v γG c'

/-- The central case of the equivalence assertion in Langlands–Shelstad §4.4 for the
relative factor of §3.7. In the matrix model, transport the dual embedding
and the two Weil sections by the same conjugation. This includes dual-side
automorphisms when the two endoscopic data coincide. -/
def InnerFormRelativeFactorEquivalenceStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K]
    [CharZero F] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K]
    (W : Type u) [Group W] [TopologicalSpace W] (L : TwistedMatrixLGroup W)
    (aL : W → ComplexGL L.n) (D D' : EndoscopicDatum L aL) (q : W →* (K ≃ₐ[F] K))
    (G G' H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [IsAffineHom G'.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (a₀ : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a₀.cover.X.hom]
    [LocallyOfFiniteType a₀.cover.X.hom] (dsc : GaloisPinningData F K a₀.cover)
    (dG : GaloisPinningData F K G) (dH : GaloisPinningData F K H)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+
      cocharacterLattice dG.toSplitPinning.torus)
    (pair : TorusPairingFamily F K W) (art : Subgroup W → W → Kˣ)
    (jH : PinnedDualTorus dH →* ComplexGL L.n) (s₀ sH : W → ComplexGL L.n)
    (v : AbsoluteValue F ℝ) (x : ComplexGL L.n)
    (ψ : affinePoints G' (CommAlgCat.of F K) ≃* affinePoints G (CommAlgCat.of F K))
    (u u' : (K ≃ₐ[F] K) → affinePoints a₀.cover (CommAlgCat.of F K)),
    D.IsEquivalence D' x →
    TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
    IsBaseChangePointIso F K ψ →
    ∀ (γH γH' : affinePoints H (CommAlgCat.of F F))
      (γG γG' : affinePoints G' (CommAlgCat.of F F)) (r r' : ℂ),
      IsStronglyRegularPoint F K γG → IsStronglyRegularPoint F K γG' →
      IsInnerFormRelativeFactorValue D q a₀ dsc dG dH ℓ pair art jH s₀ sH v ψ u
        γH γG γH' γG' r →
      IsInnerFormRelativeFactorValue D' q a₀ dsc dG dH ℓ pair art (conjEmbedding x jH)
        (conjSection x s₀) (conjSection x sH) v ψ u' γH γG γH' γG' r' →
      r = r'

/-- Central equivalence in the ordinary matrix model, with the change of rational
endoscopic points induced by the group isomorphism of Langlands–Shelstad
§1.2. For a self-equivalence this compares the two evaluations under the
action of the corresponding automorphism of the endoscopic group. -/
def PointEquivalenceStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K]
    [CharZero F] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K]
    (W : Type u) [Group W] [TopologicalSpace W] (L : Generic.MatrixLGroup W)
    (D E : StandardEndoscopicDatum L) (q : W →* (K ≃ₐ[F] K))
    (G H J : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
    (a₀ : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a₀.cover.X.hom]
    [LocallyOfFiniteType a₀.cover.X.hom] (dsc : GaloisPinningData F K a₀.cover)
    (dG : GaloisPinningData F K G) (dH : GaloisPinningData F K H) (dJ : GaloisPinningData F K J)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
    (m : cocharacterLattice dJ.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
    (pair : TorusPairingFamily F K W) (art : Subgroup W → W → Kˣ)
    (jH : PinnedDualTorus dH →* ComplexGL L.n) (jJ : PinnedDualTorus dJ →* ComplexGL L.n)
    (s₀ sH : W → ComplexGL L.n) (v : AbsoluteValue F ℝ) (x : ComplexGL L.n) (α : H ≅ J),
    D.IsEquivalence E x → IsPointTransport dG dH dJ ℓ m jH jJ x α →
    TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
    (∀ (h : affinePoints H (CommAlgCat.of F F)) (g : affinePoints G (CommAlgCat.of F F))
        (c : QuasiSplitChoice F K L.untwisted G H) (b : QuasiSplitChoice F K L.untwisted G J),
      IsStronglyRegularPoint F K g →
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH h g c →
      IsQuasiSplitChoice E q a₀ dsc dG dJ m pair art jJ (conjSection x s₀) (conjSection x sH)
        (affinePointsTarget H α.hom (CommAlgCat.of F F) h) g b →
      deltaZero D q a₀ dsc pair s₀ sH v g c =
        deltaZero E q a₀ dsc pair (conjSection x s₀) (conjSection x sH) v g b) ∧
    ∀ (G' : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G'.X.hom]
      (ψ : affinePoints G' (CommAlgCat.of F K) ≃* affinePoints G (CommAlgCat.of F K))
      (u u' : (K ≃ₐ[F] K) → affinePoints a₀.cover (CommAlgCat.of F K)),
      IsBaseChangePointIso F K ψ →
      ∀ (h h' : affinePoints H (CommAlgCat.of F F))
        (g g' : affinePoints G' (CommAlgCat.of F F)) (r s : ℂ),
        IsStronglyRegularPoint F K g → IsStronglyRegularPoint F K g' →
        IsInnerFormRelativeFactorValue D q a₀ dsc dG dH ℓ pair art jH s₀ sH v ψ u h g h' g' r →
        IsInnerFormRelativeFactorValue E q a₀ dsc dG dJ m pair art jJ (conjSection x s₀)
          (conjSection x sH) v ψ u' (affinePointsTarget H α.hom (CommAlgCat.of F F) h) g
          (affinePointsTarget H α.hom (CommAlgCat.of F F) h') g' s → r = s

open Multiplicative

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
    [CharZero F] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K]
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
    (hd : TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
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
  let _ : Fact Arch.TorusDualityStatement.{u} := ⟨Arch.torusDuality⟩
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

end EquivalenceTransport

open EquivalenceTransport in
set_option maxHeartbeats 1800000 in
/-- Central equivalence with the dual embedding and both sections conjugated. -/
theorem deltaZeroEquivalence : DeltaZeroEquivalenceStatement.{u} := by
  intro F K _ _ _ _ _ _ W _ _ L aL D D' q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art
    jH s₀ sH v x hx hd γH γG c c' hreg hc hc'
  obtain ⟨t, hb, -, -, he⟩ := pull_choice v hx hd hreg hc'
  exact (deltaZeroIndependence F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH v
    hd γH γG c (pull x c' t) hreg hc hb).trans he

open Langlands.Endoscopy.TransferFactor.Weil.Inner (sc centralizerLeTorus_of_inner)
open Langlands.Endoscopy.TransferFactor.Arch.Weil.Inner EquivalenceTransport in
set_option maxHeartbeats 1500000 in
/-- Equivalence invariance of the relative factor of an inner form, in the
matrix presentation of Langlands–Shelstad §4.4. -/
theorem innerFormRelativeFactorEquivalence :
    InnerFormRelativeFactorEquivalenceStatement.{u} := by
  classical
  intro F K _ _ _ _ _ _ W _ _ L aL D D' q G G' H _ _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art jH
    s₀ sH v x ψ u u' hx hd _ γH γH' γG γG' r r' hreg hreg' hr hr'
  -- The relative cocycle for D' supplies both conjugators needed for strong regularity.
  obtain ⟨c, c', U, l, p, hc, rfl⟩ := hr'
  obtain ⟨_, _, ⟨_, _, ⟨h, h', _, _, hh, hh', -⟩, -⟩, -⟩ := hc.deltaIIIOne.choose_spec
  have ht := centralizerLeTorus_of_inner hd.reductive (sc a₀ c) ψ hreg c.image h hh
  have ht' := centralizerLeTorus_of_inner hd.reductive (sc a₀ c') ψ hreg' c'.image h' hh'
  obtain ⟨t, hb, hs, hQ, -⟩ := pull_choice v hx hd (isStronglyRegularPoint_imageInG a₀ c ht)
    hc.choice
  obtain ⟨t', hb', hs', hQ', -⟩ := pull_choice v hx hd (isStronglyRegularPoint_imageInG a₀ c' ht')
    hc.choice'
  let b := pull x c t
  let b' := pull x c' t'
  have hleft (ν : (sc a₀ c).scLattice K) :
      b.sT (ofAdd ((sc a₀ c).corootMap K ν)) = c.sT (ofAdd ((sc a₀ c).corootMap K ν)) :=
    DFunLike.congr_fun hs (ofAdd ν)
  have hright (ν : (sc a₀ c').scLattice K) :
      b'.sT (ofAdd ((sc a₀ c').corootMap K ν)) = c'.sT (ofAdd ((sc a₀ c').corootMap K ν)) :=
    DFunLike.congr_fun hs' (ofAdd ν)
  -- In IsSUElement only the two restriction equations involve the dual torus elements.
  -- The same lattice map φ and the same saturation condition work in both directions.
  let P := IsDeltaIIIOneRelValue a₀ dG dH ℓ c.inclusion c.isMaximal c'.inclusion c'.isMaximal
    c.inclusionH c'.inclusionH c.embedding c'.embedding l p ψ u' γG γG' c.image c'.image
  have he : P b.sT b'.sT = P c.sT c'.sT := by
    funext w
    apply propext
    constructor <;>
      rintro ⟨a, κ, ha, ⟨g, g', e, e', d, d', f, f', φ, hg, hg', hd₁, hd₂, hf, hf', hφ,
        hl, hp, hsat⟩, hv⟩ <;>
      refine ⟨a, κ, ha, ⟨g, g', e, e', d, d', f, f', φ, hg, hg', hd₁, hd₂, hf, hf', hφ,
        ?_, ?_, hsat⟩, hv⟩
    · exact fun ν => (hl ν).trans (hleft ν)
    · exact fun ν => (hp ν).trans (hright ν)
    · exact fun ν => (hl ν).trans (hleft ν).symm
    · exact fun ν => (hp ν).trans (hright ν).symm
  have hval : ∃ w, P b.sT b'.sT w := by
    rw [he]
    exact hc.deltaIIIOne
  -- Equality of predicates lets us transport the choice made by deltaIIIOneRel.
  let value (R : ℂˣ → Prop) := if h : ∃ w, R w then h.choose else 1
  have heq : deltaIIIOneRel a₀ dG dH ℓ b.inclusion b.isMaximal b'.inclusion b'.isMaximal
      b.inclusionH b'.inclusionH b.embedding b'.embedding l p ψ u' γG γG' b.image b'.image b.sT b'.sT =
      deltaIIIOneRel a₀ dG dH ℓ c.inclusion c.isMaximal c'.inclusion c'.isMaximal
        c.inclusionH c'.inclusionH c.embedding c'.embedding l p ψ u' γG γG' c.image c'.image c.sT c'.sT :=
    congrArg value he
  -- We can now exhibit r' for D, still with the cochain and quotient from D'.
  refine independence (u' := u') v hd hreg hreg' hr ?_
  refine ⟨b, b', U, l, p, ⟨hc.twist, hc.quotient, hb, hb', hval⟩, ?_⟩
  rw [hQ, hQ', heq]

namespace PointTransport

set_option maxHeartbeats 900000

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  {W : Type u} [Group W] [TopologicalSpace W] {L : Generic.MatrixLGroup W}
  {E : StandardEndoscopicDatum L} {q : W →* (K ≃ₐ[F] K)}

/-- Replace only the inclusion of the endoscopic torus and the data whose
index type records that inclusion. -/
def pull (α : H ≅ J) (c : QuasiSplitChoice F K L.untwisted G J)
    (P : RootPairing (rootFinsetFrom K c.inclusion (c.inclusionH ≫ α.inv) c.embedding) ℤ
      (splitCharacters F K c.torus)
      (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)))
    (β : P.Base) (r : rootFinsetFrom K c.inclusion (c.inclusionH ≫ α.inv) c.embedding →
      Multiplicative ℂ →* ComplexGL L.n) : QuasiSplitChoice F K L.untwisted G H :=
  ⟨c.torus, c.inclusion, c.isMaximal, c.torusH, c.inclusionH ≫ α.inv, c.embedding, c.point,
    c.aData, c.chi, c.weilChi, c.sT, c.rootDatum, c.base, P, β, c.dualTorus, c.rootHom, r⟩

variable [CharZero F] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K]
  {a₀ : AlgebraicFundamentalGroup.Choice F G} [IsAffineHom a₀.cover.X.hom]
  [LocallyOfFiniteType a₀.cover.X.hom] {dsc : GaloisPinningData F K a₀.cover}
  {dG : GaloisPinningData F K G} {dH : GaloisPinningData F K H} {dJ : GaloisPinningData F K J}
  {ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus}
  {m : cocharacterLattice dJ.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus}
  {pair : TorusPairingFamily F K W} {art : Subgroup W → W → Kˣ}
  {jH : PinnedDualTorus dH →* ComplexGL L.n} {jJ : PinnedDualTorus dJ →* ComplexGL L.n}
  {s₀ sH : W → ComplexGL L.n} {x : ComplexGL L.n} {α : H ≅ J}

/-- Pull a choice at `α(h)` back to `h` for the same datum `E` and the same sections.
This preserves both the four factors used in the relative quotient and the full product. -/
theorem pull_choice (v : AbsoluteValue F ℝ) (ht : IsPointTransport dG dH dJ ℓ m jH jJ x α)
    (hd : IsRationalSplitting dH)
    {h : affinePoints H (CommAlgCat.of F F)} {g : affinePoints G (CommAlgCat.of F F)}
    {c : QuasiSplitChoice F K L.untwisted G J}
    (hc : IsQuasiSplitChoice E q a₀ dsc dG dJ m pair art jJ s₀ sH
      (affinePointsTarget H α.hom (CommAlgCat.of F F) h) g c) :
    ∃ P β r, let b := pull α c P β r
      IsQuasiSplitChoice E q a₀ dsc dG dH ℓ pair art (conjEmbedding x jH) s₀ sH h g b ∧
      deltaQuasiSplitPart E q a₀ dsc pair s₀ sH v b = deltaQuasiSplitPart E q a₀ dsc pair s₀ sH v c ∧
      deltaZero E q a₀ dsc pair s₀ sH v g b = deltaZero E q a₀ dsc pair s₀ sH v g c := by
  classical
  have hr := pull_roots K α c.inclusionH
  have he : rootFinsetFrom K c.inclusion (c.inclusionH ≫ α.inv) c.embedding =
      rootFinsetFrom K c.inclusion c.inclusionH c.embedding := by simp only [rootFinsetFrom, hr]
  have hf : rootFinset K (c.inclusionH ≫ α.inv) = rootFinset K c.inclusionH :=
    congrArg (fun S : Set (splitCharacters F K c.torusH) => if h : S.Finite then h.toFinset else ∅) hr
  obtain ⟨P, β, r, hsub, hroots, hval, hIII⟩ := LocalConjugacy.reindex hc _ he
  have hII : deltaIIOf K c.inclusion (c.inclusionH ≫ α.inv) c.embedding c.aData c.chi c.point =
      deltaIIOf K c.inclusion c.inclusionH c.embedding c.aData c.chi c.point := by
    unfold deltaIIOf
    rw [he]
  have hIV : deltaIVOf K v c.inclusion (c.inclusionH ≫ α.inv) c.embedding c.point =
      deltaIVOf K v c.inclusion c.inclusionH c.embedding c.point := by
    unfold deltaIVOf
    rw [hf]
  refine ⟨P, β, r, ?_, ?_, ?_⟩
  · exact ⟨⟨hc.rational.1, hd⟩, (admissible ht _ _ _).mp hc.admissible, pull_point α hc.point,
      hc.aDatum, hc.chiDatum, hc.chi_weilChi, hc.rootDatum, hsub, hroots,
      dual ht _ _ _ hc.dualTorus_eq, hc.sT, hc.deltaI, hc.deltaIIIOne, hval⟩
  · unfold deltaQuasiSplitPart
    rw [← hII, ← hIV, hIII]
    rfl
  · unfold deltaZero
    rw [← hII, ← hIV, hIII]
    rfl

end PointTransport

open PointTransport in
set_option maxHeartbeats 1400000 in
/-- The quasi-split and inner-form comparisons including the group isomorphism
of Langlands–Shelstad §1.2. -/
theorem pointEquivalence : PointEquivalenceStatement.{u} := by
  classical
  intro F K _ _ _ _ _ _ W _ _ L D E q G H J _ _ _ _ _ _ a₀ _ _ dsc dG dH dJ ℓ m
    pair art jH jJ s₀ sH v x α hx ht hd
  constructor
  · intro h g c b hg hc hb
    obtain ⟨P, β, r, hb', -, he⟩ := pull_choice v ht hd.rational.2.1 hb
    exact (deltaZeroEquivalence F K W L.untwisted 1 D E q G H a₀ dsc dG dH ℓ pair art jH s₀ sH
      v x hx hd h g c _ hg hc hb').trans he
  intro G' _ ψ u u' hψ h h' g g' r s hg hg' hr hs
  -- Keep the relative quotient and the cochain from the evaluation for `E`.
  obtain ⟨c, c', U, l, p, hc, rfl⟩ := hs
  obtain ⟨P, β, t, hb, hQ, -⟩ := pull_choice v ht hd.rational.2.1 hc.choice
  obtain ⟨P', β', t', hb', hQ', -⟩ := pull_choice v ht hd.rational.2.1 hc.choice'
  let b := pull α c P β t
  let b' := pull α c' P' β' t'
  let A := IsDeltaIIIOneRelValue a₀ dG dH ℓ b.inclusion b.isMaximal b'.inclusion b'.isMaximal
    b.inclusionH b'.inclusionH b.embedding b'.embedding l p ψ u' g g' b.image b'.image b.sT b'.sT
  let B := IsDeltaIIIOneRelValue a₀ dG dJ m c.inclusion c.isMaximal c'.inclusion c'.isMaximal
    c.inclusionH c'.inclusionH c.embedding c'.embedding l p ψ u' g g' c.image c'.image c.sT c'.sT
  -- Only the two endoscopic coordinate conditions in `IsSUElement` need transport.
  have he : A = B := by
    funext w
    apply propext
    constructor <;> rintro ⟨a, κ, ha, ⟨z, z', e, e', d, d', f, f', φ, hz, hz', hd₁, hd₂,
      hf, hf', hφ, hl, hp, hsat⟩, hv⟩
    · obtain ⟨y, j, hy, hj⟩ := (coordinates ht c.inclusionH c.embedding e).mpr ⟨d, f, hd₁, hf⟩
      obtain ⟨y', j', hy', hj'⟩ := (coordinates ht c'.inclusionH c'.embedding e').mpr
        ⟨d', f', hd₂, hf'⟩
      exact ⟨a, κ, ha, ⟨z, z', e, e', y, y', j, j', φ, hz, hz', hy, hy', hj, hj', hφ,
        hl, hp, hsat⟩, hv⟩
    · obtain ⟨y, j, hy, hj⟩ := (coordinates ht c.inclusionH c.embedding e).mp ⟨d, f, hd₁, hf⟩
      obtain ⟨y', j', hy', hj'⟩ := (coordinates ht c'.inclusionH c'.embedding e').mp
        ⟨d', f', hd₂, hf'⟩
      exact ⟨a, κ, ha, ⟨z, z', e, e', y, y', j, j', φ, hz, hz', hy, hy', hj, hj', hφ,
        hl, hp, hsat⟩, hv⟩
  have hval : ∃ w, A w := by
    rw [he]
    exact hc.deltaIIIOne
  -- Equal predicates give the same chosen value, even without a uniqueness argument.
  let value (R : ℂˣ → Prop) := if h : ∃ w, R w then h.choose else 1
  have heq : deltaIIIOneRel a₀ dG dH ℓ b.inclusion b.isMaximal b'.inclusion b'.isMaximal
      b.inclusionH b'.inclusionH b.embedding b'.embedding l p ψ u' g g' b.image b'.image b.sT b'.sT =
      deltaIIIOneRel a₀ dG dJ m c.inclusion c.isMaximal c'.inclusion c'.isMaximal
        c.inclusionH c'.inclusionH c.embedding c'.embedding l p ψ u' g g' c.image c'.image c.sT c'.sT :=
    congrArg value he
  refine innerFormRelativeFactorEquivalence F K W L.untwisted 1 D E q G G' H a₀ dsc dG dH
    ℓ pair art jH s₀ sH v x ψ u u' hx hd hψ h h' g g' r _ hg hg' hr ?_
  refine ⟨b, b', U, l, p, ⟨hc.twist, hc.quotient, hb, hb', hval⟩, ?_⟩
  rw [heq, show deltaQuasiSplitPart E q a₀ dsc pair (conjSection x s₀) (conjSection x sH) v b = _
    from hQ, show deltaQuasiSplitPart E q a₀ dsc pair (conjSection x s₀) (conjSection x sH) v b' = _
    from hQ']

end Langlands.Endoscopy.TransferFactor.Arch.Weil
