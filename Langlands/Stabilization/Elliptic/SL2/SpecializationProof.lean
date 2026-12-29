import Langlands.Stabilization.Elliptic.GaloisTransfer.SL2.SpecializationProof
import Langlands.Stabilization.Elliptic.RegularCoefficientProof
import Langlands.Stabilization.Elliptic.SL2.TorusEvaluation

/-! # Regular stabilization for SL₂ with split endoscopic extensions -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.SL2

open _root_.CategoryTheory _root_.AlgebraicGeometry
open Global GroupScheme GroupScheme.AlgebraicFundamentalGroup Coefficient
open Endoscopy.Generic Endoscopy.EllipticSL2 Endoscopy.LocalDuality
open GaloisTransfer.SL2.TransferCoefficient
open GaloisTransfer.SL2.SpecializationProof hiding TorusEvaluation torusEvaluation torusWeights
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

namespace TransferIndex

variable {F : Type} [Field F] [NumberField F] {p : ∀ E : Quadratics F, Presentation E}
    {I : TraceIndex p} {e : EllipticTrace F ≃ StrongClass F (group F)}
    {L : MatrixLGroup Gal(AlgebraicClosure F/F)} {M : DualModel F (group F) L}
    {R : TripleSection F L} (B : TransferIndex I e M R)

/-- Both relative Tamagawa factors of the endoscopic groups and the coefficients
for split extensions. The outer groups are computed after forgetting the splitting. -/
theorem splitCoefficients (he : ∀ t, (e t).geometric = I.cl t)
    (a : Choice F (group F)) (hq : IsQuasiSplit (group F)) (hsc : IsSimplyConnected a.derived)
    (D : ∀ E : Quadratics F, TorusDatum E) :
    ((R.coeff (B.index none)).data.H.tau = 1 ∧ R.coefficient (B.index none) = 1) ∧
    ∀ E, (R.coeff (B.index (some E))).data.H.tau = 2 ∧ R.coefficient (B.index (some E)) = 1 / 4 := by
  obtain ⟨-, -, hmod⟩ := realization F
  obtain ⟨-, hsc', hk⟩ := strongIndex F p I
  have hτ : groupTau a = 1 := by
    have := (hsc' a).2
    exact groupTau_eq_one a
  have coeff (i : R.reps) (b : Choice F i.val.H) :
      (R.coeff i).data.H.tau = groupTau b ∧
      R.coefficient i = (groupTau b)⁻¹ * (Nat.card i.val.toGalois.D.Out : ℚ)⁻¹ := by
    obtain ⟨-, hH, -, -, hval⟩ := ((regularCoefficient (setting a hq hsc) ⟨M⟩).2
      i.val).2 (R.coeff i) b
    refine ⟨hH, hval.trans ?_⟩
    change groupTau a * _ * _ = _
    rw [hτ, one_mul, ← Nat.card_congr (ExtensionDatum.splitOut
      (galois_hasSmallOpenSubgroups F) i.val.D).toEquiv]
    rfl
  refine ⟨?_, fun E => ?_⟩
  · obtain ⟨d, hd⟩ := exists_not_isSquare (F := F)
    let : Fact (¬ IsSquare d) := ⟨hd⟩
    obtain ⟨m⟩ := (hmod d).1
    let b := transport m.choice B.neutral.iso
    have : IsIso (b.covering ≫ b.derivedInclusion) := by
      dsimp [b, transport, TorusModel.choice]
      infer_instance
    have := isIso_scToTorus_of_isIso b this
    let N : GaloisTransfer.SL2.NeutralTransfer e M (B.index none).val.toGalois :=
      ⟨B.neutral.iso, B.neutral.classes, B.neutral.point, B.neutral.pair⟩
    have ho := card_out_neutral GaloisTransfer.endoscopicPairCorrespondence hq
      (fun x => (hsc' x).1) N
    have h := coeff (B.index none) b
    rw [groupTau_eq_one b, ho] at h
    norm_num at h
    exact h
  · let : Fact (¬ IsSquare (p E).d) := ⟨(p E).nonsquare⟩
    obtain ⟨m⟩ := (hmod (p E).d).1
    have hT : IsTorus (schemeTorus (p E).d).toGrp := m.maximal.1
    let b := transport (wholeTorusChoice F (schemeTorus (p E).d) hT) (B.torus E).iso
    have : IsIso b.inclusion := by
      dsimp [b, transport, wholeTorusChoice]
      infer_instance
    have hker : (torusAction b).ker = E.val.fixingSubgroup :=
      (normOne_comparison F E (p E) m (D E)).1
    have hcard : Nat.card (fixedDual (torusAction b)) = 2 := by
      obtain ⟨-, -, -, hbij, hc, -⟩ :=
        normOne_kottwitzGroup F (p E).d m.choice (Iso.refl _) ((hmod (p E).d).2 m)
      exact (Nat.card_eq_of_bijective _ hbij).trans hc
    have hk' : ∀ z : RegularPoints (p E).d,
        Nat.card (kottwitzGroup (e (I.tr ⟨E, z⟩)).rep.a) = 2 := fun z =>
      (hk E z _ ((e (I.tr ⟨E, z⟩)).property.choose_spec.trans
        ((he _).trans (I.cl_spec E z)))).2
    let U : GaloisTransfer.SL2.TorusTransfer I e M (B.index (some E)).val.toGalois E :=
      ⟨(B.torus E).iso, (B.torus E).classes, (B.torus E).point, (B.torus E).pair⟩
    have ho := card_out_torus GaloisTransfer.endoscopicPairCorrespondence hq
      (fun x => (hsc' x).1) hk' U
    have h := coeff (B.index (some E)) b
    rw [groupTau_eq_two b E hker hcard, ho] at h
    norm_num at h
    exact h

/-- For a split extension attached to a quadratic torus, the normalization is by two. -/
theorem splitTorusEvaluation (T : R.Tests) (E : Quadratics F) (z : RegularPoints (p E).d) :
    (T (B.index (some E))).measures.stableOrbital (T (B.index (some E))).f
        ((B.torus E).classes z).val = B.mass T E * torusValue (B.torusTests T) E z / 2 := by
  have h := TransferIndex.stableOrbital_torus_eq B T E z
  dsimp only at h
  rw [h, tauOne_eq_two (p E).nonsquare (B.torus E).iso ((B.torus E).classes z).val.rep.a
    (TorusOrbital.isIso_inclusion (points_comm_of_iso (B.torus E).iso)
      ((B.torus E).classes z).val.rep)]
  push_cast
  rfl

end TransferIndex

/-- The regular stabilization identity in trace coordinates for a section of triples
with a splitting of every endoscopic extension. -/
theorem specialization : SpecializationStatement := by
  intro hTN F _ _ p I e he a hq hsc L M R B T
  dsimp only
  intro m V N hNV f hf hfc
  obtain ⟨hNe, hN2⟩ := normalization F p I e he
  obtain ⟨hreg3, hNt⟩ := hN2 m V N hNV f hf hfc
  have himg : ∀ t, (InnerIdentification.refl (group F)).image (e t) = I.cl t :=
    fun t => (hNe t).1
  have hnorm := fun t => (hNt t).2
  obtain ⟨hfinS, hdiag, -⟩ := orbital F p I m.dg N f hf hfc
  obtain ⟨-, hsc', hSI3⟩ := strongIndex F p I
  have hreg : ∀ z, ((setting a hq hsc).datum z).IsRegularElliptic :=
    setting_datum_isRegularElliptic a hq hsc (fun b => (hsc' b).1)
  have hcard : ∀ (E : Quadratics F) (z : RegularPoints (p E).d),
      Nat.card (kottwitzGroup (e (I.tr ⟨E, z⟩)).rep.a) = 2 := by
    intro E z
    have : Fact (¬ IsSquare (p E).d) := ⟨(p E).nonsquare⟩
    exact (hSI3 E z (e (I.tr ⟨E, z⟩)).rep
      ((e (I.tr ⟨E, z⟩)).property.choose_spec.trans ((he _).trans (I.cl_spec E z)))).2
  have hfin : ∀ t, (Function.support (N.value f t)).Finite := fun t =>
    hfinS.preimage (Set.injOn_of_injective sigma_mk_injective)
  have hTset := hfinS.image Sigma.fst
  have hvanish : ∀ t ∉ Sigma.fst '' Function.support
      (fun v : Σ t, AdelicClasses F (group F) (I.cl t) => N.value f v.1 v.2),
      ∀ b, N.value f t b = 0 := by
    intro t ht b
    by_contra hb
    exact ht ⟨⟨t, b⟩, hb, rfl⟩
  have hS1 : ∀ t, (setting a hq hsc).kappaOrbital m f ⟨e t, 1⟩ =
      traceVolume I V t * N.stable f t / 2 :=
    fun t => (kappaOrbital_one (setting a hq hsc) m f (e t)).trans (hNt t).1
  -- the two matching equations
  have hiff : R.Matches (setting a hq hsc) M m f T ↔ B.TraceMatching T N V f := by
    constructor
    · intro hm
      refine ⟨fun t => ?_, fun E z => ?_⟩
      · exact (hm (B.index none) (B.neutral.classes t) ⟨e t, 1⟩
          ((B.neutral.pair t ⟨e t, 1⟩).mpr ⟨rfl, rfl⟩)).trans (hS1 t)
      · dsimp only
        intro P
        have : Fact (¬ IsSquare (p E).d) := ⟨(p E).nonsquare⟩
        obtain ⟨κ, hκ, -⟩ :=
          (Nat.card_eq_two_iff' (1 : kottwitzGroup (e (I.tr ⟨E, z⟩)).rep.a)).mp (hcard E z)
        have h := hm (B.index (some E)) ((B.torus E).classes z) ⟨e (I.tr ⟨E, z⟩), κ⟩
          (((B.torus E).pair z ⟨e (I.tr ⟨E, z⟩), κ⟩).mpr ⟨rfl, hκ⟩)
        have hk := kappaOrbital_torus hTN a hq hsc m V N f himg hnorm hfin hreg E z
          (hcard E z) κ hκ P
        have key : B.mass T E * torusValue (B.torusTests T) E z / 2 =
            traceVolume I V (I.tr ⟨E, z⟩) * (∑' b, sign (p E).d (P.adelic (I.atPoint E z b)) *
              N.value f (I.tr ⟨E, z⟩) b) / 2 := by
          rw [← B.splitTorusEvaluation T E z, h, hk]
        linear_combination 2 * key
    · rintro ⟨h1, h2⟩ i w q hc
      obtain ⟨o, rfl⟩ := (B.active i).mp ⟨w⟩
      cases o with
      | none =>
        obtain ⟨t, rfl⟩ := B.neutral.classes.surjective w
        obtain ⟨y, κ⟩ := q
        obtain ⟨hy, hκ⟩ := (B.neutral.pair t ⟨y, κ⟩).mp hc
        dsimp only at hy hκ
        subst hy
        rw [hκ]
        exact (h1 t).trans (hS1 t).symm
      | some E =>
        obtain ⟨z, rfl⟩ := (B.torus E).classes.surjective w
        obtain ⟨y, κ⟩ := q
        obtain ⟨hy, hκ⟩ := ((B.torus E).pair z ⟨y, κ⟩).mp hc
        dsimp only at hy hκ
        subst hy
        have : Fact (¬ IsSquare (p E).d) := ⟨(p E).nonsquare⟩
        obtain ⟨P⟩ := ((determinant F (p E).d).2.2.2 z.val z.property).1
        have h2' := h2 E z P
        refine (B.splitTorusEvaluation T E z).trans (Eq.trans ?_
          (kappaOrbital_torus hTN a hq hsc m V N f himg hnorm hfin hreg E z (hcard E z)
            κ hκ P).symm)
        rw [h2']
  let U : TorusPoints p → ℂ := fun v => B.mass T v.1 * torusValue (B.torusTests T) v.1 v.2
  -- finiteness of the torus terms
  have hPfin : B.TraceMatching T N V f →
      (Function.support U).Finite := by
    intro hTM
    refine (hTset.preimage' (f := I.tr) (fun t _ => ?_)).subset ?_
    · have h2 : Nat.card {v : TorusPoints p // I.tr v = t} ≠ 0 := by
        rw [I.card t]
        norm_num
      have := Nat.finite_of_card_ne_zero h2
      exact Set.finite_coe_iff.mp this
    · intro v hv
      by_contra hvt
      have hv' : U v ≠ 0 := hv
      apply hv'
      have : Fact (¬ IsSquare (p v.1).d) := ⟨(p v.1).nonsquare⟩
      obtain ⟨P⟩ := ((determinant F (p v.1).d).2.2.2 v.2.val v.2.property).1
      have h2 := hTM.2 v.1 v.2 P
      simp only [U]
      rw [h2]
      have : ∀ b, sign (p v.1).d (P.adelic (I.atPoint v.1 v.2 b)) *
          N.value f (I.tr ⟨v.1, v.2⟩) b = 0 := fun b => by
        rw [hvanish (I.tr ⟨v.1, v.2⟩) hvt b, mul_zero]
      rw [tsum_congr this, tsum_zero, mul_zero]
  -- Labesse–Langlands for the trace weights
  have hWsum : SummableWeights I (traceWeights I N V f) := by
    have : (fun v : Σ t, AdelicClasses F (group F) (I.cl t) =>
        traceWeights I N V f (I.cl v.1) v.2) =
        fun v => traceVolume I V v.1 * N.value f v.1 v.2 :=
      funext fun v => traceWeights_cl I N V f v.1 v.2
    unfold SummableWeights
    rw [this]
    apply summable_of_hasFiniteSupport
    refine hfinS.subset (fun v hv => ?_)
    simp only [Function.mem_support] at hv ⊢
    intro h0
    apply hv
    rw [h0, mul_zero]
  obtain ⟨-, ⟨D⟩, hLLU⟩ := labesseLanglands F p I (traceWeights I N V f) hWsum
  obtain ⟨hTn, hTs⟩ := B.splitCoefficients he a hq hsc D
  -- the stable terms
  have hstableNone : R.Matches (setting a hq hsc) M m f T →
      R.stableTerm (setting a hq hsc) M T (B.index none) = (∑' t, traceVolume I V t * N.stable f t) / 2 := by
    intro hm
    have h1 : ∀ t, (T (B.index none)).measures.stableOrbital (T (B.index none)).f
        (B.neutral.classes t).val = traceVolume I V t * N.stable f t / 2 := (hiff.mp hm).1
    have hsupp : (Function.support fun t => traceVolume I V t * N.stable f t / 2).Finite := by
      refine hTset.subset (fun t ht => ?_)
      by_contra hnt
      simp only [Function.mem_support] at ht
      apply ht
      have : ∀ b, N.value f t b = 0 := hvanish t hnt
      simp only [OrbitalData.stable, this, tsum_zero, mul_zero, zero_div]
    unfold TripleSection.stableTerm
    rw [hTn.1, ← finsum_comp_equiv B.neutral.classes, finsum_congr h1,
      ← tsum_eq_finsum (L := SummationFilter.unconditional _) hsupp, tsum_div_const]
    push_cast
    ring
  have hstableSome : R.Matches (setting a hq hsc) M m f T → ∀ E,
      R.stableTerm (setting a hq hsc) M T (B.index (some E)) =
        B.mass T E * ∑' z, torusValue (B.torusTests T) E z := by
    intro hm E
    have hsupp : (Function.support fun z =>
        B.mass T E * torusValue (B.torusTests T) E z / 2).Finite := by
      refine ((hPfin (hiff.mp hm)).preimage
        (Set.injOn_of_injective sigma_mk_injective)).subset (fun z hz => ?_)
      simp only [Function.mem_support, Set.mem_preimage, U] at hz ⊢
      intro h0
      apply hz
      rw [h0, zero_div]
    unfold TripleSection.stableTerm
    rw [(hTs E).1, ← finsum_comp_equiv (B.torus E).classes,
      finsum_congr (fun z => B.splitTorusEvaluation T E z), ← tsum_eq_finsum (L := SummationFilter.unconditional _) hsupp,
      tsum_div_const, tsum_mul_left]
    push_cast
    ring
  -- the expansion of the regular term
  have hexp : R.Matches (setting a hq hsc) M m f T → N.elliptic f V =
      (∑' t, traceVolume I V t * N.stable f t) / 2 +
        ∑' E, (1 / 4 : ℂ) * B.mass T E * ∑' z, torusValue (B.torusTests T) E z := by
    intro hm
    obtain ⟨-, h2⟩ := hiff.mp hm
    have hU : HasTorusTerms (traceWeights I N V f) U := by
      intro E z P
      have : Fact (¬ IsSquare (p E).d) := ⟨(p E).nonsquare⟩
      rw [← (I.atPoint E z).tsum_eq]
      have : ∀ b, sign (p E).d (P.adelic (I.atPoint E z b)) *
          traceWeights I N V f (geometric z.val) (I.atPoint E z b) =
          traceVolume I V (I.tr ⟨E, z⟩) * (sign (p E).d (P.adelic (I.atPoint E z b)) *
            N.value f (I.tr ⟨E, z⟩) b) := by
        intro b
        rw [show traceWeights I N V f (geometric z.val) (I.atPoint E z b) =
            traceWeights I N V f (I.cl (I.tr ⟨E, z⟩)) b from
          traceWeights_relabel I N V f (I.cl_spec E z) b, traceWeights_cl]
        ring
      rw [tsum_congr this, tsum_mul_left]
      simp only [U]
      rw [h2 E z P]
    obtain ⟨-, -, -, -, hD⟩ := hLLU U hU
    obtain ⟨hiota, -, hsum⟩ := hD D
    have hrat : ∀ t, rationalMass (traceWeights I N V f) (I.cl t) =
        traceVolume I V t * ∑' c, N.diagonal f t c := by
      intro t
      unfold rationalMass
      rw [← tsum_mul_left]
      refine tsum_congr (fun c => ?_)
      rw [traceWeights_cl, hdiag]
    have hstab : ∀ t, stableMass (traceWeights I N V f) (I.cl t) =
        traceVolume I V t * N.stable f t := by
      intro t
      unfold stableMass OrbitalData.stable
      rw [← tsum_mul_left]
      exact tsum_congr (fun b => traceWeights_cl I N V f t b)
    have hsumE : ∀ E, ((D E).iota : ℂ) * ∑' z, U ⟨E, z⟩ =
        (1 / 4 : ℂ) * B.mass T E * ∑' z, torusValue (B.torusTests T) E z := by
      intro E
      simp only [U]
      rw [(hiota E).1, tsum_mul_left]
      push_cast
      ring
    simp only [hrat, hstab, hsumE] at hsum
    exact hsum
  -- reindexing the endoscopic sum
  have hfinsum : R.Matches (setting a hq hsc) M m f T →
      ∑ᶠ i, (R.coefficient i : ℂ) * R.stableTerm (setting a hq hsc) M T i =
        (∑' t, traceVolume I V t * N.stable f t) / 2 +
          ∑' E, (1 / 4 : ℂ) * B.mass T E * ∑' z, torusValue (B.torusTests T) E z := by
    intro hm
    have hsub : Function.support (fun i => (R.coefficient i : ℂ) * R.stableTerm (setting a hq hsc) M T i) ⊆
        Set.range B.index := by
      intro i hi
      by_contra hni
      simp only [Function.mem_support] at hi
      apply hi
      have : IsEmpty (EndoscopicClasses M i.val) :=
        not_nonempty_iff.mp (fun h => hni ((B.active i).mp h))
      simp only [TripleSection.stableTerm, finsum_of_isEmpty, mul_zero]
    have hsuppE : (Function.support fun E =>
        (1 / 4 : ℂ) * B.mass T E * ∑' z, torusValue (B.torusTests T) E z).Finite := by
      refine ((hPfin (hiff.mp hm)).image Sigma.fst).subset (fun E hE => ?_)
      simp only [Function.mem_support] at hE
      have hm0 : B.mass T E ≠ 0 := fun h0 => hE (by rw [h0]; ring)
      have hs0 : ∑' z, torusValue (B.torusTests T) E z ≠ 0 := fun h0 => hE (by rw [h0, mul_zero])
      obtain ⟨z, hz⟩ : ∃ z, torusValue (B.torusTests T) E z ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hs0 (by simp [hall])
      exact ⟨⟨E, z⟩, mul_ne_zero hm0 hz, rfl⟩
    have hcoeffE : ∀ E, (R.coefficient (B.index (some E)) : ℂ) *
        R.stableTerm (setting a hq hsc) M T (B.index (some E)) =
          (1 / 4 : ℂ) * B.mass T E * ∑' z, torusValue (B.torusTests T) E z := by
      intro E
      rw [hstableSome hm E]
      rw [(hTs E).2]
      push_cast
      ring
    rw [← finsum_mem_univ, finsum_mem_inter_support_eq' _ Set.univ (Set.range B.index)
      (fun x hx => ⟨fun _ => hsub hx, fun _ => trivial⟩), finsum_mem_range B.index.injective]
    rw [finsum_option]
    · rw [finsum_congr hcoeffE, ← tsum_eq_finsum (L := SummationFilter.unconditional _) hsuppE]
      rw [hTn.2, hstableNone hm]
      push_cast
      ring
    · refine hsuppE.subset (fun E hE => ?_)
      simp only [Function.mem_support, Function.comp_apply] at hE ⊢
      rwa [hcoeffE] at hE
  refine ⟨hiff, fun E z => B.splitTorusEvaluation T E z, hreg3,
    fun hm => ⟨hstableNone hm, hstableSome hm, ?_, hfinsum hm⟩⟩
  rw [hreg3, hexp hm, hfinsum hm]

end Langlands.Stabilization.Elliptic.SL2
