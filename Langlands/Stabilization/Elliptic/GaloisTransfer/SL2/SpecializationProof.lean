import Langlands.Stabilization.Elliptic.GaloisTransfer.SL2.Specialization
import Langlands.Stabilization.Elliptic.GaloisTransfer.SL2.TransferCoefficient
import Langlands.Stabilization.Elliptic.GaloisTransfer.EndoscopicPairCorrespondenceProof
import Langlands.Stabilization.Elliptic.GaloisTransfer.RegularCoefficientProof
import Langlands.Stabilization.Elliptic.GlobalObstructionProof
import Langlands.Stabilization.Elliptic.SL2.DeterminantProof
import Langlands.Stabilization.Elliptic.SL2.ObstructionProof
import Langlands.Stabilization.Elliptic.SL2.LabesseLanglandsProof
import Langlands.Stabilization.Elliptic.SL2.NormalizationProof
import Langlands.Stabilization.Elliptic.SL2.OrbitalProof
import Langlands.Stabilization.Elliptic.SL2.StrongIndexProof
import Langlands.Stabilization.Elliptic.GaloisTransfer.SL2.TorusEvaluation
import Langlands.Stabilization.Elliptic.SL2.TorusTau

/-! # The regular stabilization formula for SL₂ in Labesse–Langlands coordinates: proof -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.GaloisTransfer.SL2

open _root_.Langlands.Stabilization.Elliptic.SL2 hiding NeutralTransfer TorusTransfer TransferIndex TransferStatement SpecializationStatement

open Global GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.EllipticSL2
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

namespace SpecializationProof

variable {F : Type} [Field F] [NumberField F]

/-- Two relabellings compose. -/
theorem relabel_trans {b b' b'' : GeometricClass F (group F)} (h : b = b') (h' : b' = b'')
    (a : AdelicClasses F (group F) b) :
    relabel h' (relabel h a) = relabel (h.trans h') a := by
  subst h; subst h'; rfl

/-- The quadratic sign of an adelic class is `1` or `-1`. -/
theorem sign_eq_one_or {d : F} [Fact (¬ IsSquare d)] (z : Torus d) (hz : z.val.val.im ≠ 0)
    (L : Labels z) (a : AdelicClasses F (group F) (geometric z)) :
    sign d (L.adelic a) = 1 ∨ sign d (L.adelic a) = -1 := by
  have h := (((determinant F d).2.2.2 z hz).2.2.2 L).2.2.2 a
  by_cases ha : a ∈ Set.range (localize F (group F) (geometric z))
  · rw [Set.indicator_of_mem ha] at h
    left
    linear_combination 2 * h
  · rw [Set.indicator_of_notMem ha] at h
    right
    linear_combination 2 * h

/-- The quadratic sign is `1` exactly on the rational locus. -/
theorem sign_eq_one_iff {d : F} [Fact (¬ IsSquare d)] (z : Torus d) (hz : z.val.val.im ≠ 0)
    (L : Labels z) (a : AdelicClasses F (group F) (geometric z)) :
    sign d (L.adelic a) = 1 ↔ a ∈ Set.range (localize F (group F) (geometric z)) := by
  obtain ⟨-, -, hinj, hL⟩ := (determinant F d).2.2.2 z hz
  rw [(hL L).2.1 a]
  constructor
  · rintro ⟨c, hc, -⟩
    exact ⟨c, hc⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, hc, fun c' hc' => hinj (hc'.trans hc.symm)⟩

/-- On a group of order two a character is a sign at the nontrivial element,
and it is trivial exactly when that sign is `1`. -/
theorem character_of_card_two {K : Type*} [Group K] (hK : Nat.card K = 2) (χ : K →* ℂˣ)
    (κ : K) (hκ : κ ≠ 1) :
    ((χ κ : ℂ) = 1 ∨ (χ κ : ℂ) = -1) ∧ (χ = 1 ↔ (χ κ : ℂ) = 1) := by
  exact ⟨character_sign_of_card_eq_two hK hκ χ, character_eq_one_iff_of_card_eq_two hK hκ χ⟩

/-- The identity twisting of `SL₂` gives regular elliptic obstruction data at every
strongly regular elliptic class. -/
theorem setting_datum_isRegularElliptic (a : Choice F (group F)) (hq : IsQuasiSplit (group F))
    (hsc : IsSimplyConnected a.derived)
    (hder : ∀ b : Choice F (group F), IsSimplyConnected b.derived)
    (z : StrongClass F (group F)) : ((setting a hq hsc).datum z).IsRegularElliptic := by
  refine ⟨hq, hq.isConnectedReductive, hder _, a.isCover.isDerivedSubgroup, hsc,
    z.rep.centralizer, z.rep.elliptic, fun σ => ⟨1, fun x => ?_⟩⟩
  simp only [map_one, one_mul, inv_one, mul_one]
  rfl

/-- At a nontrivial element of a Kottwitz group of order two, the selected
obstruction character is the quadratic sign of the adelic class. -/
theorem obs_eq_sign (hTN : GlobalTorusTateNakayamaStatement)
    (S : RegularSetting F (group F)) (z : StrongClass F S.J)
    (hreg : (S.datum z).IsRegularElliptic) (hcard : Nat.card (kottwitzGroup z.rep.a) = 2)
    {d : F} [Fact (¬ IsSquare d)] (w : Torus d) (hw : w.val.val.im ≠ 0) (L : Labels w)
    (h : S.e.image z = geometric w) (a : AdelicClasses F (group F) (S.e.image z))
    (κ : kottwitzGroup z.rep.a) (hκ : κ ≠ 1) :
    (S.obs z a κ : ℂ) = sign d (L.adelic (relabel h a)) := by
  obtain ⟨-, hall⟩ := globalObstruction hTN (S.datum z) hreg
  obtain ⟨⟨χ₀, hχ₀, -⟩, hprop⟩ := hall a
  have hobs : (S.datum z).HasObstruction a (S.obs z a) := Classical.epsilon_spec ⟨χ₀, hχ₀⟩
  have hloc := (hprop _ hobs).2.1
  obtain ⟨hpm, htriv⟩ := character_of_card_two hcard (S.obs z a) κ hκ
  have hs := sign_eq_one_iff w hw L (relabel h a)
  rw [relabel_mem_range_iff] at hs
  have key : (S.obs z a κ : ℂ) = 1 ↔ sign d (L.adelic (relabel h a)) = 1 :=
    htriv.symm.trans (hloc.trans hs.symm)
  rcases hpm with h1 | h1 <;> rcases sign_eq_one_or w hw L (relabel h a) with h2 | h2
  · rw [h1, h2]
  · exact absurd (key.mp h1) (by rw [h2]; norm_num)
  · exact absurd (key.mpr h2) (by rw [h1]; norm_num)
  · rw [h1, h2]

/-- The κ-orbital integral at the identity of the Kottwitz group is the stable
orbital integral. -/
theorem kappaOrbital_one (S : RegularSetting F (group F)) (m : RegularOrbitalData S.e)
    (f : AdelicGroupPoints F (group F) → ℂ) (z : StrongClass F S.J) :
    S.kappaOrbital m f ⟨z, 1⟩ = m.stableOrbital f z := by
  simp only [RegularSetting.kappaOrbital, RegularSetting.weighted, map_one, Units.val_one,
    one_mul]
  rfl

/-- The κ-orbital integral at a nontrivial element of the Kottwitz group, in trace
coordinates. -/
theorem kappaOrbital_torus (hTN : GlobalTorusTateNakayamaStatement)
    {p : ∀ E : Quadratics F, Presentation E} {I : TraceIndex p}
    {e : EllipticTrace F ≃ StrongClass F (group F)}
    (a : Choice F (group F)) (hq : IsQuasiSplit (group F)) (hsc : IsSimplyConnected a.derived)
    (m : RegularOrbitalData (InnerIdentification.refl (group F)))
    (V : TorusVolumes p) (N : OrbitalData I m.dg) (f : AdelicGroupPoints F (group F) → ℂ)
    (himg : ∀ t, (InnerIdentification.refl (group F)).image (e t) = I.cl t)
    (hnorm : ∀ t (h : (InnerIdentification.refl (group F)).image (e t) = I.cl t)
      (a' : AdelicClasses F (group F) ((InnerIdentification.refl (group F)).image (e t))),
      m.normalized f (e t) a' = traceVolume I V t * N.value f t (relabel h a') / 2)
    (hfin : ∀ t, (Function.support (N.value f t)).Finite)
    (hreg : ∀ z, ((setting a hq hsc).datum z).IsRegularElliptic)
    (E : Quadratics F) (z : RegularPoints (p E).d) [Fact (¬ IsSquare (p E).d)]
    (hcard : Nat.card (kottwitzGroup (e (I.tr ⟨E, z⟩)).rep.a) = 2)
    (κ : kottwitzGroup (e (I.tr ⟨E, z⟩)).rep.a) (hκ : κ ≠ 1) (P : Labels z.val) :
    (setting a hq hsc).kappaOrbital m f ⟨e (I.tr ⟨E, z⟩), κ⟩ =
      traceVolume I V (I.tr ⟨E, z⟩) *
        (∑' b, sign (p E).d (P.adelic (I.atPoint E z b)) * N.value f (I.tr ⟨E, z⟩) b) / 2 := by
  have h' : (setting a hq hsc).e.image (e (I.tr ⟨E, z⟩)) = geometric z.val :=
    (himg _).trans (I.cl_spec E z)
  let g : AdelicClasses F (group F) (I.cl (I.tr ⟨E, z⟩)) → ℂ := fun b =>
    sign (p E).d (P.adelic (I.atPoint E z b)) *
      (traceVolume I V (I.tr ⟨E, z⟩) * N.value f (I.tr ⟨E, z⟩) b / 2)
  have hterm : ∀ a' : AdelicClasses F (group F) ((setting a hq hsc).e.image (e (I.tr ⟨E, z⟩))),
      (setting a hq hsc).weighted m f ⟨e (I.tr ⟨E, z⟩), κ⟩ a' = g (relabel (himg _) a') := by
    intro a'
    have hs := obs_eq_sign hTN (setting a hq hsc) (e (I.tr ⟨E, z⟩)) (hreg _) hcard z.val
      z.property P h' a' κ hκ
    have hrel : relabel h' a' = I.atPoint E z (relabel (himg _) a') :=
      (relabel_trans (himg _) (I.cl_spec E z) a').symm
    simp only [RegularSetting.weighted, g]
    rw [hs, hrel, hnorm _ (himg _) a']
  have hsupp : (Function.support g).Finite := (hfin (I.tr ⟨E, z⟩)).subset (fun b hb => by
    simp only [Function.mem_support, g] at hb ⊢
    intro h0
    apply hb
    rw [h0]
    ring)
  unfold RegularSetting.kappaOrbital
  rw [finsum_congr hterm]
  refine ((finsum_comp_equiv (relabel (himg _)) (f := g)).trans
    (tsum_eq_finsum hsupp : ∑' b, g b = ∑ᶠ b, g b).symm).trans ?_
  have : ∀ b, g b = traceVolume I V (I.tr ⟨E, z⟩) / 2 *
      (sign (p E).d (P.adelic (I.atPoint E z b)) * N.value f (I.tr ⟨E, z⟩) b) := by
    intro b
    simp only [g]
    ring
  rw [tsum_congr this, tsum_mul_left]
  ring

open Classical in
/-- The Labesse–Langlands weights from the volume factors and the orbital integrals,
extended by zero off the nonsplit traces. -/
def traceWeights {p : ∀ E : Quadratics F, Presentation E} (I : TraceIndex p)
    {dg : AdelicVolume F (group F)} (N : OrbitalData I dg) (V : TorusVolumes p)
    (f : AdelicGroupPoints F (group F) → ℂ) : Weights F := fun b a =>
  if h : ∃ t, I.cl t = b then
    traceVolume I V h.choose * N.value f h.choose (relabel h.choose_spec.symm a)
  else 0

/-- At a nonsplit trace the weight is the volume factor times the orbital integral. -/
theorem traceWeights_cl {p : ∀ E : Quadratics F, Presentation E} (I : TraceIndex p)
    {dg : AdelicVolume F (group F)} (N : OrbitalData I dg) (V : TorusVolumes p)
    (f : AdelicGroupPoints F (group F) → ℂ) (t : EllipticTrace F)
    (a : AdelicClasses F (group F) (I.cl t)) :
    traceWeights I N V f (I.cl t) a = traceVolume I V t * N.value f t a := by
  have hex : ∃ t', I.cl t' = I.cl t := ⟨t, rfl⟩
  have key : ∀ (t' : EllipticTrace F) (h' : I.cl t' = I.cl t), t' = t →
      traceVolume I V t' * N.value f t' (relabel h'.symm a) =
        traceVolume I V t * N.value f t a := by
    intro t' h' ht
    subst ht
    rfl
  unfold traceWeights
  split
  · rename_i h
    exact key _ h.choose_spec (I.cl.injective h.choose_spec)
  · rename_i h
    exact absurd hex h

/-- The weights are compatible with relabelling along an equality of geometric classes. -/
theorem traceWeights_relabel {p : ∀ E : Quadratics F, Presentation E} (I : TraceIndex p)
    {dg : AdelicVolume F (group F)} (N : OrbitalData I dg) (V : TorusVolumes p)
    (f : AdelicGroupPoints F (group F) → ℂ) {b b' : GeometricClass F (group F)} (h : b = b')
    (a : AdelicClasses F (group F) b) :
    traceWeights I N V f b' (relabel h a) = traceWeights I N V f b a := by
  subst h
  rfl

/-- The second assertion of the specialization: evaluation of the stable orbital
integral on each norm-one torus. -/
def TorusEvaluation : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ∀ E : Quadratics F, Presentation E)
    (I : TraceIndex p) (e : EllipticTrace F ≃ StrongClass F (group F))
    {L : MatrixLGroup Gal(AlgebraicClosure F/F)} (M : DualModel F (group F) L)
    (R : TripleSection F L) (B : TransferIndex I e M R) (T : R.Tests)
    (E : Quadratics F) (z : RegularPoints (p E).d),
    (T (B.index (some E))).measures.stableOrbital (T (B.index (some E))).f
        ((B.torus E).classes z).val =
      B.mass T E * torusValue (B.torusTests T) E z / 2

/-- The torus evaluation: the stable orbital integral on a commutative group, with the
relative Tamagawa factor `2` of a torus isomorphic to the norm-one torus. -/
theorem torusEvaluation : TorusEvaluation := by
  intro F _ _ p I e L M R B T E z
  have h := TransferIndex.stableOrbital_torus_eq B T E z
  dsimp only at h
  rw [h, tauOne_eq_two (p E).nonsquare (B.torus E).iso ((B.torus E).classes z).val.rep.a
    (TorusOrbital.isIso_inclusion (points_comm_of_iso (B.torus E).iso)
      ((B.torus E).classes z).val.rep)]
  push_cast
  rfl

/-- The torus terms of Labesse–Langlands: the volume of the endoscopic group times the
value of the pulled back test function. -/
def torusWeights {p : ∀ E : Quadratics F, Presentation E} {I : TraceIndex p}
    {e : EllipticTrace F ≃ StrongClass F (group F)}
    {L : MatrixLGroup Gal(AlgebraicClosure F/F)} {M : DualModel F (group F) L}
    {R : TripleSection F L} (B : TransferIndex I e M R) (T : R.Tests) :
    TorusPoints p → ℂ := fun v =>
  B.mass T v.1 * torusValue (B.torusTests T) v.1 v.2

end SpecializationProof

open SpecializationProof in
/-- Regular stabilization of `SL₂` in Labesse–Langlands coordinates for every
transfer index of a section of general elliptic triples. -/
theorem specialization : SpecializationStatement := by
  have hTorus : TorusEvaluation := torusEvaluation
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
  obtain ⟨hTn, hTs⟩ :=
    coefficients_of regularCoefficient endoscopicPairCorrespondence strongIndex F p I e he L M R B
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
          rw [← hTorus F p I e M R B T E z, h, hk]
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
        refine (hTorus F p I e M R B T E z).trans (Eq.trans ?_
          (kappaOrbital_torus hTN a hq hsc m V N f himg hnorm hfin hreg E z (hcard E z)
            κ hκ P).symm)
        rw [h2']
  -- finiteness of the torus terms
  have hPfin : B.TraceMatching T N V f →
      (Function.support (torusWeights B T)).Finite := by
    intro hTM
    refine (hTset.preimage' (f := I.tr) (fun t _ => ?_)).subset ?_
    · have h2 : Nat.card {v : TorusPoints p // I.tr v = t} ≠ 0 := by
        rw [I.card t]
        norm_num
      have := Nat.finite_of_card_ne_zero h2
      exact Set.finite_coe_iff.mp this
    · intro v hv
      by_contra hvt
      have hv' : torusWeights B T v ≠ 0 := hv
      apply hv'
      have : Fact (¬ IsSquare (p v.1).d) := ⟨(p v.1).nonsquare⟩
      obtain ⟨P⟩ := ((determinant F (p v.1).d).2.2.2 v.2.val v.2.property).1
      have h2 := hTM.2 v.1 v.2 P
      simp only [torusWeights]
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
    rw [hTn.2.2.1, ← finsum_comp_equiv B.neutral.classes, finsum_congr h1,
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
      simp only [Function.mem_support, Set.mem_preimage, torusWeights] at hz ⊢
      intro h0
      apply hz
      rw [h0, zero_div]
    unfold TripleSection.stableTerm
    rw [(hTs E (D E)).2.2.1, ← finsum_comp_equiv (B.torus E).classes,
      finsum_congr (fun z => hTorus F p I e M R B T E z), ← tsum_eq_finsum (L := SummationFilter.unconditional _) hsupp,
      tsum_div_const, tsum_mul_left]
    push_cast
    ring
  -- the expansion of the regular term
  have hexp : R.Matches (setting a hq hsc) M m f T → N.elliptic f V =
      (∑' t, traceVolume I V t * N.stable f t) / 2 +
        ∑' E, (1 / 4 : ℂ) * B.mass T E * ∑' z, torusValue (B.torusTests T) E z := by
    intro hm
    obtain ⟨-, h2⟩ := hiff.mp hm
    have hU : HasTorusTerms (traceWeights I N V f) (torusWeights B T) := by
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
      simp only [torusWeights]
      rw [h2 E z P]
    obtain ⟨-, -, -, -, hD⟩ := hLLU (torusWeights B T) hU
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
    have hsumE : ∀ E, ((D E).iota : ℂ) * ∑' z, torusWeights B T ⟨E, z⟩ =
        (1 / 4 : ℂ) * B.mass T E * ∑' z, torusValue (B.torusTests T) E z := by
      intro E
      simp only [torusWeights]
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
      unfold TripleSection.coefficient
      rw [(hTs E (D E)).2.2.2.1, (hTs E (D E)).2.2.2.2]
      push_cast
      ring
    rw [← finsum_mem_univ, finsum_mem_inter_support_eq' _ Set.univ (Set.range B.index)
      (fun x hx => ⟨fun _ => hsub hx, fun _ => trivial⟩), finsum_mem_range B.index.injective]
    rw [finsum_option]
    · rw [finsum_congr hcoeffE, ← tsum_eq_finsum (L := SummationFilter.unconditional _) hsuppE]
      unfold TripleSection.coefficient
      rw [hTn.2.2.2, hstableNone hm]
      push_cast
      ring
    · refine hsuppE.subset (fun E hE => ?_)
      simp only [Function.mem_support, Function.comp_apply] at hE ⊢
      rwa [hcoeffE] at hE
  refine ⟨hiff, fun E z => hTorus F p I e M R B T E z, hreg3,
    fun hm => ⟨hstableNone hm, hstableSome hm, ?_, hfinsum hm⟩⟩
  rw [hreg3, hexp hm, hfinsum hm]

end Langlands.Stabilization.Elliptic.GaloisTransfer.SL2
