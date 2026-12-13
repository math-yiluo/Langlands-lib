import Langlands.Representation.Jacquet.LocalCharacterComparison
import Langlands.Representation.Jacquet.OppositeIwahoriBasisAbstract
import Langlands.Representation.Jacquet.StablePairingProof
import Langlands.Representation.Hecke.NondegenerateModuleEquivalenceProof

/-! # Local character descent for noncentral positive elements -/

noncomputable section

namespace Langlands.Jacquet.ContractingTrace

open HarmonicAnalysis JacquetLanglands MeasureTheory

variable {G : Type} [Group G] [TopologicalSpace G]
  {V : Type} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ G V} {N M O : Subgroup G} {K : OpenSubgroup G} {t : G}

/-- Positivity on the two radical pieces, without a condition on the middle piece. -/
def Positive (K : OpenSubgroup G) (N O : Subgroup G) (y : G) : Prop :=
  (∀ u ∈ K.toSubgroup ⊓ N, y * u * y⁻¹ ∈ K) ∧
  (∀ l ∈ K.toSubgroup ⊓ O, y⁻¹ * l * y ∈ K)

section Algebra
variable [IsTopologicalGroup G]

omit [IsTopologicalGroup G] in
private theorem translate_lower (v : fixedVectors ρ K.toSubgroup) (y : G)
    (hl : ∀ l ∈ K.toSubgroup ⊓ O, y⁻¹ * l * y ∈ K)
    (l : G) (hl' : l ∈ K.toSubgroup ⊓ O) : ρ l (ρ y v.val) = ρ y v.val := by
  have e : l * y = y * (y⁻¹ * l * y) := by group
  rw [← Module.End.mul_apply, ← map_mul, e, map_mul, Module.End.mul_apply,
    show ρ (y⁻¹ * l * y) v.val = v.val from v.property ⟨_, hl l hl'⟩]

private theorem left_mul (hρ : IsSmooth ρ) (hK : IsCompact (K : Set G))
    (h : IsIwahoriContraction K N M O t) (ht : ∀ m ∈ M, m * t = t * m)
    (y : G) (hy : Positive K N O y) :
    compressedAction ρ hρ K hK (t * y) =
      compressedAction ρ hρ K hK t * compressedAction ρ hρ K hK y := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change Compact.averageMap ρ hρ K hK (ρ (t * y) v.val) =
    Compact.averageMap ρ hρ K hK (ρ t (Compact.averageMap ρ hρ K hK (ρ y v.val)))
  rw [map_mul, Module.End.mul_apply]
  symm
  apply map_averageMap_of_forall_eq ρ hρ K hK
    ((Compact.averageMap ρ hρ K hK).comp (ρ t)) (ρ y v.val)
  intro k
  obtain ⟨l, hl, m, hm, u, hu, e⟩ := h.factor k.val⁻¹ (K.inv_mem k.property)
  have he : k.val = u⁻¹ * m⁻¹ * l⁻¹ := by rw [← inv_inv k.val, e]; group
  change Compact.averageMap ρ hρ K hK (ρ t (ρ k.val (ρ y v.val))) = _
  rw [he, map_mul, Module.End.mul_apply,
    translate_lower v y hy.2 _ ((K.toSubgroup ⊓ O).inv_mem hl)]
  have he' : t * (u⁻¹ * m⁻¹) = (t * u⁻¹ * t⁻¹ * m⁻¹) * t := by
    rw [mul_assoc (t * u⁻¹ * t⁻¹), ht _ (M.inv_mem hm.2)]; group
  rw [← Module.End.mul_apply (ρ t), ← map_mul, he', map_mul, Module.End.mul_apply]
  exact averageMap_apply_of_mem ρ hρ K hK
    (K.mul_mem (h.upper _ ((K.toSubgroup ⊓ N).inv_mem hu)).1 (K.inv_mem hm.1)) _

private theorem descend (hρ : IsSmooth ρ) (hK : IsCompact (K : Set G))
    (h : IsIwahoriContraction K N M O t) (hMN : M ≤ Subgroup.normalizer N)
    (hJ : IsSmooth (action ρ N M hMN))
    (hKM : IsCompact (K.comap M.subtype continuous_subtype_val : Set M))
    (b : M) (hb : ∀ l ∈ K.toSubgroup ⊓ O, b.val⁻¹ * l * b.val ∈ K)
    (v : fixedVectors ρ K.toSubgroup) :
    fixedJacquetMap ρ N M hMN K.toSubgroup (compressedAction ρ hρ K hK b.val v) =
    compressedAction (action ρ N M hMN) hJ _ hKM b
      (fixedJacquetMap ρ N M hMN K.toSubgroup v) := by
  let KM := K.comap M.subtype continuous_subtype_val
  let J := action ρ N M hMN
  let p := Compact.averageMap J hJ KM hKM
  apply Subtype.ext
  change mk ρ N (compressedAction ρ hρ K hK b.val v : V) = p (J b (mk ρ N v.val))
  rw [← Compact.averageMap_id J hJ KM hKM (mk ρ N (compressedAction ρ hρ K hK b.val v : V))
    (fixedJacquetMap ρ N M hMN K.toSubgroup (compressedAction ρ hρ K hK b.val v)).property]
  apply map_averageMap_of_forall_eq ρ hρ K hK (p.comp (mk ρ N)) (ρ b.val v.val)
  intro k
  obtain ⟨l, hl, m, hm, u, hu, e⟩ := h.factor k.val⁻¹ (K.inv_mem k.property)
  have he : k.val = u⁻¹ * m⁻¹ * l⁻¹ := by rw [← inv_inv k.val, e]; group
  change p (mk ρ N (ρ k.val (ρ b.val v.val))) = _
  rw [he, map_mul, Module.End.mul_apply, translate_lower v b.val hb _
    ((K.toSubgroup ⊓ O).inv_mem hl), map_mul, Module.End.mul_apply,
    mk_apply_subgroup ρ N ⟨_, N.inv_mem hu.2⟩]
  let a : M := ⟨m⁻¹, M.inv_mem hm.2⟩
  change p (mk ρ N (ρ a.val (ρ b.val v.val))) = p (action ρ N M hMN b (mk ρ N v.val))
  rw [← action_mk ρ N M hMN a, action_mk ρ N M hMN b]
  exact averageMap_apply_of_mem J hJ KM hKM (k := a) (K.inv_mem hm.1) _

theorem trace_eq (hρ : IsAdmissible ρ) (hK : IsCompact (K : Set G))
    (h : IsIwahoriContraction K N M O t) (ht : ∀ m ∈ M, m * t = t * m)
    (hMN : M ≤ Subgroup.normalizer N) (hJ : IsSmooth (action ρ N M hMN))
    (hKM : IsCompact (K.comap M.subtype continuous_subtype_val : Set M))
    (b : M) (hb : Positive K N O (t⁻¹ * b.val)) :
    LinearMap.trace ℂ _ (compressedAction ρ hρ.1 K hK b.val) =
    LinearMap.trace ℂ _ (compressedAction (action ρ N M hMN) hJ _ hKM b) := by
  let y := t⁻¹ * b.val
  have he : t * y = b.val := mul_inv_cancel_left _ _
  have hy : y ∈ M := M.mul_mem (M.inv_mem h.mem_levi) b.property
  let C := compressedAction ρ hρ.1 K hK
  have hleft : C (t * y) = C t * C y := left_mul hρ.1 hK h ht y hb
  have hc : Commute (C t) (C y) := by
    change C t * C y = _
    rw [← hleft, ← ht y hy]
    exact compressedAction_mul_of_factor ρ hρ.1 K hK N M O h.factor y t hb.1
      (fun l hl => (h.lower l hl).1) (fun m hm => (h.levi m hm).1)
  rw [he] at hleft
  change LinearMap.trace ℂ _ (C b.val) = _
  rw [hleft]
  apply trace_compressedAction_mul_of_iwahoriContraction ρ hρ.1 hK h hMN (hρ.2 K) (C y) hc
  intro v
  change fixedJacquetMap ρ N M hMN K.toSubgroup ((C t * C y) v) = _
  rw [← hleft]
  apply descend hρ.1 hK h hMN hJ hKM b _ v
  intro l hl
  rw [← he, show (t * y)⁻¹ * l * (t * y) = y⁻¹ * (t⁻¹ * l * t) * y by group]
  exact hb.2 _ (h.lower l hl)

end Algebra

section Tests
variable [NonarchimedeanGroup G] [T2Space G] [LocallyCompactSpace G]
  [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]

private theorem coset_trace (hρ : IsAdmissible ρ) (μ : Measure G) [μ.IsHaarMeasure]
    (hK : IsCompact (K : Set G)) (g : G) :
    Character.distribution μ ρ hρ (Hecke.TestFunction.leftTranslate g
      (Hecke.HeckeAlgebra.normalizedIndicator μ K hK)) =
      LinearMap.trace ℂ _ (compressedAction ρ hρ.1 K hK g) := by
  let ε : SchwartzBruhat G := Hecke.HeckeAlgebra.normalizedIndicator μ K hK
  let f := Hecke.TestFunction.leftTranslate g ε
  let E := fixedVectors ρ K.toSubgroup
  let : FiniteDimensional ℂ E := hρ.2 K
  let p := Hecke.fixedProjection μ ρ hρ.1 K hK
  let j := (ρ g).comp E.subtype
  have hfactor : (Character.finiteRankIntegratedAction μ ρ hρ f).val = j.comp p := by
    rw [Character.finiteRankIntegratedAction_coe]
    exact LinearMap.ext fun v => Hecke.integratedAction_leftTranslate μ ρ hρ.1 g ε v
  have hp (v : V) : (p v : V) = Compact.averageMap ρ hρ.1 K hK v := by
    let A := Hecke.heckeAction μ ρ hρ.1 (Hecke.HeckeAlgebra.normalizedIndicator μ K hK)
    change A v = _
    have hA := map_averageMap_of_forall_eq ρ hρ.1 K hK A v (A v)
      (fun k => Hecke.Homomorphism.heckeAction_normalizedIndicator_translate μ ρ hρ.1 K hK
        k.property v)
    change Hecke.heckeAction μ ρ hρ.1 (Hecke.HeckeAlgebra.normalizedIndicator μ K hK)
      (Compact.averageMap ρ hρ.1 K hK v) = A v at hA
    rw [Hecke.heckeAction_normalizedIndicator_of_fixed μ ρ hρ.1 K hK
      (Compact.averageMap_mem_fixedVectors ρ hρ.1 K hK v)] at hA
    exact hA.symm
  have hcomp : p.comp j = compressedAction ρ hρ.1 K hK g :=
    LinearMap.ext fun v => Subtype.ext (hp (ρ g (v : V)))
  exact (FiniteRankEnd.trace_eq_of_factorization _ p j hfactor).trans
    (congrArg (LinearMap.trace ℂ _) hcomp)

open Hecke Hecke.NondegenerateEquivalence in
private theorem from_cosets (hρ : IsAdmissible ρ) (μ : Measure G) [μ.IsHaarMeasure]
    (hK : IsCompact (K : Set G)) (f : SchwartzBruhat G)
    (hf : ∀ k : K, ∀ x, f (x * (k : G)) = f x) {c : ℂ}
    (hc : ∀ x ∈ Function.support f,
      LinearMap.trace ℂ _ (compressedAction ρ hρ.1 K hK x) = c) :
    Character.distribution μ ρ hρ f = c * ∫ x, f x ∂μ := by
  let e := HeckeAlgebra.normalizedIndicator μ K hK
  let A : HeckeAlgebra μ →ₗ[ℂ] ℂ := Character.distribution μ ρ hρ
  have he : integratedAction μ (regular μ) (regular_smooth μ) f e = f :=
    (integrated_regular μ f e).trans
      (HeckeAlgebra.mul_normalizedIndicator_of_rightInvariant μ K hK f hf)
  change A f = _
  conv_lhs => rw [← he, integratedAction_dual]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hx : f x = 0
  · simp [hx]
  have h : A (regular μ x e) = c := (coset_trace hρ μ hK x).trans (hc x hx)
  rw [h, mul_comm]

end Tests

/-- Uniqueness of the three factors on the big cell. -/
def UniqueFactors (N M O : Subgroup G) : Prop :=
  ∀ l ∈ O, ∀ m ∈ M, ∀ u ∈ N, ∀ l' ∈ O, ∀ m' ∈ M, ∀ u' ∈ N,
    l * m * u = l' * m' * u' → l = l' ∧ m = m' ∧ u = u'

section Shrink
variable [IsTopologicalGroup G]

omit [IsTopologicalGroup G] in
private theorem inf_contraction (hu : UniqueFactors N M O)
    (hb : HasOppositeIwahoriContractionBasis N M O t) {L : OpenSubgroup G}
    (h : IsIwahoriContraction K N M O t) (h' : IsIwahoriContraction L N M O t) :
    IsIwahoriContraction (K ⊓ L) N M O t where
  mem_levi := h.mem_levi
  factor := by
    intro k hk
    obtain ⟨l, hl, m, hm, u, hn, e⟩ := h.factor k hk.1
    obtain ⟨l', hl', m', hm', u', hn', e'⟩ := h'.factor k hk.2
    obtain ⟨rfl, rfl, rfl⟩ := hu _ hl.2 _ hm.2 _ hn.2 _ hl'.2 _ hm'.2 _ hn'.2 (e.symm.trans e')
    exact ⟨l, ⟨⟨hl.1, hl'.1⟩, hl.2⟩, m, ⟨⟨hm.1, hm'.1⟩, hm.2⟩, u, ⟨⟨hn.1, hn'.1⟩, hn.2⟩, e⟩
  upper := fun u hu => by
    have H := h.upper u ⟨hu.1.1, hu.2⟩
    exact ⟨⟨H.1, (h'.upper u ⟨hu.1.2, hu.2⟩).1⟩, H.2⟩
  levi := fun m hm => by
    have H := h.levi m ⟨hm.1.1, hm.2⟩
    exact ⟨⟨H.1, (h'.levi m ⟨hm.1.2, hm.2⟩).1⟩, H.2⟩
  lower := fun l hl => by
    have H := h.lower l ⟨hl.1.1, hl.2⟩
    exact ⟨⟨H.1, (h'.lower l ⟨hl.1.2, hl.2⟩).1⟩, H.2⟩
  exhaust := by
    intro x hx
    obtain ⟨A, -, hA, ha, -⟩ := hb _ (K ⊓ L).isOpen (K ⊓ L).one_mem
    obtain ⟨s, hs⟩ := ha.exhaust x hx
    exact ⟨s, hA hs⟩
  contract := by
    intro A
    obtain ⟨s, hs⟩ := h.contract A
    exact ⟨s, fun l hl => hs l ⟨hl.1.1, hl.2⟩⟩

private theorem shrink (hu : UniqueFactors N M O) (hN : M ≤ Subgroup.normalizer N)
    (hO : M ≤ Subgroup.normalizer O) (ht : ∀ m ∈ M, m * t = t * m)
    (hb : HasOppositeIwahoriContractionBasis N M O t)
    (h : IsIwahoriContraction K N M O t) (ho : IsIwahoriContraction K O M N t⁻¹)
    (W : Set G) (hW : IsOpen W) (hw : 1 ∈ W) :
    ∃ J : OpenSubgroup G, IsCompact (J : Set G) ∧ (J : Set G) ⊆ W ∧
      IsIwahoriContraction J N M O t ∧ ∀ y ∈ M, Positive K N O y → Positive J N O y := by
  obtain ⟨L, hL, hLW, hL', -⟩ := hb _ (hW.inter K.isOpen) ⟨hw, K.one_mem⟩
  obtain ⟨a, ha⟩ := ho.contract L
  simp only [inv_pow, inv_inv] at ha
  obtain ⟨b, hb'⟩ := h.contract L
  let p := t ^ a
  let q := t ^ b
  have hp := M.pow_mem h.mem_levi a
  have hq := M.pow_mem h.mem_levi b
  have hconj (z : G) (hz : z ∈ M) := h.conj_of_normalizes z (hN hz)
    (Subgroup.le_normalizer hz) (hO hz) (ht z hz)
  let J := L ⊓ (conjOpenSubgroup p K ⊓ conjOpenSubgroup q⁻¹ K)
  have hj : IsIwahoriContraction J N M O t := inf_contraction hu hb hL'
    (inf_contraction hu hb (hconj p hp) (hconj q⁻¹ (M.inv_mem hq)))
  have hmem (x : G) : x ∈ J ↔ x ∈ L ∧ p⁻¹ * x * p ∈ K ∧ q * x * q⁻¹ ∈ K := by
    simp only [J, OpenSubgroup.mem_inf, mem_conjOpenSubgroup, inv_inv]
  refine ⟨J, hL.of_isClosed_subset J.isClosed (fun _ hx => hx.1),
    fun _ hx => (hLW hx.1).1, hj, fun y hy hpos => ⟨?_, ?_⟩⟩
  · intro u hu
    have hn := (Subgroup.mem_normalizer_iff.mp (hN hy) u).mp hu.2
    have he : p⁻¹ * (y * u * y⁻¹) * p ∈ K := by
      have hc : Commute p⁻¹ y := ((Commute.pow_right (ht y hy) a).symm).inv_left
      have e := conj_conj_of_commute hc u
      rw [inv_inv] at e
      rw [e]
      exact hpos.1 _ ⟨((hmem u).mp hu.1).2.1, (Subgroup.mem_normalizer_iff''.mp (hN hp) u).mp hu.2⟩
    have hl : y * u * y⁻¹ ∈ L := by
      have H := ha _ ⟨he, (Subgroup.mem_normalizer_iff''.mp (hN hp) _).mp hn⟩
      simpa only [p, mul_assoc, mul_inv_cancel, one_mul, mul_one, mul_inv_cancel_left] using H
    exact (hmem _).mpr ⟨hl, he, (h.upper_pow b _ ⟨(hLW hl).2, hn⟩).1⟩
  · intro l hl
    have hn := (Subgroup.mem_normalizer_iff''.mp (hO hy) l).mp hl.2
    have he : q * (y⁻¹ * l * y) * q⁻¹ ∈ K := by
      have hc : Commute q y⁻¹ := ((Commute.pow_right (ht y hy) b).symm).inv_right
      have e := conj_conj_of_commute hc l
      rw [inv_inv] at e
      rw [e]
      exact hpos.2 _ ⟨((hmem l).mp hl.1).2.2, (Subgroup.mem_normalizer_iff.mp (hO hq) l).mp hl.2⟩
    have hm : y⁻¹ * l * y ∈ L := by
      have H := hb' _ ⟨he, (Subgroup.mem_normalizer_iff.mp (hO hq) _).mp hn⟩
      simpa only [q, mul_assoc, inv_mul_cancel, one_mul, mul_one, inv_mul_cancel_left] using H
    refine (hmem _).mpr ⟨hm, ?_, he⟩
    simpa only [p, inv_pow, inv_inv] using! (ho.upper_pow a _ ⟨(hLW hm).2, hn⟩).1

end Shrink

variable [NonarchimedeanGroup G] [T2Space G] [LocallyCompactSpace G]
  [TotallyDisconnectedSpace G]

/-- A positive translate of a central contraction admits character descent. -/
theorem character (hu : UniqueFactors N M O) (hN : M ≤ Subgroup.normalizer N)
    (hO : M ≤ Subgroup.normalizer O) (ht : ∀ m ∈ M, m * t = t * m)
    (hb : HasOppositeIwahoriContractionBasis N M O t)
    (h : IsIwahoriContraction K N M O t) (ho : IsIwahoriContraction K O M N t⁻¹)
    (hM : IsClosed (M : Set G)) (hρ : IsAdmissible ρ)
    (hJ : IsAdmissible (action ρ N M hN)) (m : M) (hp : Positive K N O (t⁻¹ * m.val))
    {c : ℂ} (hc : HasCharacterValue ρ hρ m.val c) :
    letI := hM.locallyCompactSpace
    HasCharacterValue (action ρ N M hN) hJ m c := by
  classical
  let := hM.locallyCompactSpace
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  obtain ⟨U, hU, hm, hval⟩ := hc μ
  obtain ⟨A, hA⟩ := NonarchimedeanGroup.is_nonarchimedean
    (((fun x : G => m.val * x) ⁻¹' U) ∩ (K : Set G))
    (((hU.preimage (continuous_const.mul continuous_id)).inter K.isOpen).mem_nhds
      ⟨by simpa using hm, K.one_mem⟩)
  intro ν _
  let W := (fun x : M => m.val⁻¹ * x.val) ⁻¹' (A : Set G)
  refine ⟨W, A.isOpen.preimage (continuous_const.mul continuous_subtype_val),
    by simp [W], ?_⟩
  intro f hf
  obtain ⟨L, -, -, hL⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance M {f} ⊤
  obtain ⟨S, hS, hSL⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.mp L.isOpen
  have h1S : (1 : G) ∈ S := Eq.mpr (congrArg ((1 : M) ∈ ·) hSL) L.one_mem
  obtain ⟨J, hJc, hJA, hj, hjp⟩ := shrink hu hN hO ht hb h ho _
    (A.isOpen.inter hS) ⟨A.one_mem, h1S⟩
  let JM := J.comap M.subtype continuous_subtype_val
  have hJM : IsCompact (JM : Set M) := hM.isClosedEmbedding_subtypeVal.isCompact_preimage hJc
  apply from_cosets hJ ν hJM f (fun k => (hL f (by simp)).2
    ⟨k.val, by change k.val ∈ (L : Set M); rw [← hSL]; exact (hJA k.property).2⟩)
  intro x hx
  let a := m.val⁻¹ * x.val
  have ha : a ∈ A := hf hx
  have haK : a ∈ K := (hA ha).2
  have haM : a ∈ M := M.mul_mem (M.inv_mem m.property) x.property
  have hpos : Positive J N O (t⁻¹ * x.val) := by
    apply hjp _ (M.mul_mem (M.inv_mem h.mem_levi) x.property)
    rw [show t⁻¹ * x.val = (t⁻¹ * m.val) * a by simp [a, mul_assoc]]
    set y := t⁻¹ * m.val
    constructor
    · intro u hu
      rw [show y * a * u * (y * a)⁻¹ = y * (a * u * a⁻¹) * y⁻¹ by group]
      exact hp.1 _ ⟨K.mul_mem (K.mul_mem haK hu.1) (K.inv_mem haK),
        (Subgroup.mem_normalizer_iff.mp (hN haM) u).mp hu.2⟩
    · intro l hl
      rw [show (y * a)⁻¹ * l * (y * a) = a⁻¹ * (y⁻¹ * l * y) * a by group]
      exact K.mul_mem (K.mul_mem (K.inv_mem haK) (hp.2 l hl)) haK
  rw [← trace_eq hρ hJc hj ht hN hJ.1 hJM x hpos, ← coset_trace hρ μ hJc]
  let ε : SchwartzBruhat G := Hecke.HeckeAlgebra.normalizedIndicator μ J hJc
  let g := Hecke.TestFunction.leftTranslate x.val ε
  have hs : Function.support g ⊆ U := by
    intro z hz
    have hk : x.val⁻¹ * z ∈ J := by
      by_contra hn
      apply hz
      change Hecke.HeckeAlgebra.normalizedIndicator μ J hJc (x.val⁻¹ * z) = 0
      rw [Hecke.HeckeAlgebra.normalizedIndicator_apply, Set.indicator_of_notMem hn, mul_zero]
    have he : m.val * (a * (x.val⁻¹ * z)) ∈ U := (hA (A.mul_mem ha (hJA hk).1)).1
    simpa [a, mul_assoc] using he
  have hmass : (∫ z, g z ∂μ) = 1 := by
    rw [← integral_mul_left_eq_self (fun z => g z) x.val]
    simp only [g, Hecke.TestFunction.leftTranslate_apply, inv_mul_cancel_left]
    exact Hecke.Homomorphism.integral_normalizedIndicator μ J hJc
  exact (hval g hs).trans (by rw [hmass, mul_one])

end Langlands.Jacquet.ContractingTrace
