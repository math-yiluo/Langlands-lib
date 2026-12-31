import Langlands.Stabilization.Local.WeightedPadic.IntertwiningLaurent
import Langlands.Stabilization.Local.Weighted.LeviHeightProof
import Langlands.Stabilization.Local.SpectralMeasureProof
import Langlands.Representation.Twist.ContinuousCharacterProof
import Langlands.Topology.LocallyProfiniteProof

/-! # Iwasawa coordinates and the integrand of a standard operator -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj Pointwise

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral Weighted
open Langlands.AlgebraicGeometry.PointTopology
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u v w r t

namespace StandardChart
open TwistPolynomial QuotientIntegration
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  (L : SourceLevi X M) (e : Weighted.HeightImage M.α ≃+ Λ)
  (τ : TemperedOmega.{u} M)

local notation "G₀" => rationalPoints X.G
local notation "M₀" => rationalPoints M.G
local notation "α₀" => rationalPoints.mapEquiv X.α
/-! ## Ordinary coordinates and the Iwasawa decomposition -/

private theorem originU (a : L.L.chart.U) :
    L.L.z * α₀ a.val = (L.L.chart.adU 1 a).val * L.L.z := by
  have h := (rationalTwist X.α).right_eq_left_ad (L.L.chart.j 1) a.val
  rw [← L.L.chart.restrict, L.L.origin, map_one, one_mul] at h
  exact h

def ordinary (q : M₀ × L.L.chart.U) : G₀ := L.L.chart.i q.1 * q.2.val

theorem embedding : IsClosedEmbedding (ordinary L) := by
  let h := (Homeomorph.refl M₀).prodCongr (L.L.chart.adU 1).symm.toHomeomorph
  have he : ordinary L = (Homeomorph.mulRight L.L.z⁻¹) ∘
      (fun q : M₀ × L.L.chart.U => (rationalTwist X.α).right (L.L.chart.j q.1) q.2.val) ∘ h := by
    funext q
    change L.L.chart.i q.1 * q.2.val =
      L.L.chart.j q.1 * α₀ ((L.L.chart.adU 1).symm q.2).val * L.L.z⁻¹
    rw [L.L.origin, mul_assoc _ L.L.z, originU, ContinuousMulEquiv.apply_symm_apply,
      ← mul_assoc, mul_inv_cancel_right]
  rw [he]
  exact (Homeomorph.mulRight _).isClosedEmbedding.comp (L.L.chart.product.comp h.isClosedEmbedding)

theorem commuteU (m : M₀) (a : L.L.chart.U) :
    ∃ b : L.L.chart.U, a.val * L.L.chart.i m = L.L.chart.i m * b.val := by
  obtain ⟨b, rfl⟩ := (L.L.chart.adU m).surjective a
  refine ⟨L.L.chart.adU 1 b, ?_⟩
  have h := (rationalTwist X.α).right_eq_left_ad (L.L.chart.j m) b.val
  rw [← L.L.chart.restrict, L.L.origin] at h
  change L.L.chart.i m * L.L.z * α₀ b.val = (L.L.chart.adU m b).val * (L.L.chart.i m * L.L.z) at h
  rw [mul_assoc, originU, ← mul_assoc, ← mul_assoc] at h
  exact (mul_right_cancel h).symm

theorem decompose (x : G₀) :
    ∃ (m : M₀) (a : L.L.chart.U) (k : G₀), k ∈ L.L.chart.K ∧ x = L.L.chart.i m * a.val * k := by
  let S := Set.range (ordinary L) * (L.L.chart.K : Set G₀)
  have hc : IsClosed S := (embedding L).isClosed_range.mul_right_of_isCompact L.L.chart.compact
  have hx : x ∈ S := by
    by_contra hn
    let : SecondCountableTopology L.L.chart.U := IsEmbedding.subtypeVal.secondCountableTopology
    let : SecondCountableTopology L.L.chart.K := IsEmbedding.subtypeVal.secondCountableTopology
    have hp := hc.isOpen_compl.measure_pos X.D.dg ⟨x, hn⟩
    let p := fun q : M₀ × (L.L.chart.U × L.L.chart.K) => L.L.chart.i q.1 * L.L.chart.uk q.2
    have hp' : Continuous p := L.L.chart.i.continuous.comp continuous_fst |>.mul
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).mul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
    have he : p ⁻¹' Sᶜ = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro q hn'
      exact hn' ⟨_, ⟨(q.1, q.2.1), rfl⟩, _, q.2.2.property, mul_assoc _ _ _⟩
    have hw : X.D.dg = (M.D.dg.prod (L.L.chart.du.prod L.L.chart.dk)).map p := L.measures.iwasawa
    rw [hw, Measure.map_apply hp'.measurable hc.measurableSet.compl, he, measure_empty] at hp
    exact lt_irrefl _ hp
  obtain ⟨_, ⟨q, rfl⟩, k, hk, hx⟩ := hx
  exact ⟨q.1, q.2, k, hk, hx.symm⟩

/-! ## The Levi height of an Iwasawa decomposition -/

private theorem finite_image {A B : Type*} [TopologicalSpace A] {f : A → B}
    (hf : IsLocallyConstant f) {C : Set A} (hC : IsCompact C) : (f '' C).Finite := by
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  rw [← Set.range_domRestrict]
  exact (hf.comp_continuous continuous_subtype_val).range_finite

private theorem zero_of_multiples {D : Type*} [AddCommGroup D] [Module ℝ D]
    {A : AddSubgroup D} (x : A) {S : Set A} (hs : S.Finite)
    (h : ∀ n : ℕ, n • x ∈ S) : x = 0 := by
  apply Subtype.ext
  change x.val = 0
  by_contra hx
  have hi : Function.Injective (fun n : ℕ => (n : ℝ) • x.val) :=
    (smul_left_injective ℝ hx).comp Nat.cast_injective
  apply Set.infinite_range_of_injective hi
  apply (hs.image Subtype.val).subset
  rintro _ ⟨n, rfl⟩
  exact ⟨n • x, h n, (Nat.cast_smul_eq_nsmul ℝ n x.val).symm⟩

theorem height_lc (X : SourceSpace F) : IsLocallyConstant (twistedHeight X.α).height := by
  exact (twistedHeight X.α).loc.comp ((twistedHeight X.α).origin + ·)

theorem height_one (X : SourceSpace F) : (twistedHeight X.α).height 1 = 0 := by
  simpa using (twistedHeight_mul X.α 1 1).symm

private theorem height_pow (X : SourceSpace F) (x : rationalPoints X.G) (n : ℕ) :
    (twistedHeight X.α).height (x ^ n) = n • (twistedHeight X.α).height x := by
  induction n with
  | zero => rw [pow_zero, height_one, zero_smul]
  | succ n ih => rw [pow_succ, twistedHeight_mul, ih, succ_nsmul]

theorem height_compact (k : G₀) (hk : k ∈ L.L.chart.K) :
    (twistedHeight X.α).height k = 0 := by
  apply zero_of_multiples _ (finite_image (height_lc X) L.L.chart.compact)
  exact fun n => ⟨_, L.L.chart.K.pow_mem hk n, height_pow X k n⟩

theorem height_levi_compact {C : Subgroup G₀} (hC : IsCompact (C : Set G₀)) (m : M₀) (a : L.L.chart.U)
    (h : L.L.chart.i m * a.val ∈ C) : (twistedHeight M.α).height m = 0 := by
  have hp (n : ℕ) : ∃ b : L.L.chart.U, L.L.chart.i (m ^ n) * b.val ∈ C := by
    induction n with
    | zero => exact ⟨1, by simp⟩
    | succ n ih =>
      obtain ⟨b, hb⟩ := ih
      obtain ⟨c, hc⟩ := commuteU L m b
      refine ⟨c * a, ?_⟩
      have hh := C.mul_mem hb h
      rw [← mul_assoc, mul_assoc _ b.val, hc] at hh
      simpa only [pow_succ, map_mul, Subgroup.coe_mul, mul_assoc] using hh
  have hf := finite_image ((height_lc M).comp_continuous
    (continuous_fst : Continuous (Prod.fst : M₀ × L.L.chart.U → M₀)))
    ((embedding L).isCompact_preimage hC)
  apply zero_of_multiples _ hf
  intro n
  obtain ⟨b, hb⟩ := hp n
  exact ⟨(m ^ n, b), hb, height_pow M m n⟩

def parHeight (x : G₀) : Λ :=
  e ((twistedHeight M.α).height (decompose L x).choose)

section
omit [Module ℝ E]

theorem parHeight_eq_of_le {C : Subgroup G₀} (hC : IsCompact (C : Set G₀))
    (hle : L.L.chart.K ≤ C) (m : M₀) (a : L.L.chart.U) (k : G₀) (hk : k ∈ C) :
    parHeight L e (L.L.chart.i m * a.val * k) = e ((twistedHeight M.α).height m) := by
  unfold parHeight
  have h := decompose L (L.L.chart.i m * a.val * k)
  obtain ⟨b, l, hl, he⟩ := h.choose_spec
  let n := h.choose
  change L.L.chart.i m * a.val * k = L.L.chart.i n * b.val * l at he
  obtain ⟨c, hc⟩ := commuteU L (n⁻¹ * m) b⁻¹
  have hmem : L.L.chart.i (n⁻¹ * m) * (c * a).val ∈ C := by
    have he' : L.L.chart.i (n⁻¹ * m) * (c * a).val = l * k⁻¹ := by
      rw [Subgroup.coe_mul, ← mul_assoc, ← hc, Subgroup.coe_inv, map_mul, map_inv]
      have hl' : l = (L.L.chart.i n * b.val)⁻¹ * (L.L.chart.i m * a.val * k) := by
        rw [he, inv_mul_cancel_left]
      rw [hl']
      group
    rw [he']
    exact C.mul_mem (hle hl) (C.inv_mem hk)
  have hh := height_levi_compact L hC _ _ hmem
  have hz := twistedHeight_mul M.α n (n⁻¹ * m)
  rw [mul_inv_cancel_left, hh, add_zero] at hz
  exact congrArg e hz.symm

theorem parHeight_eq (m : M₀) (a : L.L.chart.U) (k : G₀) (hk : k ∈ L.L.chart.K) :
    parHeight L e (L.L.chart.i m * a.val * k) = e ((twistedHeight M.α).height m) :=
  parHeight_eq_of_le L e L.L.chart.compact le_rfl m a k hk

theorem parHeight_lc : IsLocallyConstant (parHeight L e) := by
  intro S
  rw [← isClosed_compl_iff]
  let f := fun q : M₀ × L.L.chart.U => e ((twistedHeight M.α).height q.1)
  have hf : IsLocallyConstant f := ((height_lc M).comp e).comp_continuous continuous_fst
  have he : (parHeight L e ⁻¹' S)ᶜ = ordinary L '' (f ⁻¹' S)ᶜ * (L.L.chart.K : Set G₀) := by
    ext x
    constructor
    · intro hx
      obtain ⟨m, a, k, hk, rfl⟩ := decompose L x
      refine ⟨_, ⟨(m,a), ?_, rfl⟩, k, hk, rfl⟩
      change parHeight L e _ ∉ S at hx
      rw [parHeight_eq L e m a k hk] at hx
      exact hx
    · rintro ⟨_, ⟨⟨m, a⟩, ha, rfl⟩, k, hk, rfl⟩
      change parHeight L e (L.L.chart.i m * a.val * k) ∉ S
      rw [parHeight_eq L e m a k hk]
      exact ha
  rw [he]
  exact ((embedding L).isClosedMap _ (hf S).isClosed_compl).mul_right_of_isCompact L.L.chart.compact

theorem parHeight_K (k : G₀) (hk : k ∈ L.L.chart.K) : parHeight L e k = 0 := by
  simpa only [map_one, Subgroup.coe_one, one_mul, height_one, map_zero] using
    parHeight_eq L e 1 1 k hk

theorem parHeight_mul (m : M₀) (a : L.L.chart.U) (x : G₀) :
    parHeight L e (L.L.chart.i m * a.val * x) =
      e ((twistedHeight M.α).height m) + parHeight L e x := by
  obtain ⟨n, b, k, hk, rfl⟩ := decompose L x
  obtain ⟨c, hc⟩ := commuteU L n a
  have he : L.L.chart.i m * a.val * (L.L.chart.i n * b.val * k) =
      L.L.chart.i (m * n) * (c * b).val * k := by
    rw [← mul_assoc, ← mul_assoc, mul_assoc _ a.val, hc, map_mul, Subgroup.coe_mul]
    simp only [mul_assoc]
  rw [he, parHeight_eq L e _ _ _ hk, parHeight_eq L e _ _ _ hk, twistedHeight_mul, map_add]

end

theorem extK {s : RealTorus Λ} {f g : sections L e τ s}
    (h : ∀ k ∈ L.L.chart.K, f.val k = g.val k) : f = g := by
  apply Subtype.ext
  funext x
  obtain ⟨m, a, k, hk, rfl⟩ := decompose L x
  rw [f.property.2 m a k, g.property.2 m a k, h k hk]

/-! ## Enlarging the compact picture and shrinking the level -/

theorem cofinal (X : SourceSpace F) (N : OpenSubgroup (rationalPoints X.G)) :
    ∃ J : OpenSubgroup (rationalPoints X.G), IsCompact (J : Set (rationalPoints X.G)) ∧ J ≤ N := by
  exact ((Langlands.Topology.LocallyProfiniteProof.vanDantzig (rationalPoints X.G)).mp
    Langlands.Topology.isLocallyProfinite_of_mathlib).2 _ (N.isOpen.mem_nhds N.one_mem)

/-- The left stabilizer of the product of a compact subgroup with a compact
open subgroup is a compact open overgroup of the former. -/
theorem enlarge : ∃ C : OpenSubgroup G₀, IsCompact (C : Set G₀) ∧ L.L.chart.K ≤ C.toSubgroup := by
  obtain ⟨J, hJ, _⟩ := cofinal X ⊤
  let W := (L.L.chart.K : Set G₀) * (J : Set G₀)
  have hw : IsOpen W := J.isOpen.mul_left
  have hc : IsCompact W := L.L.chart.compact.mul hJ
  have h1 : (1 : G₀) ∈ W := by
    simpa using Set.mul_mem_mul (show (1 : G₀) ∈ (L.L.chart.K : Set G₀) from L.L.chart.K.one_mem)
      (show (1 : G₀) ∈ (J : Set G₀) from J.one_mem)
  let P := fun g : G₀ => ∀ x ∈ W, g * x ∈ W
  have mul {g h} (hg : P g) (hh : P h) : P (g * h) := by
    intro x hx
    rw [mul_assoc]
    exact hg _ (hh _ hx)
  let S : Subgroup G₀ := {
    carrier := {g | P g ∧ P g⁻¹}
    one_mem' := by simp [P]
    mul_mem' := fun {g h} hg hh => ⟨mul hg.1 hh.1, by rw [mul_inv_rev]; exact mul hh.2 hg.2⟩
    inv_mem' := fun {g} hg => ⟨hg.2, by rw [inv_inv]; exact hg.1⟩ }
  have ht : ({1} : Set G₀) ×ˢ W ⊆ (fun z : G₀ × G₀ => z.1 * z.2) ⁻¹' W := by
    rintro ⟨x,y⟩ ⟨hx, hy⟩
    change x = 1 at hx
    simpa [hx] using hy
  obtain ⟨U,V,hu,_,hU,hV,hs⟩ := generalized_tube_lemma isCompact_singleton hc
    (hw.preimage continuous_mul) ht
  have hn : U ∈ 𝓝 (1 : G₀) := hu.mem_nhds (hU rfl)
  have ho : IsOpen (S : Set G₀) := by
    apply S.isOpen_of_mem_nhds (g := 1)
    apply mem_of_superset (inter_mem hn (inv_mem_nhds_one _ hn))
    intro g hg
    exact ⟨fun x hx => hs (a := (g,x)) ⟨hg.1,hV hx⟩,
      fun x hx => hs (a := (g⁻¹,x)) ⟨hg.2,hV hx⟩⟩
  let C : OpenSubgroup G₀ := ⟨S, ho⟩
  have hK {g : G₀} (hg : g ∈ L.L.chart.K) : P g := by
    rintro _ ⟨k,hk,j,hj,rfl⟩
    exact ⟨g*k,L.L.chart.K.mul_mem hg hk,j,hj,mul_assoc _ _ _⟩
  refine ⟨C, hc.of_isClosed_subset C.isClosed ?_, fun g hg =>
    ⟨hK hg, hK (L.L.chart.K.inv_mem hg)⟩⟩
  intro g hg
  simpa only [mul_one] using hg.1 _ h1

theorem flat_of_le {C : OpenSubgroup G₀} (hc : IsCompact (C : Set G₀))
    (hk : L.L.chart.K ≤ C.toSubgroup) {N : OpenSubgroup G₀} (hn : N ≤ C) : FlatLevel L N := by
  intro k n m u k' h
  apply height_levi_compact L (C := C.toSubgroup) hc m u
  have hm := C.mul_mem (C.mul_mem (hk k.property) (hn n.property)) (C.inv_mem (hk k'.property))
  rwa [h, mul_inv_cancel_right] at hm

variable (Q : SourceLevi X M)

theorem common_flat (N : OpenSubgroup G₀) : ∃ N' ≤ N, FlatLevel L N' ∧ FlatLevel Q N' := by
  obtain ⟨C,hc,hk⟩ := enlarge L
  obtain ⟨D,hd,hl⟩ := enlarge Q
  exact ⟨N ⊓ (C ⊓ D), inf_le_left, flat_of_le L hc hk (inf_le_right.trans inf_le_left),
    flat_of_le Q hd hl (inf_le_right.trans inf_le_right)⟩

omit [Module ℝ E] in
theorem flat_mul {N : OpenSubgroup G₀} (h : FlatLevel L N) (x : G₀) (n : N) :
    parHeight L e (x * n.val) = parHeight L e x := by
  obtain ⟨m,u,k,hk,rfl⟩ := decompose L x
  rw [mul_assoc, parHeight_mul, parHeight_eq L e _ _ _ hk]
  obtain ⟨b,a,l,hl,he⟩ := decompose L (k * n.val)
  rw [he, parHeight_eq L e _ _ _ hl, h ⟨k,hk⟩ n b a ⟨l,hl⟩ he, map_zero, add_zero]

/-! ## Values on the radical quotient -/

abbrev RadQuotient := LeftQuotient (L.L.chart.U.subgroupOf Q.L.chart.U)

def qHeight (k : G₀) : RadQuotient L Q → Λ :=
  descend _ (fun u : Q.L.chart.U => parHeight L e (u.val * k)) (by
    intro h u
    let a : L.L.chart.U := ⟨h.val.val,h.property⟩
    change parHeight L e (a.val * u.val * k) = _
    simpa only [map_one, one_mul, height_one, map_zero, zero_add, mul_assoc] using
      parHeight_mul L e 1 a (u.val * k))

theorem factor_one (s : RealTorus Λ) : inducingFactor L e s 1 = 1 := by
  have hn : (L.L.chart.root 1 : ℂ) ≠ 0 := by exact_mod_cast (L.L.chart.positive 1).ne'
  simp [inducingFactor, height_one, div_self hn, phase]

def qSection (f : sections L e τ 0) (k : G₀) : RadQuotient L Q → τ.π :=
  descend _ (fun u : Q.L.chart.U => f.val (u.val * k)) (by
    intro h u
    let a : L.L.chart.U := ⟨h.val.val,h.property⟩
    change f.val (a.val * u.val * k) = _
    simpa only [map_one, one_mul, factor_one, one_smul, mul_assoc, Module.End.one_apply] using
      f.property.2 1 a (u.val * k))

variable {H : Type r} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {H' : Type t} [NormedAddCommGroup H'] [NormedSpace ℂ H']
  {m : RadicalMeasure L Q} {i : H →ₗ[ℂ] sections L e τ 0} {j : H' →ₗ[ℂ] sections Q e τ 0}
  {z : ComplexTwist Λ} {A B : H →L[ℂ] H'}

open HarmonicAnalysis.SmoothWeakIntegral

variable {L e τ Q} in
theorem integral_iff : StandardIntegral L Q e τ m i j z A ↔
    ∀ (v : H) (k : Q.L.chart.K), HasIntegral τ.π.representation m.ν
      (fun x => twistValues z (qHeight L e Q k.val x) • qSection L e τ Q (i v) k.val x)
      ((j (A v)).val k.val) := by
  constructor
  · intro h v k
    obtain ⟨f,hf,hi⟩ := h v k
    have he : f = fun x => twistValues z (qHeight L e Q k.val x) •
        qSection L e τ Q (i v) k.val x := by
      funext x
      induction x using Quotient.inductionOn with
      | _ u =>
        change f (leftQuotientMap _ u) = twistValues z (parHeight L e (u.val * k.val)) •
          (i v).val (u.val * k.val)
        obtain ⟨b,a,l,hl,hd⟩ := decompose L (u.val * k.val)
        rw [hf u b a ⟨l,hl⟩ hd, hd, parHeight_eq L e _ _ _ hl]
    exact he ▸ hi
  · intro h v k
    refine ⟨_, ?_, h v k⟩
    intro u b a l hd
    change twistValues z (parHeight L e (u.val * k.val)) • (i v).val (u.val * k.val) = _
    rw [hd, parHeight_eq L e _ _ _ l.property]

variable {L e τ Q} in
theorem unique (hj : Function.Injective j) (ha : StandardIntegral L Q e τ m i j z A)
    (hb : StandardIntegral L Q e τ m i j z B) : A = B := by
  apply ContinuousLinearMap.ext
  intro v
  apply hj
  apply extK
  intro k hk
  exact HasIntegral.unique (cofinal M) τ.π.isSmooth
    (integral_iff.mp ha v ⟨k,hk⟩) (integral_iff.mp hb v ⟨k,hk⟩)

variable {B : Type w} [AddCommGroup B] [Module ℝ B] {Γ : AddSubgroup B}
  (g : Weighted.HeightImage X.α ≃+ Γ) (pull : RealTorus Γ →+ RealTorus Λ)

omit [Module ℝ E] [Module ℝ B] in
theorem projected (x : G₀) :
    projectLinear L e g (parHeight L e x) = g ((twistedHeight X.α).height x) := by
  obtain ⟨m, a, k, hk, rfl⟩ := decompose L x
  rw [parHeight_eq L e _ _ _ hk, twistedHeight_mul, twistedHeight_mul, twistedHeight_radical,
    height_compact L k hk, add_zero, add_zero]
  change g (leviHeightLinear L.L (e.symm (e _))) = _
  rw [AddEquiv.symm_apply_apply, leviHeightLinear_point]

omit [Module ℝ E] [Module ℝ B] in
theorem projected_zero (k : Q.L.chart.K) (x : RadQuotient L Q) :
    projectLinear L e g (qHeight L e Q k.val x) = 0 := by
  induction x using Quotient.inductionOn with
  | _ u =>
    change projectLinear L e g (parHeight L e (u.val * k.val)) = 0
    rw [projected, twistedHeight_mul, twistedHeight_radical, height_compact Q _ k.property,
      zero_add, map_zero]

variable {L e τ Q g pull} in
theorem translate (hd : DualProjection (projectLinear L e g) pull) (t : RealTorus Γ)
    (ha : StandardIntegral L Q e τ m i j z A) :
    StandardIntegral L Q e τ m i j (z * unitary (pull t)) A := by
  apply integral_iff.mpr
  intro v k
  have he : ∀ x, twistValues (z * unitary (pull t)) (qHeight L e Q k.val x) =
      twistValues z (qHeight L e Q k.val x) := by
    intro x
    rw [val_mul, val_unitary, hd, projected_zero]
    simp [phase]
  simp_rw [he]
  exact integral_iff.mp ha v k

end StandardChart
end Langlands.Stabilization.Local.WeightedPadic
