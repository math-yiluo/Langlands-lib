import Langlands.Representation.RealReductive.CompactCartanNoncompactDenominatorStatement
import Langlands.Representation.RealReductive.CompactCartanWeylDifference
import Langlands.Representation.RealReductive.CompactCartanDominantParameter
import Langlands.Representation.RealReductive.CompactCartanShiftCasimir
import Langlands.Representation.RealReductive.CompactLieCompleteReducibility
import Langlands.Representation.RealReductive.EulerPoincareOrbitalReductionProof

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

open RealReductiveGroup Module
open scoped TensorProduct

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

namespace NoncompactDenominator

local notation "V" => (𝔱 →ₗ[ℝ] ℂ)
local notation "L" => R.complexLieAlgebra
local notation "K" => R.kAlgebra.toSubmodule

private theorem constant_det {H : Type*} [TopologicalSpace H] [ConnectedSpace H] [One H]
    (f : H → ℂ) (hf : Continuous f) (hs : ∀ x, f x * f x = 1) (h1 : f 1 = 1) (g : H) :
    f g = 1 := by
  rcases isPreconnected_univ.eq_one_or_eq_neg_one_of_sq_eq (f := f) hf.continuousOn
    (fun x _ => by simpa only [Pi.pow_apply, Pi.one_apply, sq] using hs x) with h | h
  · exact h (Set.mem_univ g)
  · have := h (Set.mem_univ 1)
    norm_num [h1] at this

private theorem preserves_k (g : R.maximalCompact) (x : L) (hx : x ∈ K) :
    (R.complexAdjoint (g : G)).toLinearEquiv.toLinearMap x ∈ K := by
  apply R.mem_kAlgebra_iff_complexLieCartan.mpr
  change R.complexLieCartan (R.complexAdjoint (g : G) x) = R.complexAdjoint (g : G) x
  rw [R.complexLieCartan_adjoint, (R.mem_maximalCompact _).mp g.2,
    R.mem_kAlgebra_iff_complexLieCartan.mp hx]

private theorem det_restrict_k [ConnectedSpace G] (g : R.maximalCompact) :
    LinearMap.det ((R.complexAdjoint (g : G)).toLinearEquiv.toLinearMap.restrict
      (preserves_k g)) = 1 := by
  have := R.connectedSpace_maximalCompact
  let T (k : R.maximalCompact) :=
    (R.complexAdjoint (k : G)).toLinearEquiv.toLinearMap.restrict (preserves_k k)
  refine constant_det (fun k => LinearMap.det (T k)) ?_ ?_ ?_ g
  · let b := Module.finBasis ℂ K
    simp_rw [← LinearMap.det_toMatrix b]
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    obtain ⟨φ, hφ⟩ := LinearMap.exists_extend (b.coord i)
    have he : (fun k => LinearMap.toMatrix b b (T k) i j) =
        fun k : R.maximalCompact => φ (R.complexAdjoint (k : G) (b j : L)) := by
      funext k
      rw [LinearMap.toMatrix_apply]
      exact (LinearMap.congr_fun hφ (T k (b j))).symm
    rw [he]
    exact (R.continuous_apply_complexAdjoint φ _).comp continuous_subtype_val
  · intro k
    exact det_mul_det_eq_one_of_pairing R.kAlgebraTraceForm
      R.kAlgebraTraceForm_nondegenerate.1 R.kAlgebraTraceForm_nondegenerate.2
      (T k) (T k) (fun v w => R.complexTraceForm_complexAdjoint _ v w)
  · have h : T 1 = LinearMap.id := by
      ext x : 1
      apply Subtype.ext
      change R.complexAdjoint ((1 : R.maximalCompact) : G) (x : L) = (x : L)
      rw [OneMemClass.coe_one, map_one]
      rfl
    rw [h, LinearMap.det_id]

private theorem det_full [ConnectedSpace G] (g : G) (R : RealReductiveGroup A G) :
    LinearMap.det (R.complexAdjoint g).toLinearEquiv.toLinearMap = 1 := by
  refine constant_det _ R.continuous_det_complexAdjoint R.det_complexAdjoint_mul_self ?_ g
  rw [map_one]
  exact LinearMap.det_id

private theorem dim_complement {M : Submodule ℂ L} (h : IsCompl K M) :
    finrank ℂ M = finrank ℝ R.pSpace := by
  have h₁ := Submodule.finrank_add_eq_of_isCompl h
  have h₂ := Submodule.finrank_add_eq_of_isCompl R.isCompl_realKAlgebra_pSpace
  change finrank ℂ R.kAlgebra + finrank ℂ M = finrank ℂ (ℂ ⊗[ℝ] R.lieAlgebra) at h₁
  rw [← R.kAlgebraComplexificationEquiv.toLinearEquiv.finrank_eq, finrank_baseChange,
    finrank_baseChange] at h₁
  exact Nat.add_left_cancel (h₁.trans h₂.symm)

open private complexLieCartan_rootVector from
  Langlands.Representation.RealReductive.CompactCartanKRootBasis

variable {P N : Finset (𝔱 →ₗ[ℝ] ℂ)} (ht : R.IsCompactCartan 𝔱) (hP : R.IsCartanPositiveSystem 𝔱 P)
  (hN : ∀ α, α ∈ N ↔ α ∈ P ∧ ¬R.IsCompactRoot 𝔱 α)

set_option maxHeartbeats 850000
include ht hP hN
private theorem signed_noncompact (i : N × Bool) :
    R.IsCartanRoot 𝔱 (signedRoot N i) ∧ ¬R.IsCompactRoot 𝔱 (signedRoot N i) := by
  obtain ⟨α, b⟩ := i
  obtain ⟨ha, hk⟩ := (hN _).mp α.2
  cases b
  · exact ⟨(hP.1 _).mpr (Or.inr (by simpa [signedRoot] using ha)),
      fun h => hk ((R.isCompactRoot_neg_iff ht α).mp h)⟩
  · exact ⟨hP.isCartanRoot ha, hk⟩

private theorem complement {v : N × Bool → L}
    (hv : ∀ i, v i ∈ R.cartanRootSpace 𝔱 (signedRoot N i)) (hv0 : ∀ i, v i ≠ 0) :
    IsCompl K (Submodule.span ℂ (Set.range v)) := by
  constructor
  · have hneg : ∀ x ∈ Submodule.span ℂ (Set.range v), R.complexLieCartan x = -x := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        obtain ⟨hr, hk⟩ := signed_noncompact ht hP hN i
        exact (complexLieCartan_rootVector R ht (hv i) (hv0 i)).resolve_left fun he =>
          hk ((R.isCompactRoot_iff_mem_kAlgebra_of_rootVector ht hr.1 (hv i) (hv0 i)).mpr
            (R.mem_kAlgebra_iff_complexLieCartan.mpr he))
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, hx, hy, neg_add]
      | smul a x _ hx => rw [map_smul, hx, smul_neg]
    refine Submodule.disjoint_def.mpr fun x hx hy => ?_
    have he := (R.mem_kAlgebra_iff_complexLieCartan.mp hx).symm.trans (hneg x hy)
    have hz : (2 : ℂ) • x = 0 := by rw [two_smul, ← sub_neg_eq_add, ← he, sub_self]
    exact (smul_eq_zero.mp hz).resolve_left two_ne_zero
  · rw [codisjoint_iff_le_sup]
    refine (top_le_range_sup_iSup_cartanRootSpace ht.isThetaStableCartan (signedRoot P)
      (fun _ h => exists_signedRoot_eq hP h)).trans (sup_le ?_ (iSup_le fun i => ?_))
    · exact le_sup_of_le_left (show R.complexCartan 𝔱 ≤ K from
        R.complexCartanSubalgebra_le_kAlgebra ht)
    · by_cases hk : R.IsCompactRoot 𝔱 (signedRoot P i)
      · exact le_sup_of_le_left hk.2
      have hm : (i.1 : V) ∈ N := by
        refine (hN _).mpr ⟨i.1.2, fun hc => hk ?_⟩
        unfold signedRoot
        split
        · exact hc
        · exact (R.isCompactRoot_neg_iff ht _).mpr hc
      let j : N × Bool := (⟨i.1, hm⟩, i.2)
      change R.cartanRootSpace 𝔱 (signedRoot N j) ≤ _
      refine le_sup_of_le_right fun x hx => ?_
      obtain ⟨c, rfl⟩ := exists_eq_smul_of_finrank_eq_one
        (R.finrank_cartanRootSpace_eq_one ht.isThetaStableCartan (signed_noncompact ht hP hN j).1)
        (hv j) (hv0 j) hx
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨j, rfl⟩)

open Classical in
private theorem orientation [ConnectedSpace G] (g : R.maximalCompact)
    (hg : R.conjSubalgebra (g : G) 𝔱 = 𝔱) (π : Equiv.Perm (N × Bool))
    (hπ : ∀ i, signedRoot N (π i) = R.cartanRootTransport hg (signedRoot N i))
    (hπpair : ∀ α, π (α, false) = ((π (α, true)).1, !(π (α, true)).2)) :
    finrank ℝ R.pSpace = N.card * 2 ∧ (Equiv.Perm.sign π : ℂ) = 1 := by
  classical
  have hh := ht.isThetaStableCartan
  let T := (R.complexAdjoint (g : G)).toLinearEquiv.toLinearMap
  have hd := daggerLie_mem_of_isThetaStableCartan (R := R) hh
  have hex : ∀ α : N, ∃ X ∈ R.cartanRootSpace 𝔱 α, X ≠ 0 := fun α =>
    Submodule.exists_mem_ne_zero_of_ne_bot (hP.isCartanRoot ((hN _).mp α.2).1).2
  choose e he he0 using hex
  have hτe := fun α => complexDagger_mem_neg_and_ne_zero hd (he α) (he0 α)
  let f : N → R.complexLieAlgebra := fun α =>
    (R.complexTraceForm (e α) (R.complexDagger (e α)))⁻¹ • R.complexDagger (e α)
  have hef : ∀ α, R.complexTraceForm (e α) (f α) = 1 := fun α => by
    simp only [f, map_smul, smul_eq_mul]
    exact inv_mul_cancel₀ (hτe α).2
  let v : N × Bool → R.complexLieAlgebra := fun i => if i.2 then e i.1 else f i.1
  have hv : ∀ i, v i ∈ R.cartanRootSpace 𝔱 (signedRoot N i) := by
    rintro ⟨α, _ | _⟩
    · show f α ∈ R.cartanRootSpace 𝔱 (-(α : 𝔱 →ₗ[ℝ] ℂ))
      exact Submodule.smul_mem _ _ (hτe α).1
    · exact he α
  have hv0 : ∀ i, v i ≠ 0 := by
    rintro ⟨α, _ | _⟩
    · show f α ≠ 0
      intro h0
      have := hef α
      rw [h0, map_zero] at this
      exact zero_ne_one this
    · exact he0 α
  have hvB : ∀ i, R.complexTraceForm (v i) (v (i.1, !i.2)) = 1 := by
    rintro ⟨α, _ | _⟩
    · show R.complexTraceForm (f α) (e α) = 1
      rw [complexTraceForm_comm]
      exact hef α
    · exact hef α
  have hi : Function.Injective (signedRoot N) := by
    rintro ⟨⟨α, hα⟩, a⟩ ⟨⟨β, hβ⟩, b⟩ h
    have he := signedRoot_injective hP (a₁ := (⟨α, ((hN _).mp hα).1⟩, a))
      (a₂ := (⟨β, ((hN _).mp hβ).1⟩, b)) h
    obtain ⟨he₁, he₂⟩ := Prod.mk.inj he
    exact Prod.ext (Subtype.ext (congrArg (fun x : P => (x : V)) he₁)) he₂
  have hli : LinearIndependent ℂ v :=
    (iSupIndep_cartanRootSpace_comp hh.1 hi).linearIndependent _ hv hv0
  have hcompl := complement ht hP hN hv hv0
  constructor
  · rw [← dim_complement hcompl, finrank_span_eq_card hli]
    simp
  have hc' : ∀ i, ∃ c : ℂ, T (v i) = c • v (π i) := fun i =>
    exists_eq_smul_of_finrank_eq_one
      (R.finrank_cartanRootSpace_eq_one hh (signed_noncompact ht hP hN (π i)).1) (hv (π i))
      (hv0 (π i)) (by rw [hπ i]; exact complexAdjoint_mem_cartanRootSpace_transport hg (hv i))
  choose c hcv using hc'
  have hspan : ∀ x ∈ Submodule.span ℂ (Set.range v), T x ∈ Submodule.span ℂ (Set.range v) := by
    intro x hx
    have hle : Submodule.span ℂ (Set.range v) ≤ (Submodule.span ℂ (Set.range v)).comap T := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, hcv i]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨π i, rfl⟩)
    exact hle hx
  have hdet := det_eq_det_restrict_mul_det_restrict T hcompl (preserves_k g) hspan
  rw [det_restrict_span_of_apply_eq_smul T hli π c hcv,
    prod_eq_one_of_pairing R.complexTraceForm T (R.complexTraceForm_complexAdjoint _) v hvB π
      hπpair c hcv, mul_one, det_restrict_k g, one_mul] at hdet
  exact hdet.symm.trans (det_full _ R)

private def diff (z : ℂ) := Complex.exp (z / 2) - Complex.exp (-(z / 2))

private theorem invariant [ConnectedSpace G] (g : R.maximalCompact)
    (hg : R.conjSubalgebra (g : G) 𝔱 = 𝔱) (X : 𝔱) :
    finrank ℝ R.pSpace = N.card * 2 ∧
    ∏ α ∈ N, diff (R.cartanRootTransport hg α X) = ∏ α ∈ N, diff (α X) := by
  classical
  let τ := R.cartanRootTransport hg
  have hτneg : ∀ x, τ (-x) = -τ x := cartanRootTransport_neg hg
  have hτinj : Function.Injective τ := cartanRootTransport_injective hg
  have hneg : ∀ α : N, τ α ∉ N → -τ α ∈ N := by
    intro α h
    obtain ⟨ha, hk⟩ := (hN _).mp α.2
    have hr := hP.isCartanRoot ha
    have hn : ¬R.IsCompactRoot 𝔱 (τ α) := by
      intro hc
      apply hk
      refine ⟨hr, fun Y hY => R.mem_kAlgebra_iff_complexLieCartan.mpr ?_⟩
      have hy := R.mem_kAlgebra_iff_complexLieCartan.mp
        (hc.2 (complexAdjoint_mem_cartanRootSpace_transport hg hY))
      rw [R.complexLieCartan_adjoint, (R.mem_maximalCompact _).mp g.2] at hy
      exact (R.complexAdjoint (g : G)).injective hy
    exact (hN _).mpr ⟨(hP.neg_mem_iff ((isCartanRoot_transport_iff hg α).mpr hr)).mpr
      (fun hp => h ((hN _).mpr ⟨hp, hn⟩)), fun hc => hn ((R.isCompactRoot_neg_iff ht _).mp hc)⟩
  let s₀ : N → N := fun α => if h : τ α ∈ N then ⟨τ α, h⟩ else ⟨-τ α, hneg α h⟩
  have hs₀ : Function.Injective s₀ := by
    intro α β h
    have ha := ((hN _).mp α.2).1
    have hb := ((hN _).mp β.2).1
    have h' := congrArg Subtype.val h
    simp only [s₀] at h'
    split_ifs at h' with h1 h2 h2
    · exact Subtype.ext (hτinj h')
    · have h3 : (α : V) = -β := hτinj (h'.trans (hτneg _).symm)
      exact (hP.2.1 _ hb (h3 ▸ ha)).elim
    · have h3 : -(α : V) = β := hτinj ((hτneg _).trans h')
      exact (hP.2.1 _ ha (h3 ▸ hb)).elim
    · exact Subtype.ext (hτinj (neg_inj.1 h'))
  let s : Equiv.Perm N := Equiv.ofBijective s₀ (Finite.injective_iff_bijective.1 hs₀)
  let e : N → Equiv.Perm Bool := fun α => if τ α ∈ N then 1 else Equiv.swap true false
  let π := (Equiv.prodCongrLeft fun _ : Bool => s) * Equiv.prodCongrRight e
  have hπ : ∀ i, signedRoot N (π i) = τ (signedRoot N i) := by
    rintro ⟨α, b⟩
    simp only [π, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.prodCongrRight_apply,
      Equiv.prodCongrLeft_apply, s, Equiv.ofBijective_apply, s₀, e]
    by_cases h : τ α ∈ N <;> cases b <;> simp [signedRoot, h, hτneg]
  have hpair : ∀ α, π (α, false) = ((π (α, true)).1, !(π (α, true)).2) := by
    intro α
    simp only [π, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.prodCongrRight_apply,
      Equiv.prodCongrLeft_apply, e]
    by_cases h : τ α ∈ N <;> simp [h]
  obtain ⟨hdim, hsign⟩ := orientation ht hP hN g hg π hπ hpair
  simp only [π, sign_prodCongrLeft_mul_prodCongrRight, Units.coe_prod, Int.cast_prod] at hsign
  have hd : ∀ α : N, diff (τ α X) = (Equiv.Perm.sign (e α) : ℂ) * diff ((s α).val X) := by
    intro α
    by_cases h : τ α ∈ N <;>
      simp [s, s₀, e, h, Equiv.Perm.sign_swap', diff, neg_div]
  refine ⟨hdim, ?_⟩
  change ∏ α ∈ N, diff (τ α X) = _
  rw [← Finset.prod_coe_sort N (fun α => diff (τ α X)), ← Finset.prod_coe_sort N
    (fun α => diff (α X))]
  simp_rw [hd, Finset.prod_mul_distrib, hsign, one_mul]
  exact Equiv.prod_comp s (fun α : N => diff (α.val X))

omit ht hP hN

private theorem factor (X Y : 𝔱) (h : ∏ α ∈ N, diff (α Y) = ∏ α ∈ N, diff (α X)) :
    ∏ α ∈ N, (1 - Complex.exp (α Y)) =
      (-1 : ℂ) ^ N.card * Complex.exp ((∑ α ∈ N, α X / 2) + ∑ α ∈ N, α Y / 2) *
        ∏ α ∈ N, (1 - Complex.exp (-α X)) := by
  have hy (z : ℂ) : 1 - Complex.exp z = -1 * Complex.exp (z / 2) * diff z := by
    rw [diff, mul_assoc, mul_sub, ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel,
      Complex.exp_zero, add_halves]
    ring
  have hx (z : ℂ) : diff z = Complex.exp (z / 2) * (1 - Complex.exp (-z)) := by
    rw [diff, mul_sub, mul_one, ← Complex.exp_add, show z / 2 + -z = -(z / 2) by ring]
  calc
    _ = ∏ α ∈ N, (-1 * Complex.exp (α Y / 2) * diff (α Y)) :=
      Finset.prod_congr rfl fun α _ => hy _
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, h]
      simp_rw [hx, Finset.prod_mul_distrib, Complex.exp_add, Complex.exp_sum]
      ring

open Classical in
private theorem rho_sub {C : Finset (𝔱 →ₗ[ℝ] ℂ)} (hc : C ⊆ P) (X : 𝔱) :
    (rho (P : Set V) - rho (C : Set V)) X = ∑ α ∈ P \ C, α X / 2 := by
  simp only [rho, finsum_mem_coe_finset, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, LinearMap.sum_apply]
  rw [← Finset.sum_div, ← Finset.sum_sdiff hc]
  ring

end NoncompactDenominator

open NoncompactDenominator in
/-- The noncompact denominator after inverse adjoint substitution by a compact Weyl representative. -/
theorem compactCartanNoncompactDenominator (R : RealReductiveGroup A G) :
    CompactCartanNoncompactDenominatorStatement R := by
  classical
  intro hconn t ht Δ hΔ n hn X
  obtain ⟨H, hH, rfl⟩ := hΔ
  let P := R.compactCartanPositiveFinset ht H
  have hP := R.isCartanPositiveSystem_compactCartanPositiveFinset ht hH
  let C := P.filter (R.IsCompactRoot t)
  have hc : C ⊆ P := Finset.filter_subset _ _
  have hC : R.compactPositiveRoots (P : Set (t →ₗ[ℝ] ℂ)) = ↑C := by
    ext α
    simp [C, compactPositiveRoots]
  have hN : ∀ α, α ∈ P \ C ↔ α ∈ P ∧ ¬R.IsCompactRoot t α := by
    intro α
    simp only [C, Finset.mem_sdiff, Finset.mem_filter]
    tauto
  let g : R.maximalCompact := ⟨n, R.mem_maximalCompact_of_compactCartan_normalizer ht n.property⟩
  have hg : R.conjSubalgebra (g : G) t = t :=
    R.conjSubalgebra_eq_of_compactCartanWeylNormalizer ht n
  obtain ⟨hdim, hd⟩ := invariant ht hP hN g hg X
  let Y : t := ⟨R.adjoint (n : G)⁻¹ X, hn _ X.property⟩
  have hP' : (P : Set (t →ₗ[ℝ] ℂ)) = R.positiveRootsOf t H :=
    R.coe_compactCartanPositiveFinset ht H
  have hq : (finrank ℝ R.pSpace - finrank ℝ R.lieSplitComponent) / 2 = (P \ C).card := by
    rw [R.lieSplitComponent_eq_bot_of_isCompactCartan ht, finrank_bot, Nat.sub_zero, hdim]
    omega
  dsimp only
  rw [← hP', hC, ← Finset.coe_sdiff, finprod_mem_coe_finset, finprod_mem_coe_finset,
    hq, rho_sub hc, rho_sub hc]
  exact factor (N := P \ C) X Y hd

end Langlands.RealReductive
