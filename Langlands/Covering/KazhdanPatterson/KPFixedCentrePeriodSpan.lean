import Langlands.Covering.KazhdanPatterson.KPFixedCentreAuxiliaryTests
import Langlands.HarmonicAnalysis.Distribution.RenardHaarLeftProof
import Langlands.HarmonicAnalysis.SchwartzBruhatBoxDecomposition

/-! # Periodic coset tests span the tests over regular elliptic powers -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Langlands.KazhdanPatterson
open Filter HarmonicAnalysis Hecke TestFunction RenardTestDecomposition _root_.Topology
open scoped Classical Pointwise
attribute [local instance] trivialCoefficientAction
open NormalizedTwoCocycle.Extension (projection)

section Group
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Inside an arbitrary open level, arrange stability under all the elements
of a single periodic coset. The new level lies inside the original subgroup. -/
theorem IsKPCompactModuloCentre.refine_coset {g : G} (hg : IsKPCompactModuloCentre g)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (hk : ∀ x ∈ K, g⁻¹ * x * g ∈ K)
    (U : OpenSubgroup G) : ∃ V : OpenSubgroup G, V ≤ U ∧ V ≤ K ∧
      ∀ k ∈ K, ∀ y ∈ V, (g*k)⁻¹ * y * (g*k) ∈ V := by
  let L := U ⊓ K
  let W : Subgroup G := {
    carrier := {y | ∀ i : ℕ, ∀ k ∈ K, (g^i*k)⁻¹ * y * (g^i*k) ∈ L.toSubgroup}
    one_mem' := by intro i k _; simp
    mul_mem' := by
      intro x y hx hy i k h
      simpa only [mul_assoc,mul_inv_cancel_left] using L.mul_mem (hx i k h) (hy i k h)
    inv_mem' := by
      intro x hx i k h
      simpa only [mul_inv_rev,inv_inv,mul_assoc] using L.inv_mem (hx i k h) }
  have hW : IsOpen (W : Set G) := by
    obtain ⟨S,hS,hrep⟩ := hg
    let f : G × G → G := fun p => p.1⁻¹ * p.2 * p.1
    have hf : Continuous f := (continuous_fst.inv.mul continuous_snd).mul continuous_fst
    obtain ⟨A,B,_,hB,hA,h1,hAB⟩ := generalized_tube_lemma (hS.mul hK)
      (isCompact_singleton (x := (1 : G))) (L.isOpen.preimage hf) (by
        rintro ⟨x,y⟩ ⟨_,hy⟩
        change y = 1 at hy
        simp [f,hy])
    apply W.isOpen_of_mem_nhds (g := 1)
    refine Filter.mem_of_superset (hB.mem_nhds (h1 rfl)) ?_
    intro y hy i k hk'
    obtain ⟨u,hu,z,hz⟩ := hrep i
    have h := hAB (a := (u*k,y)) ⟨hA ⟨u,hu,k,hk',rfl⟩,hy⟩
    change (u*k)⁻¹ * y * (u*k) ∈ L at h
    rw [hz,Subgroup.mem_center_iff.mp z.property u,mul_assoc z.val u k,mul_inv_rev,mul_assoc,mul_assoc,
      ← mul_assoc y,Subgroup.mem_center_iff.mp z.property y,mul_assoc z.val,inv_mul_cancel_left]
    rw [← mul_assoc]
    exact h
  let V : OpenSubgroup G := ⟨W,hW⟩
  have hv : V ≤ L := by
    intro y hy
    simpa using hy 0 1 K.one_mem
  refine ⟨V,hv.trans inf_le_left,hv.trans inf_le_right,?_⟩
  intro k hk' y hy i u hu
  have hp (j : ℕ) : (g^j)⁻¹ * k * g^j ∈ K := by
    induction j with
    | zero => simpa using hk'
    | succ j ih => simpa only [pow_succ,mul_inv_rev,mul_assoc] using hk _ ih
  have h := hy (i+1) _ (K.mul_mem (hp i) hu)
  have he : g^(i+1) * ((g^i)⁻¹ * k * g^i * u) = g*k * (g^i*u) := by
    rw [pow_succ']
    group
  rw [he,mul_inv_rev] at h
  simpa only [mul_assoc] using h

private theorem period_of_stable {g : G} (hg : IsKPCompactModuloCentre g) (V : OpenSubgroup G)
    (hs : ∀ x ∈ V, g⁻¹ * x * g ∈ V) {d : ℕ} (hd : 0 < d) :
    ∃ m : ℕ, 1 < m ∧ d ∣ m ∧ ∃ z : Subgroup.center G, HasKPCosetPeriod V g (z.val ^ d) m := by
  obtain ⟨m,hm,z,x,hx,he⟩ := hg.recurrence V
  have hcomm : Commute z.val x := (Subgroup.mem_center_iff.mp z.property x).symm
  refine ⟨m*2*d,?_,dvd_mul_left _ _,z^2,hs,(x^2)^d,V.pow_mem (V.pow_mem hx 2) d,?_⟩
  · have := Nat.mul_le_mul_left (m*2) hd
    omega
  · change g ^ (m*2*d) = (z.val ^ 2) ^ d * _
    rw [pow_mul,pow_mul,he,hcomm.mul_pow,((hcomm.pow_left 2).pow_right 2).mul_pow]

omit [Group G] [IsTopologicalGroup G] in
private theorem mem_of_local_span (M : Submodule ℂ (SchwartzBruhat G)) (f : SchwartzBruhat G)
    (h : ∀ g ∈ Function.support f, ∃ V : Set G, IsClopen V ∧ g ∈ V ∧
      ∀ t : SchwartzBruhat G, Function.support t ⊆ V → t ∈ M) : f ∈ M := by
  let P := fun S : Set G => ∃ V : Set G, IsClopen V ∧ S ⊆ V ∧
    ∀ t : SchwartzBruhat G, Function.support t ⊆ V → t ∈ M
  suffices hs : P (Function.support f) by
    obtain ⟨_,_,hsub,hv⟩ := hs
    exact hv f hsub
  refine (isCompact_support f).induction_on (p := P) ?_ ?_ ?_ ?_
  · refine ⟨∅,isClopen_empty,Set.Subset.rfl,?_⟩
    intro t ht
    have he : t = 0 := by
      ext x
      exact not_not.mp fun hn => ht (show x ∈ Function.support t from hn)
    rw [he]; exact M.zero_mem
  · rintro S T hst ⟨V,hv,ht,h⟩
    exact ⟨V,hv,hst.trans ht,h⟩
  · rintro S T ⟨V,hv,hsv,h₁⟩ ⟨W,hw,htw,h₂⟩
    refine ⟨V ∪ W,hv.union hw,Set.union_subset_union hsv htw,?_⟩
    intro t ht
    let u := SchwartzBruhat.cutoff hv t
    have hu : u ∈ M := h₁ u fun _ hx => SchwartzBruhat.mem_of_cutoff_ne_zero hv t hx
    have htu : t - u ∈ M := by
      apply h₂
      intro x hx
      change t x - V.indicator t x ≠ 0 at hx
      by_cases h : x ∈ V
      · exact (hx (by rw [Set.indicator_of_mem h,sub_self])).elim
      rw [Set.indicator_of_notMem h,sub_zero] at hx
      exact (ht hx).resolve_left h
    simpa using M.add_mem htu hu
  · intro g hg
    obtain ⟨V,hv,hg,h⟩ := h g hg
    exact ⟨V,mem_nhdsWithin_of_mem_nhds (hv.isOpen.mem_nhds hg),V,hv,Set.Subset.rfl,h⟩

end Group

variable {F : Type} [Field F] {n r : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))

/-- The subspace generated by periodic coset indicators. -/
def kpEllipticPeriodSpan [TopologicalSpace σ.Extension] [IsTopologicalGroup σ.Extension] :
    Submodule ℂ (SchwartzBruhat σ.Extension) :=
  Submodule.span ℂ {f | IsKPEllipticPeriodTest σ f}

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  [NeZero n]
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace

/-- Every test supported over regular elliptic powers is a finite linear
combination of periodic coset tests with the same support restriction. -/
theorem mem_kpEllipticPeriodSpan (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0) (hr : 0 < r) :
    letI := D.topology
    haveI := D.isTopologicalGroup
    ∀ f : SchwartzBruhat σ.Extension, Function.support f ⊆ kpEllipticPowerLocus σ →
      f ∈ kpEllipticPeriodSpan σ := by
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  intro f hf
  apply mem_of_local_span
  intro g hg
  have hc := isKPCompactModuloCentre_of_regularElliptic σ D hn hr (g := g) (hf hg).1
  obtain ⟨K,hK,hs,_,_,_,_,hper⟩ := hc.neighborhood ((isClopen_support f).isOpen.mem_nhds hg) (NeZero.pos n)
  let O := {x | g⁻¹*x ∈ K}
  have ho : IsClopen O := K.isClopen.preimage (continuous_const.mul continuous_id)
  refine ⟨O,ho,by simp [O],?_⟩
  intro t ht
  obtain ⟨U,_,hU,hu⟩ := commonCompactOpenBiInvariance σ.Extension {t} ⊤
  have hright := ((mem_biInvariant_iff _ _ _).mp (hu t (by simp))).2
  obtain ⟨V,hvu,hvk,hstab⟩ := hc.refine_coset K hK hper.1 U
  have hV := hU.of_isClosed_subset V.isClosed hvu
  obtain ⟨m,x,a,_,_,hsupp,heq⟩ := rightInvariantExpansion σ.Extension V hV t (fun u => hright ⟨_,hvu u.property⟩)
  have hsum : t = ∑ i, a i • leftTranslate (x i) (subgroupIndicator V hV) := by
    ext y
    simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      Distribution.RenardHaar.leftTranslate_subgroupIndicator] using heq y
  rw [hsum]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  apply Submodule.subset_span
  have hx (u : σ.Extension) (hu : u ∈ V) : x i * u ∈ Function.support t := by
    rw [hsupp]
    exact Set.mem_iUnion.mpr ⟨i,⟨u,hu⟩,rfl⟩
  have hy : x i ∈ Function.support t := by simpa using hx 1 V.one_mem
  have hkg : g⁻¹ * x i ∈ K := ht hy
  have hs' (y : σ.Extension) (hy : y ∈ V) : (x i)⁻¹ * y * x i ∈ V := by
    simpa using hstab _ hkg y hy
  have hmem (y : σ.Extension) (hy : y ∈ Function.support t) : y ∈ kpEllipticPowerLocus σ := by
    have hky : g⁻¹ * y ∈ K := ht hy
    exact hf (by simpa using hs _ hky)
  have hcomp := isKPCompactModuloCentre_of_regularElliptic σ D hn hr (g := x i) (hmem _ hy).1
  obtain ⟨l,hl,hdiv,z,hz⟩ := period_of_stable hcomp V hs' (NeZero.pos n)
  exact ⟨V,hV,x i,z^n,l,isKPEllipticPeriod_of_coset σ (z := z) hl hdiv hz
    (fun u hu => hmem _ (hx u hu)),rfl⟩

/-- The periodic tests generate exactly the indicated support subspace. -/
theorem kpEllipticPeriodSpan_eq (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0) (hr : 0 < r) :
    letI := D.topology
    haveI := D.isTopologicalGroup
    kpEllipticPeriodSpan σ = SchwartzBruhat.supportedIn (kpEllipticPowerLocus σ) := by
  let := D.topology
  have := D.isTopologicalGroup
  refine le_antisymm (Submodule.span_le.mpr ?_) (fun f hf => mem_kpEllipticPeriodSpan σ D hn hr f hf)
  rintro f ⟨K,hK,g,z,m,hper,rfl⟩
  apply kpCosetTest_support
  simpa only [pow_one] using hper.2.2 1 (Nat.coprime_one_left m)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] [NeZero n] in
/-- Finite support on indices for each generator extends to its linear span,
with an arbitrary fixed restriction on the indices. -/
theorem kpEllipticPeriodSpan.finite [TopologicalSpace σ.Extension] [IsTopologicalGroup σ.Extension]
    {I : Type} (χ : I → Distribution σ.Extension) (Q : I → Prop)
    (h : ∀ t, IsKPEllipticPeriodTest σ t → {i | Q i ∧ χ i t ≠ 0}.Finite)
    {f : SchwartzBruhat σ.Extension} (hf : f ∈ kpEllipticPeriodSpan σ) :
    {i | Q i ∧ χ i f ≠ 0}.Finite := by
  unfold kpEllipticPeriodSpan at hf
  induction hf using Submodule.span_induction with
  | mem t ht => exact h t ht
  | zero => simp
  | add t u _ _ ht hu =>
    refine (ht.union hu).subset ?_
    rintro i ⟨hi,hn⟩
    by_cases h₁ : χ i t = 0
    · exact Or.inr ⟨hi,fun h₂ => hn (by rw [map_add,h₁,h₂,zero_add])⟩
    exact Or.inl ⟨hi,h₁⟩
  | smul c t _ ht =>
    exact ht.subset fun i hi => ⟨hi.1, fun h₀ => hi.2 (by rw [map_smul,h₀,smul_zero])⟩

end Langlands.KazhdanPatterson
