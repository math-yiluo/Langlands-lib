import Langlands.Stabilization.Local.WeightedPadic.ProjectedDenominator
import Langlands.Stabilization.Local.WeightedPadic.IntertwiningCoefficientProof
import Langlands.Stabilization.Local.WeightedPadic.RootDenominatorProof
import Langlands.Stabilization.Local.WeightedPadic.StandardCompositionProof
import Langlands.Stabilization.Local.WeightedPadic.WallFrequencies

/-! # Clearing standard operators along projected character tori -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry Topology MeasureTheory Filter
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral Weighted TwistPolynomial
open Plancherel Plancherel.ActualCommonLeviV3 Plancherel.ActualCommonLeviTensor
open Plancherel.DynamicOppositeStandardIntertwining Plancherel.DynamicCommonLeviPresentationComparison
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected
  dynamicOppositeStandardIntertwiningNonarchimedeanGroup centralizerClosedImmersion centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace
open QuotientIntegration

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
universe u v w r t

namespace StandardChart
open private expansion_operator from Langlands.Stabilization.Local.WeightedPadic.StandardIntertwiningProof

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {L Q : SourceLevi X M} {e : HeightImage M.α ≃+ Λ} {τ : TemperedOmega.{u} M}
  {H : Type r} [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
  {H' : Type t} [NormedAddCommGroup H'] [NormedSpace ℂ H']
  {m : RadicalMeasure L Q} {i : H →ₗ[ℂ] sections L e τ 0} {j : H' →ₗ[ℂ] sections Q e τ 0}
  {A : IntertwinerFraction Λ H H'}

private theorem clears_cross (hj : Function.Injective j) (ha : A.Continues L Q e τ m i j)
    {D : IntertwinerFraction Λ H H'} (hΛ : FullLattice Λ)
    (hc : ∀ z, laurent D.den (twistValues z) • laurent A.num (twistValues z) =
      laurent A.den (twistValues z) • laurent D.num (twistValues z))
    (U : Set (ComplexTwist Λ)) (ho : IsOpen U) (a : ComplexTwist Λ)
    (hu : ∀ b, a * unitary b ∈ U) (B : ComplexTwist Λ → H →L[ℂ] H')
    (d : ComplexTwist Λ → ℂ) (hd : FiniteExpansion d) (hb : ∀ v, FiniteExpansion (fun z => B z v))
    (hn : ∀ z ∈ U, d z ≠ 0)
    (ht : ∀ z ∈ U, ∃ T, StandardIntegral L Q e τ m i j z T ∧ B z = d z • T) :
    Clears m i j D := by
  have hr : U ⊆ region m i j := by
    apply interior_maximal _ ho
    intro z hz
    obtain ⟨T,hT,_⟩ := ht z hz
    exact ⟨T,hT⟩
  obtain ⟨x,hx,hax⟩ := (dense (den_ne ha)).inter_open_nonempty U ho ⟨_,hu 0⟩
  have he : ∀ z : ComplexTwist Λ, d z • laurent D.num (twistValues z) =
      laurent D.den (twistValues z) • B z := by
    apply (hd.smul (FiniteExpansion.of_laurent D.num)).eq_of_eventually
      ((FiniteExpansion.of_laurent D.den).smul (expansion_operator B hb)) x
    filter_upwards [ho.mem_nhds hx, (open_den A).mem_nhds hax] with z hz hAz
    obtain ⟨T,hT,hB⟩ := ht z hz
    apply smul_right_injective _ (show laurent A.den (twistValues z) ≠ 0 from hAz)
    dsimp only
    rw [smul_comm _ (d z), ← hc, value_eq (A := A) hAz, unique hj (ha.2 z (hr hz) hAz) hT,
      hB, smul_comm (laurent A.den _), smul_comm (d z), smul_comm (d z)]
  refine clears_of_translates hΛ hj a (fun s => ?_)
  obtain ⟨T,hT,hB⟩ := ht _ (hu s)
  refine ⟨T,hT,smul_right_injective _ (hn _ (hu s)) ?_⟩
  dsimp only
  rw [he, hB, smul_comm]

theorem continues_cross [CharZero F] {N : OpenSubgroup (rationalPoints X.G)}
    (hL : CommonLevi L Q) (hN : N.toSubgroup ≤ L.L.chart.K)
    (hi : FixedBlock L e τ N i) (hj : FixedBlock Q e τ N j) (hA : A.Continues L Q e τ m i j)
    {D : IntertwinerFraction Λ H H'} (hΛ : FullLattice Λ) (hn : D.den ≠ 0)
    (hcross : ∀ z, laurent D.den (twistValues z) • laurent A.num (twistValues z) =
      laurent A.den (twistValues z) • laurent D.num (twistValues z)) :
    D.Continues L Q e τ m i j := by
  obtain ⟨z,hz,-⟩ := hA.1
  refine continues ⟨z,hz⟩ hn ?_
  obtain ⟨χ,s⟩ := exists_presentation L
  obtain ⟨ψ,t⟩ := exists_presentation Q
  have hc := common_centralizer hL s t
  let t' : Realizes χ ψ Q.L.incl Q.L.levi Q.L.radical := ⟨t.parabolic,t.levi.trans hc,t.radical⟩
  obtain ⟨K,hK,hl⟩ := enlarge L
  have hq : Q.L.chart.K ≤ K.toSubgroup := hL.2.2 ▸ hl
  have fl := flat_of_le L hK hl (N := N) (show N.toSubgroup ≤ K.toSubgroup from hN.trans hl)
  have fq := flat_of_le Q hK hq (N := N) (show N.toSubgroup ≤ K.toSubgroup from hN.trans hl)
  have hχK := iwasawa s hl
  have hψK := iwasawa t hq
  obtain ⟨φ,a,Ω,hφ,ha,hΩ⟩ := commonStart.{v,u} L Q e s t hc K hK hχK hψK hL
  let E₀ := leviEquiv s
  have h₁ := leviEquiv_val s
  have h₂ : ∀ x, (E₀ x).val = Q.L.chart.i x := fun x => (h₁ x).trans (common_inclusion hL x)
  let π := inducing τ E₀
  obtain ⟨had,hf,hu⟩ := inducing_good τ E₀
  obtain ⟨p,hp⟩ := hΩ π had hf hu
  obtain ⟨B,hb,_,ht⟩ := restrict_block L Q e τ s t' hc E₀ h₁ h₂ φ hφ.2 K hK hχK hψK
    hl hq p m fl fq i j hi hj
  have hmon := parameter_monomial e E₀ φ hφ.2
  refine clears_cross hj.1 hA hΛ hcross (φ ⁻¹' p.region) (p.isOpen_region.preimage hφ.1) a
    (fun b => show φ (a * unitary b) ∈ p.region from hp.symm ▸ ha b) B
    (fun z => p.presentation.denominator.val (φ z))
    (regular_pullback φ hmon p.presentation.denominator) hb
    (fun z hz => p.presentation.denominator_nonzero ⟨φ z,hz⟩) ht

end StandardChart

namespace ProjectedDenominator
variable {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {D : Type*} [AddCommGroup D] [Module ℝ D] {Γ : AddSubgroup D}

section Convolution
omit [Module ℝ E] [Module ℝ D]

private def product (k d : Λ →₀ ℂ) : Λ →₀ ℂ :=
  k.sum fun x a => d.sum fun y b => Finsupp.single (x+y) (a*b)

private def conv (k : Λ →₀ ℂ) (g : Λ → ℂ) (x : Λ) : ℂ :=
  k.sum fun y a => a * g (x-y)

private theorem sum_product (k d : Λ →₀ ℂ) (g : Λ → ℂ → ℂ) (h : ∀ x, g x 0 = 0)
    (h' : ∀ x a b, g x (a + b) = g x a + g x b) :
    (product k d).sum g = k.sum fun x a => d.sum fun y b => g (x+y) (a*b) := by
  unfold product
  rw [Finsupp.sum_sum_index h h']
  simp only [Finsupp.sum_sum_index h h', Finsupp.sum_single_index (h _)]

private theorem eval_product (k d : Λ →₀ ℂ) (z : ComplexTwist Λ) :
    laurent (product k d) (twistValues z) = laurent k (twistValues z) * laurent d (twistValues z) := by
  unfold laurent
  rw [sum_product k d _ (by simp) (by simp [mul_add])]
  simp only [Finsupp.sum, val_add, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem product_apply (k d : Λ →₀ ℂ) (x : Λ) : product k d x = conv k d x := by
  unfold product conv
  rw [Finsupp.sum_apply]
  apply Finset.sum_congr rfl
  intro y _
  dsimp only
  rw [Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single (x-y)]
  · simp
  · intro z _ hz
    rw [Finsupp.single_eq_of_ne (by intro he; exact hz (by rw [he, add_sub_cancel_left]))]
  · intro hn
    simp [Finsupp.notMem_support_iff.mp hn]

private theorem conv_product (k d : Λ →₀ ℂ) (g : Λ → ℂ) (x : Λ) :
    conv (product k d) g x = conv k (conv d g) x := by
  unfold conv
  rw [sum_product k d _ (by simp) (by simp [add_mul])]
  simp only [Finsupp.sum, sub_add_eq_sub_sub, mul_assoc, Finset.mul_sum]

private theorem conv_ne {k : Λ →₀ ℂ} {g : Λ → ℂ} {x : Λ} (h : conv k g x ≠ 0) :
    ∃ y ∈ k.support, g (x-y) ≠ 0 := by
  by_contra! he
  exact h (Finset.sum_eq_zero fun y hy => by simp [he y hy])

private def FiberFinite (ρ : Λ →+ Γ) (g : Λ → ℂ) : Prop :=
  ∀ a, {x | ρ x = a ∧ g x ≠ 0}.Finite

private theorem conv_finite {ρ : Λ →+ Γ} {g : Λ → ℂ} (hg : FiberFinite ρ g) (k : Λ →₀ ℂ) :
    FiberFinite ρ (conv k g) := by
  intro a
  apply ((k.support.finite_toSet).biUnion fun y _ => (hg (a - ρ y)).image (· + y)).subset
  rintro x ⟨hx,h⟩
  obtain ⟨y,hy,hy'⟩ := conv_ne h
  exact Set.mem_biUnion hy ⟨x-y,⟨by rw [map_sub, hx],hy'⟩, sub_add_cancel x y⟩

end Convolution

omit [Module ℝ D] in
private theorem product_ne {k d : Λ →₀ ℂ} (hk : k ≠ 0) (hd : d ≠ 0) : product k d ≠ 0 := by
  obtain ⟨z,hz,hz'⟩ := ((dense hk).inter_of_isOpen_left (dense hd)
    (isOpen_ne_fun (continuous_laurent k) continuous_const)).nonempty
  intro he
  apply mul_ne_zero hz hz'
  rw [← eval_product, he]
  simp [laurent]

omit [Module ℝ D] in
private theorem finite_of_kernel {ρ : Λ →+ Γ} {k : Λ →₀ ℂ} (hk : k ≠ 0)
    (hs : ∀ x ∈ k.support, ρ x = 0) {g : Λ → ℂ} (hg : FiberFinite ρ g)
    (S : Finset Λ) (h : ∀ x, conv k g x ≠ 0 → x ∈ S) : (Function.support g).Finite := by
  refine ((S.finite_toSet).biUnion fun x _ => hg (ρ x)).subset ?_
  intro x hx
  let f := fun y => if ρ y = ρ x then g y else 0
  let p := Finsupp.ofSupportFinite f (show (Function.support f).Finite from (hg (ρ x)).subset
    (by intro y; simp [Function.mem_support, f]))
  have hp : p ≠ 0 := by
    intro he
    have hx' : p x = 0 := by simp [he]
    change f x = 0 at hx'
    exact hx (by simpa [f] using hx')
  obtain ⟨y,hy⟩ : ∃ y, product k p y ≠ 0 := by
    by_contra! hn
    exact product_ne hk hp (Finsupp.ext hn)
  rw [product_apply] at hy
  obtain ⟨z,hz,hz'⟩ := conv_ne hy
  have he : ρ y = ρ x := by
    change f (y-z) ≠ 0 at hz'
    simpa [f, map_sub, hs z hz] using (show ρ (y-z) = ρ x from by
      by_contra hn
      exact hz' (ite_eq_right hn))
  have hy' : conv k p y = conv k g y := by
    apply Finset.sum_congr rfl
    intro w hw
    change k w * f (y-w) = _
    simp [f, map_sub, hs w hw, he]
  exact Set.mem_biUnion (show y ∈ (S : Set Λ) from h y (hy' ▸ hy)) ⟨he.symm,hx⟩

open private regroup from Langlands.Stabilization.Local.WeightedPadic.IntertwiningLaurent

private def Good (ρ : Λ →+ Γ) (p : Λ →₀ ℂ) : Prop :=
  ∀ pull : RealTorus Γ →+ RealTorus Λ, DualProjection ρ pull → ∀ ν : RealTorus Λ,
    let S := {s | laurent p (fun y => phase y (ν + pull s)) ≠ 0}
    IsOpen S ∧ Dense S

private theorem good_injective {ρ : Λ →+ Γ} {p : Λ →₀ ℂ} (hp : p ≠ 0)
    (hi : Set.InjOn ρ p.support) : Good ρ p := by
  intro pull hτ ν
  refine ⟨isOpen_ne_fun (continuous_finsetSum _ fun x _ => ?_) continuous_const, ?_⟩
  · have h (x : Λ) (s : RealTorus Γ) : phase x (ν + pull s) = phase x ν * phase (ρ x) s := by
      rw [phase_add, hτ]
    simp_rw [h]
    exact (continuous_const.mul (phase_continuous _)).smul continuous_const
  intro s
  rw [mem_closure_iff_frequently]
  intro hn
  have hz : ∀ᶠ t in 𝓝 s, laurent p (fun x => phase x (ν + pull t)) = 0 := by
    simpa only [Set.mem_ofPred_eq, not_not] using hn
  let z := unitary (ν + pull s)
  let S := p.support.image ρ
  let c := fun y => ∑ x ∈ p.support with ρ x = y, twistValues z x • p x
  have ht := (show Continuous (fun t : RealTorus Γ => s + t) by fun_prop).tendsto 0
  rw [add_zero] at ht
  have he : ∀ᶠ t : RealTorus Γ in 𝓝 0, ∑ y ∈ S, phase y t • c y = 0 := by
    filter_upwards [ht.eventually hz] with t h
    rw [regroup ρ pull p z t hτ S (fun x hx => Finset.mem_image_of_mem _ hx)]
    simpa only [z, map_add, ← add_assoc, laurent, Finsupp.sum, val_mul, val_unitary, phase_add,
      mul_assoc] using h
  apply hp
  ext x
  by_contra hx
  have hxp := Finsupp.mem_support_iff.mpr hx
  have hc := phase_coeff S c he (ρ x) (Finset.mem_image_of_mem _ hxp)
  unfold c at hc
  rw [Finset.sum_eq_single_of_mem (s := p.support.filter (fun w => ρ w = ρ x)) x (Finset.mem_filter.mpr ⟨hxp,rfl⟩) (fun y hy hne =>
    (hne (hi (Finset.mem_filter.mp hy).1 hxp (Finset.mem_filter.mp hy).2)).elim)] at hc
  exact hx ((smul_eq_zero.mp hc).resolve_left (val_ne z x))

private theorem good_product {ρ : Λ →+ Γ} {p q : Λ →₀ ℂ} (hp : Good ρ p) (hq : Good ρ q) :
    Good ρ (product p q) := by
  intro pull hτ ν
  have he : {s | laurent (product p q) (fun y => phase y (ν + pull s)) ≠ 0} =
      {s | laurent p (fun y => phase y (ν + pull s)) ≠ 0} ∩
      {s | laurent q (fun y => phase y (ν + pull s)) ≠ 0} := by
    ext s
    change laurent (product p q) (twistValues (unitary (ν + pull s))) ≠ 0 ↔ _
    rw [eval_product, mul_ne_zero_iff]
    rfl
  obtain ⟨o,h⟩ := hp pull hτ ν
  obtain ⟨o',h'⟩ := hq pull hτ ν
  rw [he]
  exact ⟨o.inter o', h.inter_of_isOpen_left h' o⟩

private theorem classify {ρ : Λ →+ Γ} {p : Λ →₀ ℂ} (hp : p ≠ 0) {x : Λ}
    (hs : ∀ y ∈ p.support, ∃ n : ℤ, n • x = y) :
    (∀ y ∈ p.support, ρ y = 0) ∨ Good ρ p := by
  by_cases h : ρ x = 0
  · left
    intro y hy
    obtain ⟨n,rfl⟩ := hs y hy
    rw [map_zsmul, h, smul_zero]
  right
  apply good_injective hp
  intro y hy z hz he
  obtain ⟨n,rfl⟩ := hs y hy
  obtain ⟨m,rfl⟩ := hs z hz
  rw [map_zsmul, map_zsmul] at he
  have hh : ((n - m : ℤ) : ℝ) • (ρ x).val = 0 := by
    rw [Int.cast_smul_eq_zsmul, ← AddSubgroup.coe_zsmul, sub_smul, he, sub_self]
    rfl
  have hnm := (smul_eq_zero.mp hh).resolve_right (fun hv => h (Subtype.ext hv))
  rw [sub_eq_zero.mp (Int.cast_eq_zero.mp hnm)]

private theorem split_factors {Idx : Type*} (ρ : Λ →+ Γ) (S : Finset Idx) (q : Idx → Λ →₀ ℂ)
    (h : ∀ i ∈ S, q i ≠ 0 ∧ ((∀ y ∈ (q i).support, ρ y = 0) ∨ Good ρ (q i))) :
    ∃ k d : Λ →₀ ℂ, k ≠ 0 ∧ d ≠ 0 ∧ (∀ y ∈ k.support, ρ y = 0) ∧ Good ρ d ∧
      ∀ z, laurent (product k d) (twistValues z) = ∏ i ∈ S, laurent (q i) (twistValues z) := by
  induction S using Finset.induction_on with
  | empty =>
    let a : Λ →₀ ℂ := Finsupp.single 0 1
    have ha : a ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
    refine ⟨a,a,ha,ha,?_,good_injective ha ?_,fun z => ?_⟩
    · simp [a]
    · simp [a]
    · rw [eval_product]
      simp [a, laurent]
  | @insert i S hi ih =>
    obtain ⟨k,d,hk,hd,hs,hg,he⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    obtain ⟨hq,hq'⟩ := h i (Finset.mem_insert_self ..)
    have hr (z : ComplexTwist Λ) := he z
    simp only [eval_product] at hr
    rcases hq' with hq' | hq'
    · refine ⟨product (q i) k,d,product_ne hq hk,hd,?_,hg,fun z => ?_⟩
      · intro x hx
        obtain ⟨y,hy,hxy⟩ := conv_ne (k := q i) (g := k) (x := x)
          (by rw [← product_apply]; exact Finsupp.mem_support_iff.mp hx)
        have hz := hs _ (Finsupp.mem_support_iff.mpr hxy)
        simpa [map_sub, hq' y hy] using hz
      · rw [eval_product, eval_product, mul_assoc, hr z, Finset.prod_insert hi]
    · refine ⟨k,product (q i) d,hk,product_ne hq hd,hs,good_product hq' hg,fun z => ?_⟩
      rw [eval_product, eval_product, mul_left_comm, hr z, Finset.prod_insert hi]

section Tests
omit [Module ℝ E]
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

private def divisible (k : Λ →₀ ℂ) (p : Λ →₀ V) : Submodule ℂ (Module.Dual ℂ V) where
  carrier := {l | ∃ q : ComplexTwist Λ → ℂ, FiniteExpansion q ∧
    ∀ z, l (laurent p (twistValues z)) = laurent k (twistValues z) * q z}
  zero_mem' := ⟨_,FiniteExpansion.const 0,by simp⟩
  add_mem' := by
    rintro l m ⟨q,hq,h⟩ ⟨r,hr,h'⟩
    exact ⟨_,hq.add hr,by simp [h,h',mul_add]⟩
  smul_mem' := by
    rintro a l ⟨q,hq,h⟩
    refine ⟨_,(FiniteExpansion.const a).smul hq, fun z => ?_⟩
    simp only [LinearMap.smul_apply, h, smul_eq_mul, mul_left_comm a]

private theorem lift_division [FiniteDimensional ℂ V] {k : Λ →₀ ℂ} {p : Λ →₀ V}
    (h : ∀ v, (∀ l ∈ divisible k p, l v = 0) → v = 0) :
    ∃ q : Λ →₀ V, ∀ z, laurent p (twistValues z) =
      laurent k (twistValues z) • laurent q (twistValues z) := by
  have hb : (divisible k p).dualCoannihilator = ⊥ := by
    exact (divisible k p).dualCoannihilator.eq_bot_iff.mpr fun v hv => h v ((Submodule.mem_dualCoannihilator v).mp hv)
  have ht : divisible k p = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := divisible k p), hb, Submodule.dualAnnihilator_bot]
  let b := Module.finBasis ℂ V
  have hh (i) : b.dualBasis i ∈ divisible k p := ht.symm ▸ Submodule.mem_top
  change ∀ i, ∃ q : ComplexTwist Λ → ℂ, FiniteExpansion q ∧
    ∀ z, b.dualBasis i (laurent p (twistValues z)) = laurent k (twistValues z) * q z at hh
  choose q hq he using hh
  obtain ⟨p',hp'⟩ := FiniteExpansion.sum Finset.univ (fun i z => q i z • b i)
    (fun i _ => (hq i).smul (FiniteExpansion.const _))
  refine ⟨p', fun z => ?_⟩
  rw [← hp', Finset.smul_sum]
  simp only [smul_smul, ← he, Module.Basis.dualBasis_apply]
  exact (b.sum_repr _).symm

end Tests

omit [Module ℝ D] in
private theorem test_divisible {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Λ →+ Γ} {k d : Λ →₀ ℂ} {p : Λ →₀ V} (hk : k ≠ 0)
    (hs : ∀ y ∈ k.support, ρ y = 0) (l : Module.Dual ℂ V) {g : Λ → ℂ}
    (hg : FiberFinite ρ g) (he : ∀ x, l (p x) = conv (product k d) g x) :
    l ∈ divisible k p := by
  have h (x) : l (p x) = conv k (conv d g) x := by rw [he,conv_product]
  have hf : (Function.support (conv d g)).Finite := by
    refine finite_of_kernel hk hs (conv_finite hg d) p.support ?_
    intro x hx
    refine Finsupp.mem_support_iff.mpr fun hn => hx ?_
    rw [← h, hn, map_zero]
  let q := Finsupp.ofSupportFinite (conv d g) hf
  have hp : p.mapRange l (map_zero l) = product k q := by
    ext x
    rw [Finsupp.mapRange_apply, product_apply]
    exact h x
  refine ⟨_, FiniteExpansion.of_laurent q, fun z => ?_⟩
  rw [← eval_product, ← hp, laurent, laurent, Finsupp.sum_mapRange_index (by simp)]
  simp only [Finsupp.sum, map_sum, map_smul]

open StandardChart
open private StandardChart.finite_image from Langlands.Stabilization.Local.WeightedPadic.IntertwiningHeight

omit [Module ℝ D] in
private theorem cancel
    {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {L Q : SourceLevi X M} {e : HeightImage M.α ≃+ Λ} {τ : TemperedOmega.{u} M}
    {H : Type r} [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
    {H' : Type t} [NormedAddCommGroup H'] [NormedSpace ℂ H'] [FiniteDimensional ℂ H']
    {m : RadicalMeasure L Q} {i : H →ₗ[ℂ] sections L e τ 0} {j : H' →ₗ[ℂ] sections Q e τ 0}
    {N : OpenSubgroup (rationalPoints X.G)} (hL : CommonLevi L Q) (hΛ : FullLattice Λ)
    (hN : N.toSubgroup ≤ L.L.chart.K) (hi : FixedBlock L e τ N i) (hj : FixedBlock Q e τ N j)
    {ρ : Λ →+ Γ} (hc : ∀ (u : Q.L.chart.K) (x : Γ), IsCompact {z | ρ (qHeight L e Q u.val z) = x})
    {k d : Λ →₀ ℂ} (hk : k ≠ 0) (hd : d ≠ 0) (hs : ∀ y ∈ k.support, ρ y = 0)
    {p : Λ →₀ (H →L[ℂ] H')}
    (hA : (IntertwinerFraction.mk p (product k d)).Continues L Q e τ m i j) :
    ∃ p', (IntertwinerFraction.mk p' d).Continues L Q e τ m i j := by
  suffices hdiv : ∃ q : Λ →₀ (H →L[ℂ] H'), ∀ z,
      laurent p (twistValues z) = laurent k (twistValues z) • laurent q (twistValues z) by
    obtain ⟨q,hq⟩ := hdiv
    refine ⟨q, continues_cross hL hN hi hj hA hΛ hd (fun z => ?_)⟩
    dsimp only
    rw [hq, eval_product, mul_smul, smul_comm]
  apply lift_division
  intro T hT
  apply ContinuousLinearMap.ext
  intro v
  apply hj.1
  apply extK
  intro x hx
  simp only [zero_apply, map_zero]
  let u : Q.L.chart.K := ⟨x,hx⟩
  change (j (T v)).val u.val = 0
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro ℓ
  let l : Module.Dual ℂ (H →L[ℂ] H') :=
    { toFun := fun U => ℓ ((j (U v)).val u.val)
      map_add' := fun _ _ => by simp
      map_smul' := fun _ _ => by simp }
  let g (y : Λ) := ∫ a in {a | qHeight L e Q u.val a = y},
    ℓ (qSection L e τ Q (i v) u.val a) ∂m.ν
  refine hT l (test_divisible (ρ := ρ) (d := d) hk hs l (g := g) ?_
    (intertwiningCoefficient hL hΛ hN hi hj hA v u ℓ))
  intro a
  apply (StandardChart.finite_image (qHeight_lc L Q e u.val) (hc u a)).subset
  rintro y ⟨hy,hg⟩
  by_contra hn
  have he : {z | qHeight L e Q u.val z = y} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact hn ⟨z, (congrArg ρ (show qHeight L e Q u.val z = y from hz)).trans hy, hz⟩
  exact hg (by simp [g, he])

end ProjectedDenominator

open ProjectedDenominator StandardChart GMFamily

theorem projectedDenominator : ProjectedDenominatorStatement.{u,v,w,r} := by
  intro F _ _ _ _ _ X M L D _ _ Γ d B _ _ _ R a C τ hΓ N hN P Q H V _ _ _ _ _ _ i j hi hj m A hA
    E _ _ Λ ρ hc
  obtain ⟨p,q,hq,he⟩ := rootDenominator standardComposition C τ hΓ N hN P Q i j hi hj m A hA
  have hf (β) (hβ : β ∈ Q.val \ P.val) :
      q β ≠ 0 ∧ ((∀ y ∈ (q β).support, ρ y = 0) ∨ Good ρ (q β)) := by
    obtain ⟨hn,hs⟩ := hq β hβ
    obtain ⟨x,hx⟩ := Wall.generator C.realize hΓ (restrictedRoot a β)
    exact ⟨hn,classify hn (x := x) fun y hy => (hx y).mp (hs y hy)⟩
  obtain ⟨k,b,hk,hb,hs,hg,hm⟩ := split_factors ρ _ q hf
  have hL : CommonLevi (C.chart P) (C.chart Q) :=
    ⟨(C.inclusions P).trans (C.inclusions Q).symm, (C.origins P).trans (C.origins Q).symm,
      (C.A.sameCompact P).trans (C.A.sameCompact Q).symm⟩
  have hP : N.toSubgroup ≤ (C.chart P).L.chart.K := by
    change _ ≤ (C.A.parabolic P).chart.K
    rw [C.A.sameCompact P]
    exact hN
  have hB : (IntertwinerFraction.mk p (product k b)).Continues (C.chart P) (C.chart Q) d τ m i j := by
    refine continues_cross hL hP hi hj hA hΓ (product_ne hk hb) (fun z => ?_)
    dsimp only
    rw [hm, he]
  obtain ⟨p',hp'⟩ := ProjectedDenominator.cancel hL hΓ hP hi hj hc hk hb hs hB
  exact ⟨⟨p',b⟩,hp',hg⟩

end Langlands.Stabilization.Local.WeightedPadic
