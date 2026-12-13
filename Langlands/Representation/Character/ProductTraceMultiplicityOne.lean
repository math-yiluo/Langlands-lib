import Langlands.Representation.Character.ProductTraceMultiplicityOneStatement
import Langlands.Representation.Character.ProportionalSeparation

/-! # Separation in convergent sums of product characters -/

noncomputable section

namespace Langlands.Character

open MeasureTheory HarmonicAnalysis CharacterSeparation

universe uP uG uW uI

section Algebra

variable {A : Type*} [Ring A] [Algebra ℂ A]
variable {M : Type*} [AddCommGroup M] [Module ℂ M] [Module A M] [IsScalarTower ℂ A M]
variable {N : Type*} [AddCommGroup N] [Module ℂ N] [Module A N] [IsScalarTower ℂ A N]

-- The two summands in the density argument may have different carrier types.
private theorem separatePair [FiniteDimensional ℂ M] [FiniteDimensional ℂ N]
    [IsSimpleModule A M] [IsSimpleModule A N] (hne : ¬ Nonempty (M ≃ₗ[A] N)) :
    ∃ r : A, (∀ x : M, r • x = x) ∧ (∀ y : N, r • y = 0) := by
  have hMN : ∀ f : M →ₗ[A] N, f = 0 := fun f =>
    f.bijective_or_eq_zero.resolve_left fun hf => hne ⟨LinearEquiv.ofBijective f hf⟩
  have hNM : ∀ f : N →ₗ[A] M, f = 0 := fun f =>
    f.bijective_or_eq_zero.resolve_left fun hf => hne ⟨(LinearEquiv.ofBijective f hf).symm⟩
  have hsemi : IsSemisimpleModule A (M × N) := by
    have hsup := IsSemisimpleModule.sup (IsSemisimpleModule.range (LinearMap.inl A M N))
      (IsSemisimpleModule.range (LinearMap.inr A M N))
    rw [LinearMap.sup_range_inl_inr] at hsup
    exact IsSemisimpleModule.congr Submodule.topEquiv.symm
  have h1 : ∀ (φ : Module.End A (M × N)) (n : N), (φ (0, n)).1 = 0 := fun φ n =>
    LinearMap.congr_fun (hNM ((LinearMap.fst A M N).comp (φ.comp (LinearMap.inr A M N)))) n
  have h2 : ∀ (φ : Module.End A (M × N)) (m : M), (φ (m, 0)).2 = 0 := fun φ m =>
    LinearMap.congr_fun (hMN ((LinearMap.snd A M N).comp (φ.comp (LinearMap.inl A M N)))) m
  -- The projection onto `M` commutes with every `A`-endomorphism of `M × N`.
  let p : Module.End (Module.End A (M × N)) (M × N) :=
    { toFun := fun x => (x.1, 0)
      map_add' := fun x y => by simp
      map_smul' := fun φ x => by
        change ((φ x).1, (0 : N)) = φ (x.1, 0)
        have hx : x = (x.1, 0) + (0, x.2) := by simp
        refine Prod.ext ?_ (h2 φ x.1).symm
        conv_lhs => rw [hx]
        rw [map_add, Prod.fst_add, h1, add_zero] }
  let bM := Module.finBasis ℂ M
  let bN := Module.finBasis ℂ N
  classical
  obtain ⟨r, hr⟩ := jacobson_density p
    ((Finset.univ.image fun i => ((bM i, 0) : M × N)) ∪
      (Finset.univ.image fun j => ((0, bN j) : M × N)))
  have hrM : DistribSMul.toLinearMap ℂ M r = LinearMap.id := by
    refine bM.ext fun i => ?_
    have hi := hr (bM i, 0) (Finset.mem_union_left _ (Finset.mem_image_of_mem _
      (Finset.mem_univ i)))
    have := congrArg Prod.fst hi
    simpa [p] using this.symm
  have hrN : DistribSMul.toLinearMap ℂ N r = 0 := by
    refine bN.ext fun j => ?_
    have hj := hr (0, bN j) (Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_univ j)))
    have := congrArg Prod.snd hj
    simpa [p] using this.symm
  exact ⟨r, LinearMap.congr_fun hrM, LinearMap.congr_fun hrN⟩

variable {ι : Type uI} (U : ι → Type uW) [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
    [∀ i, Module A (U i)] [∀ i, IsScalarTower ℂ A (U i)] [∀ i, FiniteDimensional ℂ (U i)]

private theorem killOthers [FiniteDimensional ℂ M] [IsSimpleModule A M]
    (hs : ∀ i, Nontrivial (U i) → IsSimpleModule A (U i)) (s : Finset ι) :
    ∃ r : A, (∀ x : M, r • x = x) ∧
      ∀ i ∈ s, ¬ Nonempty (M ≃ₗ[A] U i) → ∀ y : U i, r • y = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_smul _, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨r, hr, hz⟩ := ih
    have hi : ∃ t : A, (∀ x : M, t • x = x) ∧
        (¬ Nonempty (M ≃ₗ[A] U i) → ∀ y : U i, t • y = 0) := by
      by_cases h : Nonempty (M ≃ₗ[A] U i)
      · exact ⟨1, one_smul _, fun hn => (hn h).elim⟩
      rcases subsingleton_or_nontrivial (U i) with h0 | h0
      · exact ⟨1, one_smul _, fun _ _ => Subsingleton.elim _ _⟩
      have := hs i h0
      obtain ⟨t, ht, ht'⟩ := separatePair h
      exact ⟨t, ht, fun _ => ht'⟩
    obtain ⟨t, ht, ht'⟩ := hi
    refine ⟨t * r, fun x => by rw [mul_smul, hr, ht], ?_⟩
    intro j hj hn y
    rw [mul_smul]
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ht' hn _
    · rw [hz j hj hn, smul_zero]

private theorem trace_unit [FiniteDimensional ℂ M] {r : A} (h : ∀ x : M, r • x = x) :
    LinearMap.trace ℂ M (DistribSMul.toLinearMap ℂ M r) = (Module.finrank ℂ M : ℂ) := by
  have he : DistribSMul.toLinearMap ℂ M r = LinearMap.id := LinearMap.ext h
  rw [he, LinearMap.trace_id]

private theorem trace_vanish {r : A} (h : ∀ x : M, r • x = 0) :
    LinearMap.trace ℂ M (DistribSMul.toLinearMap ℂ M r) = 0 := by
  have he : DistribSMul.toLinearMap ℂ M r = 0 := LinearMap.ext h
  rw [he, map_zero]

private theorem weightedTrace [FiniteDimensional ℂ N] [IsSimpleModule A N]
    (hs : ∀ i, Nontrivial (U i) → IsSimpleModule A (U i))
    (a : ι → ℕ) (b : ℂ) (j : ι) [Nontrivial (U j)] (hj : a j ≠ 0)
    (heq : ∀ r : A, HasSum (fun i => (a i : ℂ) *
      LinearMap.trace ℂ (U i) (DistribSMul.toLinearMap ℂ (U i) r))
      (b * LinearMap.trace ℂ N (DistribSMul.toLinearMap ℂ N r))) :
    Nonempty (U j ≃ₗ[A] N) := by
  classical
  have := hs j inferInstance
  by_contra hn
  obtain ⟨t, ht, ht'⟩ := separatePair hn
  have hlim := (heq 1).summable.tendsto_cofinite_zero
  have hs' := Filter.eventually_cofinite.mp (hlim.eventually (Metric.ball_mem_nhds _ one_pos))
  let s := hs'.toFinset
  obtain ⟨u, hu, hu'⟩ := killOthers (M := U j) U hs s
  let r := t * u
  have hr (x : U j) : r • x = x := by rw [show r = t * u from rfl, mul_smul, hu, ht]
  have hz (x : N) : r • x = 0 := by rw [show r = t * u from rfl, mul_smul, ht']
  let c (i : ι) := if Nonempty (U j ≃ₗ[A] U i) then a i * Module.finrank ℂ (U i) else 0
  have hc : HasSum (fun i => (c i : ℂ)) 0 := by
    have h := heq r
    rw [trace_vanish hz, mul_zero] at h
    refine h.congr_fun fun i => ?_
    dsimp only [c]
    split_ifs with hi
    · obtain ⟨e⟩ := hi
      have he (y : U i) : r • y = y := by
        obtain ⟨x, rfl⟩ := e.surjective y
        rw [← map_smul, hr]
      rw [trace_unit he, Nat.cast_mul]
    rw [Nat.cast_zero]
    by_cases his : i ∈ s
    · have hzero (y : U i) : r • y = 0 := by
        change (t * u) • y = 0
        rw [mul_smul, hu' i his hi, smul_zero]
      rw [trace_vanish hzero, mul_zero]
    have hb := of_not_not fun h => his (hs'.mem_toFinset.mpr h)
    rw [trace_unit (one_smul A : ∀ x : U i, (1 : A) • x = x), ← Nat.cast_mul] at hb
    simp only [dist_zero_right, Complex.norm_natCast] at hb
    have h0 : a i * Module.finrank ℂ (U i) = 0 := Nat.lt_one_iff.mp (by exact_mod_cast hb)
    rcases mul_eq_zero.mp h0 with ha | hd
    · rw [ha, Nat.cast_zero, zero_mul]
    have : Subsingleton (U i) := by
      rcases subsingleton_or_nontrivial (U i) with h | h
      · exact h
      · exact ((Module.finrank_pos (R := ℂ) (M := U i)).ne' hd).elim
    rw [trace_vanish (fun x : U i => (Subsingleton.elim (r • x) 0)), mul_zero]
  have hsmall := hc.eventually (Metric.ball_mem_nhds _ one_pos)
  obtain ⟨l, hl⟩ := Filter.eventually_atTop.1 hsmall
  have hb := hl (insert j l) (Finset.subset_insert _ _)
  change dist (∑ i ∈ insert j l, (c i : ℂ)) 0 < 1 at hb
  rw [← Nat.cast_sum, dist_zero_right, Complex.norm_natCast] at hb
  have hlt : ∑ i ∈ insert j l, c i < 1 := by exact_mod_cast hb
  have hle := Finset.single_le_sum (f := c) (fun i _ => Nat.zero_le _) (Finset.mem_insert_self j l)
  have hj' : Nonempty (U j ≃ₗ[A] U j) := ⟨LinearEquiv.refl _ _⟩
  have hpos : 0 < c j := by
    simp only [c, ite_eq_left hj']
    exact Nat.mul_pos (Nat.pos_of_ne_zero hj) Module.finrank_pos
  omega

end Algebra

section Local

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {ι : Type uI} {U : ι → Type uW} [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
    (π : ∀ i, Representation ℂ G (U i)) (hπ : ∀ i, IsAdmissible (π i))
    (hi : ∀ i, (π i).IsIrreducible)

include hi in
private theorem integralTest (j : ι) :
    ∃ (f : SchwartzBruhat G) (a : ι → ℕ), a j ≠ 0 ∧
      ∀ i, distribution μ (π i) (hπ i) f = (a i : ℂ) := by
  have := nontrivial_of_isIrreducible (hi j)
  obtain ⟨x, hx⟩ := exists_ne (0 : U j)
  obtain ⟨K, hK, hxK, -⟩ := exists_compactOpen_fixed (hπ j).1 (hπ j).1 x x
  refine ⟨Hecke.HeckeAlgebra.toTestFunction μ
    (Hecke.HeckeAlgebra.Corner.toHeckeAlgebra μ K hK 1),
    fun i => Module.finrank ℂ (fixedVectors (π i) K.toSubgroup), ?_, fun i => ?_⟩
  · have := (hπ j).2 K
    have : Nontrivial (fixedVectors (π j) K.toSubgroup) :=
      ⟨⟨⟨x, hxK⟩, 0, fun h => hx (congrArg Subtype.val h)⟩⟩
    exact Module.finrank_pos.ne'
  · have := (hπ i).2 K
    rw [distribution_corner, map_one]
    exact LinearMap.trace_one ℂ _

set_option maxHeartbeats 1200000 in
include hi in
private theorem weightedCharacter {W : Type uW} [AddCommGroup W] [Module ℂ W]
    (σ : Representation ℂ G W) (hσ : IsAdmissible σ) (hiσ : σ.IsIrreducible)
    (a : ι → ℕ) (b : ℂ) (j : ι) (hj : a j ≠ 0)
    (heq : ∀ f, HasSum (fun i => (a i : ℂ) * distribution μ (π i) (hπ i) f)
      (b * distribution μ σ hσ f)) : Nonempty ((π j).Equiv σ) := by
  have := nontrivial_of_isIrreducible (hi j)
  have := nontrivial_of_isIrreducible hiσ
  obtain ⟨x, hx⟩ := exists_ne (0 : U j)
  obtain ⟨y, hy⟩ := exists_ne (0 : W)
  obtain ⟨K, hK, hxK, hyK⟩ := exists_compactOpen_fixed (hπ j).1 hσ.1 x y
  let M : ι → Type uW := fun i => fixedVectors (π i) K.toSubgroup
  let : ∀ i, Module (Hecke.HeckeAlgebra.Corner μ K hK) (M i) := fun i =>
    Hecke.cornerModule μ (π i) (hπ i).1 K hK
  have : ∀ i, IsScalarTower ℂ (Hecke.HeckeAlgebra.Corner μ K hK) (M i) := fun i =>
    Hecke.cornerModule_isScalarTower μ (π i) (hπ i).1 K hK
  have : ∀ i, FiniteDimensional ℂ (M i) := fun i => (hπ i).2 K
  have : Nontrivial (M j) := ⟨⟨⟨x, hxK⟩, 0, fun h => hx (congrArg Subtype.val h)⟩⟩
  let _ := Hecke.cornerModule μ σ hσ.1 K hK
  have := Hecke.cornerModule_isScalarTower μ σ hσ.1 K hK
  have := hσ.2 K
  have hn : fixedVectors σ K.toSubgroup ≠ ⊥ := fun h =>
    hy ((Submodule.mem_bot ℂ).mp (h ▸ hyK))
  have := CompactCoefficientClass.isSimpleModule_fixedVectors μ σ hσ.1 K hK hiσ hn
  have hs (i : ι) (h : Nontrivial (M i)) : IsSimpleModule (Hecke.HeckeAlgebra.Corner μ K hK) (M i) :=
    CompactCoefficientClass.isSimpleModule_fixedVectors μ (π i) (hπ i).1 K hK (hi i)
      (Submodule.nontrivial_iff_ne_bot.mp h)
  obtain ⟨φ⟩ := weightedTrace (A := Hecke.HeckeAlgebra.Corner μ K hK)
    (N := fixedVectors σ K.toSubgroup) M hs a b j hj
    fun r => by
      have he := heq (Hecke.HeckeAlgebra.toTestFunction μ
        (Hecke.HeckeAlgebra.Corner.toHeckeAlgebra μ K hK r))
      simp only [distribution_corner] at he
      exact he
  let z : M j := ⟨x, hxK⟩
  have hz : ((φ z : fixedVectors σ K.toSubgroup) : W) ≠ 0 := by
    intro h
    have h0 : φ z = 0 := Subtype.ext h
    exact hx (congrArg Subtype.val (φ.map_eq_zero_iff.mp h0))
  refine Hecke.nonempty_equiv_of_cornerAction_eq_zero_iff μ K hK (hπ j).1 (hi j) hσ.1 hiσ
    z (φ z) hx hz fun e => ?_
  have hφ : φ (Hecke.cornerAction μ (π j) (hπ j).1 K hK e z) =
      Hecke.cornerAction μ σ hσ.1 K hK e (φ z) := φ.map_smul e z
  rw [← hφ, φ.map_eq_zero_iff]

end Local

section Product

private theorem prod_update {P : Type uP} [Fintype P] [DecidableEq P]
    {F : P → Type*} (d : ∀ v, F v → ℂ) (f : ∀ v, F v) (w : P) (x : F w) :
    (∏ v, d v (Function.update f w x v)) =
      (∏ v ∈ Finset.univ.erase w, d v (f v)) * d w x := by
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ w), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun v hv => ?_
  rw [Function.update_of_ne (Finset.mem_erase.mp hv).1]

/-- Isolate each place using compact open idempotents at the others, then count
terms on a tuple with nonzero character. -/
theorem productTraceMultiplicityOne : ProductTraceMultiplicityOneStatement.{uP, uG, uW, uI} := by
  classical
  intro P _ G _ _ _ _ _ _ _ _ μ _ W _ _ σ hσ ι U _ _ π hπ hiσ hi heq
  have hiso (j : ι) (w : P) : Nonempty ((π j w).Equiv (σ w)) := by
    choose f a ha hf using fun v => integralTest (μ v) (fun i => π i v)
      (fun i => hπ i v) (fun i => hi i v) j
    refine weightedCharacter (μ w) (fun i => π i w) (fun i => hπ i w) (fun i => hi i w)
      (σ w) (hσ w) (hiσ w) (fun i => ∏ v ∈ Finset.univ.erase w, a v i)
      (∏ v ∈ Finset.univ.erase w, distribution (μ v) (σ v) (hσ v) (f v)) j
      (Finset.prod_ne_zero_iff.mpr fun v _ => ha v) fun x => ?_
    have h := heq (Function.update f w x)
    rw [prod_update (fun v => ⇑(distribution (μ v) (σ v) (hσ v))) f w x] at h
    refine h.congr_fun fun i => ?_
    rw [prod_update (fun v => ⇑(distribution (μ v) (π i v) (hπ i v))) f w x, Nat.cast_prod]
    simp only [hf]
  choose f hf using fun v => exists_distribution_ne_zero (μ v) (hσ v) (hiσ v)
  let z := ∏ v, distribution (μ v) (σ v) (hσ v) (f v)
  have hz : z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ => hf v
  have hsum : HasSum (fun _ : ι => z) z := by
    refine (heq f).congr_fun fun i => Finset.prod_congr rfl fun v _ => ?_
    obtain ⟨e⟩ := hiso i v
    rw [distribution_eq_of_equivariant (μ v) (π i v) (hπ i v) (σ v) (hσ v) e.toLinearEquiv
      (fun g x => LinearMap.congr_fun (e.isIntertwining' g) x)]
  have hc := hsum.tsum_eq
  rw [tsum_const, nsmul_eq_mul] at hc
  have hone : (Nat.card ι : ℂ) = 1 := mul_right_cancel₀ hz (hc.trans (one_mul z).symm)
  obtain ⟨hsub, ⟨i⟩⟩ := Nat.card_eq_one_iff_unique.mp (show Nat.card ι = 1 by exact_mod_cast hone)
  exact ⟨i, fun j => hsub.elim j i, hiso i⟩

end Product

end Langlands.Character
