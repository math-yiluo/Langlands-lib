import Langlands.Covering.KazhdanPatterson.KPWeightedCornerBound
import Langlands.Representation.Hecke.DoubleCosetSandwich
import Langlands.Representation.Hecke.UnitaryCornerCharacter
import Langlands.Representation.Character.ProductTraceMultiplicityOne

noncomputable section

namespace Langlands.KazhdanPatterson.WeightedTrace

open MeasureTheory HarmonicAnalysis Hecke HeckeAlgebra Character CharacterSeparation
open scoped InnerProductSpace ComplexConjugate

section Corner

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (π : Representation ℂ G E) (hπ : IsSmooth π)

private theorem smoothCompare (f : Corner μ K hK) (x : fixedVectors π K.toSubgroup) :
    (cornerAction μ π hπ K hK f x : E) =
      ((cornerAction μ (smoothPart π) (isSmooth_smoothPart π) K hK f
        (toSmoothFixed K π x (fun k hk => x.2 ⟨k, hk⟩)) : smoothVectors π) : E) := by
  apply ext_inner_left ℂ
  intro y
  rw [inner_cornerAction_smoothPart]
  exact integratedAction_dual μ π hπ _ (x : E) (innerₛₗ ℂ y)

variable [T2Space G]

private theorem commonAdjoint (f : Corner μ K hK) :
    ∃ s : Corner μ K hK, ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
      (ρ : Representation ℂ G V) (hρ : IsSmooth ρ),
      (∀ g x y, ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ) →
      ∀ x y, ⟪cornerAction μ ρ hρ K hK f x, y⟫_ℂ = ⟪x, cornerAction μ ρ hρ K hK s y⟫_ℂ := by
  have hf : f ∈ Submodule.span ℂ (Set.range (Corner.doubleCoset K hK μ)) := by
    rw [Corner.span_range_doubleCoset]; trivial
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨g, rfl⟩ := hf
    let a := fun g => μ.real (TestFunction.doubleCosetSet K g)
    refine ⟨((a g / a g⁻¹ : ℝ) : ℂ) • Corner.doubleCoset K hK μ g⁻¹, ?_⟩
    intro V _ _ ρ hρ hu x y
    have hinv : ⟪ρ g (x : V), (y : V)⟫_ℂ = ⟪(x : V), ρ g⁻¹ (y : V)⟫_ℂ := by
      rw [← hu g (x : V) (ρ g⁻¹ y), Representation.self_inv_apply]
    rw [map_smul, LinearMap.smul_apply, inner_smul_right, Submodule.coe_inner,
      Submodule.coe_inner, ← inner_conj_symm _ (y : V), smoothCompare μ K hK ρ hρ _ x,
      smoothCompare μ K hK ρ hρ _ y,
      inner_cornerAction_doubleCoset μ K hK ρ hu g _ (fun k hk => y.2 ⟨k, hk⟩),
      inner_cornerAction_doubleCoset μ K hK ρ hu g⁻¹ _ (fun k hk => x.2 ⟨k, hk⟩),
      map_mul, Complex.conj_ofReal, inner_conj_symm]
    change (( (μ.real (K : Set G))⁻¹ * a g : ℝ) : ℂ) * ⟪ρ g (x : V), (y : V)⟫_ℂ =
      ((a g / a g⁻¹ : ℝ) : ℂ) * ((( (μ.real (K : Set G))⁻¹ * a g⁻¹ : ℝ) : ℂ) * ⟪(x : V), ρ g⁻¹ (y : V)⟫_ℂ)
    rw [
      hinv, ← mul_assoc, ← Complex.ofReal_mul]
    have hp := measureReal_doubleCosetSet_pos μ K hK g⁻¹
    unfold a
    congr 2
    field_simp
  | zero => exact ⟨0, by intros; simp⟩
  | add _ _ _ _ h1 h2 =>
    obtain ⟨s, hs⟩ := h1
    obtain ⟨t, ht⟩ := h2
    refine ⟨s + t, ?_⟩
    intro V _ _ ρ hρ hu x y
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, inner_add_left,
      inner_add_right, hs ρ hρ hu, ht ρ hρ hu]
  | smul c _ _ h =>
    obtain ⟨s, hs⟩ := h
    refine ⟨conj c • s, ?_⟩
    intro V _ _ ρ hρ hu x y
    rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_left,
      inner_smul_right, hs ρ hρ hu]

end Corner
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

end Algebra

set_option maxHeartbeats 1400000 in
/-- A fixed reference test controls finite separators independently of the
finite subset. Only the summands need invariant inner products. -/
theorem localTests {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {ι : Type uI} {U : ι → Type uW} [∀ i, NormedAddCommGroup (U i)]
    [∀ i, InnerProductSpace ℂ (U i)]
    (π : ∀ i, Representation ℂ G (U i)) (hπ : ∀ i, IsAdmissible (π i))
    (hi : ∀ i, (π i).IsIrreducible)
    (hu : ∀ i g x y, ⟪π i g x, π i g y⟫_ℂ = ⟪x, y⟫_ℂ)
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (σ : Representation ℂ G W) (hσ : IsAdmissible σ) (hiσ : σ.IsIrreducible) :
    ∃ (f₀ : SchwartzBruhat G) (d : ℂ), d ≠ 0 ∧ ∀ s : Finset ι, ∃ f : SchwartzBruhat G,
      distribution μ σ hσ f = d ∧
      (∀ i ∈ s, ¬ Nonempty ((π i).Equiv σ) → distribution μ (π i) (hπ i) f = 0) ∧
      ∀ i, ‖distribution μ (π i) (hπ i) f‖ ≤ 3 * ‖distribution μ (π i) (hπ i) f₀‖ := by
  have := nontrivial_of_isIrreducible hiσ
  obtain ⟨y, hy⟩ := exists_ne (0 : W)
  obtain ⟨K, hK, hyK, -⟩ := exists_compactOpen_fixed hσ.1 hσ.1 y y
  let M : ι → Type uW := fun i => fixedVectors (π i) K.toSubgroup
  let : ∀ i, Module (Corner μ K hK) (M i) := fun i => cornerModule μ (π i) (hπ i).1 K hK
  have : ∀ i, IsScalarTower ℂ (Corner μ K hK) (M i) := fun i =>
    cornerModule_isScalarTower μ (π i) (hπ i).1 K hK
  have : ∀ i, FiniteDimensional ℂ (M i) := fun i => (hπ i).2 K
  let _ := cornerModule μ σ hσ.1 K hK
  have := cornerModule_isScalarTower μ σ hσ.1 K hK
  have := hσ.2 K
  have hn : fixedVectors σ K.toSubgroup ≠ ⊥ := fun h => hy ((Submodule.mem_bot ℂ).mp (h ▸ hyK))
  have : Nontrivial (fixedVectors σ K.toSubgroup) := Submodule.nontrivial_iff_ne_bot.mpr hn
  have := CompactCoefficientClass.isSimpleModule_fixedVectors μ σ hσ.1 K hK hiσ hn
  have hs (i : ι) (h : Nontrivial (M i)) : IsSimpleModule (Corner μ K hK) (M i) :=
    CompactCoefficientClass.isSimpleModule_fixedVectors μ (π i) (hπ i).1 K hK (hi i)
      (Submodule.nontrivial_iff_ne_bot.mp h)
  let φ := fun i => cornerAction μ (π i) (hπ i).1 K hK
  let ψ := cornerAction μ σ hσ.1 K hK
  refine ⟨toTestFunction μ (Corner.toHeckeAlgebra μ K hK 1),
    Module.finrank ℂ (fixedVectors σ K.toSubgroup), Nat.cast_ne_zero.mpr Module.finrank_pos.ne', ?_⟩
  intro t
  obtain ⟨u, hu1, hu0⟩ := killOthers (A := Corner μ K hK) (M := fixedVectors σ K.toSubgroup) M hs t
  have hr : ψ (1 - u) = 0 := by
    have he : ψ u = 1 := LinearMap.ext hu1
    rw [map_sub, map_one, he, sub_self]
  obtain ⟨s, hadj⟩ := commonAdjoint μ K hK (1 - u)
  have hb (i : ι) (x : M i) : ‖φ i s x‖ ≤ (∫ g, ‖s g‖ ∂μ) * ‖x‖ := by
    change ‖(cornerAction μ (π i) (hπ i).1 K hK s x : U i)‖ ≤ _
    rw [smoothCompare]
    exact norm_cornerAction_smoothPart_le μ K hK (π i) (hu i) s _
  obtain ⟨f, hf, hz, hbound⟩ := boundedSeparator (M := M) φ ψ (1 - u) s hr _
    (fun i => hadj (π i) (hπ i).1 (hu i)) hb
  refine ⟨toTestFunction μ (Corner.toHeckeAlgebra μ K hK f), ?_, ?_, ?_⟩
  · rw [distribution_corner, hf, LinearMap.trace_one]
  · intro i hit hne
    have hne' : ¬ Nonempty (fixedVectors σ K.toSubgroup ≃ₗ[Corner μ K hK] M i) := by
      rintro ⟨e⟩
      let z : fixedVectors σ K.toSubgroup := ⟨y, hyK⟩
      have hz' : ((e z : M i) : U i) ≠ 0 := by
        intro h
        have h0 : e z = 0 := Subtype.ext h
        exact hy (congrArg Subtype.val (e.map_eq_zero_iff.mp h0))
      refine hne (nonempty_equiv_of_cornerAction_eq_zero_iff μ K hK (hπ i).1 (hi i) hσ.1 hiσ
        (e z) z hz' hy fun a => ?_)
      have he : e (ψ a z) = φ i a (e z) := e.map_smul a z
      rw [← he, e.map_eq_zero_iff]
    have he : φ i u = 0 := LinearMap.ext (hu0 i hit hne')
    have hz' := hz i (by rw [map_sub, map_one, he, sub_zero])
    rw [distribution_corner, hz', map_zero]
  · intro i
    rw [distribution_corner, distribution_corner, map_one, LinearMap.trace_one, Complex.norm_natCast]
    exact hbound i

end Langlands.KazhdanPatterson.WeightedTrace
