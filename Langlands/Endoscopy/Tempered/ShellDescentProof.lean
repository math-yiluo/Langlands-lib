import Langlands.Endoscopy.Tempered.ShellDescentStatement
import Langlands.HarmonicAnalysis.Distribution.Haar

/-! # From local shell averages to finite restriction -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open Filter HarmonicAnalysis HarmonicAnalysis.UnitConjugation HarmonicAnalysis.Distribution

namespace ShellDescent

variable {Y : Type} [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    (L : AddSubgroup Y) (ho : IsOpen (L : Set Y)) (hc : IsCompact (L : Set Y))

/-- To kill an invariant test it is enough to kill the cosets in its support. -/
theorem cosets (T : Distribution Y) (f : SchwartzBruhat Y) (hf : f ∈ latticeInvariantTests L)
    (ht : ∀ x, f x ≠ 0 → T (latticeCosetTest L ho hc x) = 0) : T f = 0 := by
  classical
  let u (z : ℂ) := if z = 0 then (0 : ℂ) else 1
  let a : LocallyConstant Y ℂ := ⟨u ∘ f, f.locallyConstant.comp u⟩
  have he (x : Y) : multiplyTest a (latticeCosetTest L ho hc x) =
      u (f x) • latticeCosetTest L ho hc x := by
    apply Hecke.TestFunction.ext
    intro y
    rw [multiplyTest_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
      latticeCosetTest_apply]
    by_cases h : QuotientAddGroup.mk' L y = QuotientAddGroup.mk' L x
    · obtain ⟨t, ht', h'⟩ := (QuotientAddGroup.mk'_eq_mk' L).mp h
      have hxy : f y = f x := by rw [← h']; exact (hf t ht' y).symm
      change u (f y) * _ = _
      rw [hxy]
    · simp only [ite_eq_right h, mul_zero]
  have hle : latticeInvariantTests L ≤ LinearMap.ker (T.comp (multiplyTest a)) := by
    rw [← latticeCosetSpan L ho hc]
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, he, map_smul]
    by_cases hx : f x = 0
    · simp [u, hx]
    · rw [ht _ hx, smul_zero]
  have ha : multiplyTest a f = f := by
    apply Hecke.TestFunction.ext
    intro x
    rw [multiplyTest_apply]
    change u (f x) * f x = f x
    by_cases hx : f x = 0 <;> simp [u, hx]
  have h' : T (multiplyTest a f) = 0 := hle hf
  rwa [ha] at h'

private theorem finiteRestriction (J : Submodule ℂ (Distribution Y))
    (C : Set Y) (hC : IsCompact C)
    (h : ∀ T ∈ J, (∀ x ∈ C, T (latticeCosetTest L ho hc x) = 0) →
      ∀ f ∈ latticeInvariantTests L, T f = 0) :
    ∃ W : Submodule ℂ (Module.Dual ℂ (latticeInvariantTests L)), FiniteDimensional ℂ W ∧
      ∀ T ∈ J, T.comp (latticeInvariantTests L).subtype ∈ W := by
  classical
  let V := latticeInvariantTests L
  let res : Distribution Y →ₗ[ℂ] Module.Dual ℂ V :=
    { toFun := fun T => T.comp V.subtype
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let W := J.map res
  refine ⟨W, ?_, fun T hT => ⟨T, hT, rfl⟩⟩
  let b (x : Y) : V := ⟨latticeCosetTest L ho hc x, latticeCosetTest_mem L ho hc x⟩
  have hb : IsLocallyConstant b := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    have hv := (Homeomorph.addLeft x).isOpenMap _ ho
    filter_upwards [hv.mem_nhds (show x ∈ Homeomorph.addLeft x '' (L : Set Y)
      from ⟨0, L.zero_mem, add_zero x⟩)] with y hy
    obtain ⟨t, ht, rfl⟩ := hy
    have he : QuotientAddGroup.mk' L (x + t) = QuotientAddGroup.mk' L x :=
      ((QuotientAddGroup.mk'_eq_mk' L).mpr ⟨t, ht, rfl⟩).symm
    apply Subtype.ext
    apply Hecke.TestFunction.ext
    intro z
    change latticeCosetTest L ho hc (x + t) z = latticeCosetTest L ho hc x z
    simp only [latticeCosetTest_apply, he]
  let P := b '' C
  let : TopologicalSpace V := ⊥
  let : DiscreteTopology V := ⟨rfl⟩
  let : Fintype P := (hC.image hb.continuous).finite_of_discrete.fintype
  let E : W →ₗ[ℂ] (P → ℂ) := LinearMap.pi fun q =>
    (Module.Dual.eval ℂ V q.val).comp W.subtype
  apply FiniteDimensional.of_injective E
  intro a a' haa
  obtain ⟨T, hT, he⟩ := (a - a').property
  have hz : E (a - a') = 0 := by rw [map_sub, haa, sub_self]
  have h0 (x : Y) (hx : x ∈ C) : T (latticeCosetTest L ho hc x) = 0 := by
    have h' := congrFun hz ⟨b x, Set.mem_image_of_mem b hx⟩
    change (a - a').val (b x) = 0 at h'
    rwa [← he] at h'
  apply sub_eq_zero.mp
  apply Subtype.ext
  rw [← he]
  ext f
  exact h T hT h0 f.val f.property

variable {F : Type} [Field F] [Module F Y]
    {p : Fˣ} {N : Set Y} {R : ℕ → Distribution Y}

/-- Conic vanishing at exponent zero gives eventual vanishing of every test
that is zero on the cone. -/
theorem concentrates [CompactOpenExhaustion Y] [LocallyCompactSpace Y]
    [SecondCountableTopology Y] (hv : ConicVanishing p N R)
    (f : SchwartzBruhat Y) (hf : ∀ x ∈ N, f x = 0) :
    ∀ᶠ n in atTop, R n f = 0 := by
  obtain ⟨U, hu, hU⟩ := exists_nhds_add_eq_of_mem_schwartzBruhatSubmodule f.property
  obtain ⟨M, hm, hmo, hmu⟩ := CompactOpenExhaustion.exists_subset U hu
  have hdis : Disjoint (Function.support f) N := Set.disjoint_left.mpr fun x hx h => hx (hf x h)
  filter_upwards [hv _ (Hecke.TestFunction.isCompact_support f) hdis M hmo hm] with n hn
  apply cosets M hmo hm _ f (hU M hmu)
  intro x hx
  apply hn 0 x
  intro y hy
  rw [pow_zero, one_smul]
  exact show f (x + y) ≠ 0 by rwa [hU M hmu y hy x]

private def Reduces (p : Fˣ) (A : Set Y) (R : ℕ → Distribution Y)
    (S : Set Y) : Prop :=
  ∃ a b : ℕ, ∀ h ≥ a, ∀ x : Y, p ^ (h + 1) • x ∈ S →
    ∃ f ∈ latticeInvariantTests L, (∀ y : Y, f y ≠ 0 → p ^ h • y ∈ A) ∧
      ∀ n ≥ b, R n f = R n (latticeCosetTest L ho hc x)

variable [TopologicalSpace F] [ContinuousSMul F Y] {A : Set Y}

private theorem offCone [LocallyCompactSpace Y] (hN : IsClosed N)
    (hp : Tendsto (fun h : ℕ => (p : F) ^ h) atTop (𝓝 0))
    (hv : ConicVanishing p N R) (z : Y) (hz : z ∉ N) :
    ∃ V ∈ 𝓝 z, Reduces L ho hc p A R V := by
  obtain ⟨C, hC, hzC, hsub⟩ := exists_compact_subset hN.isOpen_compl hz
  have hd : Disjoint C N := Set.disjoint_left.mpr fun _ hx => hsub hx
  obtain ⟨b, hb⟩ := eventually_atTop.mp (hv C hC hd L ho hc)
  let W := {q : (Y × F) × Y | q.1.1 + q.1.2 • q.2 ∈ interior C}
  have hw : IsOpen W :=
    isOpen_interior.preimage (continuous_fst.fst.add (continuous_fst.snd.smul continuous_snd))
  have hs : ({(z, (0 : F))} : Set (Y × F)) ×ˢ (L : Set Y) ⊆ W := by
    rintro ⟨q, y⟩ ⟨hq, -⟩
    change q = _ at hq
    change q.1 + q.2 • y ∈ interior C
    simpa only [hq, zero_smul, add_zero] using hzC
  obtain ⟨U, B, hu, -, hU, hB, h⟩ := generalized_tube_lemma isCompact_singleton hc hw hs
  obtain ⟨V, hV, D, hD, hVD⟩ :=
    mem_nhds_prod_iff.mp (hu.mem_nhds (hU (Set.mem_singleton _)))
  obtain ⟨a, ha⟩ := eventually_atTop.mp ((hp.comp (tendsto_add_atTop_nat 1)).eventually hD)
  refine ⟨V, hV, a, b, fun m hm x hx => ⟨0, (latticeInvariantTests L).zero_mem,
    fun _ hy => (hy rfl).elim, fun n hn => ?_⟩⟩
  rw [map_zero]
  symm
  apply hb n hn (m + 1) x
  intro y hy
  rw [smul_add]
  have hm' : (p : F) ^ (m + 1) ∈ D := ha m hm
  have hi : p ^ (m + 1) • x + (p : F) ^ (m + 1) • y ∈ interior C :=
    h (a := ((p ^ (m + 1) • x, (p : F) ^ (m + 1)), y)) ⟨hVD ⟨hx, hm'⟩, hB hy⟩
  rw [← Units.val_pow_eq_pow_val, ← Units.smul_def] at hi
  exact interior_subset hi

private theorem uniform [LocallyCompactSpace Y] {G : Type*} [Group G] [TopologicalSpace G]
    [MulAction G Y] [ContinuousSMul G Y] (hN : IsClosed N)
    (hp : Tendsto (fun h : ℕ => (p : F) ^ h) atTop (𝓝 0))
    (ha : IsCompact A) (hao : IsOpen A) (hi : LatticeInvariance G R)
    (hv : ConicVanishing p N R) (hd : ShellAverages G p N A L ho hc) :
    Reduces L ho hc p A R (A \ (Homeomorph.smul p '' A)) := by
  have hs := ha.diff ((Homeomorph.smul p).isOpenMap _ hao)
  apply hs.induction_on (p := Reduces L ho hc p A R)
  · exact ⟨0, 0, fun _ _ _ hx => hx.elim⟩
  · rintro s t hst ⟨a, b, h⟩
    exact ⟨a, b, fun m hm x hx => h m hm x (hst hx)⟩
  · rintro s t ⟨a, b, h⟩ ⟨a', b', h'⟩
    refine ⟨max a a', max b b', fun m hm x hx => ?_⟩
    rcases hx with hx | hx
    · obtain ⟨f, hf, hu, he⟩ := h m (le_of_max_le_left hm) x hx
      exact ⟨f, hf, hu, fun n hn => he n (le_of_max_le_left hn)⟩
    · obtain ⟨f, hf, hu, he⟩ := h' m (le_of_max_le_right hm) x hx
      exact ⟨f, hf, hu, fun n hn => he n (le_of_max_le_right hn)⟩
  · intro z hz
    by_cases hz' : z ∈ N
    · obtain ⟨V, hV, K, hK, M, hmo, hmc, ht⟩ := hd z hz hz'
      obtain ⟨a, ha'⟩ := eventually_atTop.mp ht
      obtain ⟨b, hb⟩ := eventually_atTop.mp (hi K hK M hmo hmc)
      refine ⟨V, mem_nhdsWithin_of_mem_nhds hV, a, b, fun m hm x hx => ?_⟩
      obtain ⟨f, hf, hu, he⟩ := ha' m hm x hx
      exact ⟨f, hf, hu, fun n hn => he _ (hb n hn)⟩
    · obtain ⟨V, hV, h⟩ := offCone L ho hc (A := A) hN hp hv z hz'
      exact ⟨V, mem_nhdsWithin_of_mem_nhds hV, h⟩

private theorem restrict (hp : Tendsto (fun h : ℕ => (p : F) ^ h) atTop (𝓝 0))
    (ha : IsCompact A) (hao : IsOpen A) (h0 : (0 : Y) ∈ A)
    (hd : Reduces L ho hc p A R (A \ (Homeomorph.smul p '' A))) :
    ∃ W : Submodule ℂ (Module.Dual ℂ (latticeInvariantTests L)), FiniteDimensional ℂ W ∧
      ∀ᶠ n in atTop, (R n).comp (latticeInvariantTests L).subtype ∈ W := by
  obtain ⟨a, b, hh⟩ := hd
  let J := Submodule.span ℂ (R '' Set.Ici b)
  let C := Homeomorph.smul (p ^ a) ⁻¹' A
  have hc' : IsCompact C := (Homeomorph.smul (p ^ a)).isCompact_preimage.mpr ha
  have sep (T : Distribution Y) (ht : T ∈ J)
      (h : ∀ x ∈ C, T (latticeCosetTest L ho hc x) = 0) :
      ∀ f ∈ latticeInvariantTests L, T f = 0 := by
    have aux (m : ℕ) : ∀ x : Y, p ^ (m + a) • x ∈ A → T (latticeCosetTest L ho hc x) = 0 := by
      induction m with
      | zero =>
        rw [zero_add]
        exact h
      | succ m ih =>
        rw [Nat.succ_add]
        intro x hx
        by_cases hm : p ^ (m + a) • x ∈ A
        · exact ih x hm
        have hs : p ^ (m + a + 1) • x ∈ A \ (Homeomorph.smul p '' A) := by
          refine ⟨hx, ?_⟩
          rw [pow_succ', mul_smul]
          intro hi
          obtain ⟨y, hy, he⟩ := hi
          have he' := (Homeomorph.smul p).injective
            (show Homeomorph.smul p y = Homeomorph.smul p (p ^ (m + a) • x) from he)
          exact hm (he' ▸ hy)
        obtain ⟨f, hf, hu, he⟩ := hh _ (Nat.le_add_left a m) x hs
        let E := Module.Dual.eval ℂ (SchwartzBruhat Y) (f - latticeCosetTest L ho hc x)
        have hle : J ≤ LinearMap.ker E := by
          apply Submodule.span_le.mpr
          rintro _ ⟨n, hn, rfl⟩
          change R n (f - latticeCosetTest L ho hc x) = 0
          rw [map_sub, he n hn, sub_self]
        have he' : T (f - latticeCosetTest L ho hc x) = 0 := hle ht
        rw [map_sub, sub_eq_zero] at he'
        rw [← he']
        exact cosets L ho hc T f hf (fun y hy => ih y (hu y hy))
    intro f hf
    apply cosets L ho hc T f hf
    intro x _
    have ht' : Tendsto (fun m : ℕ => (p : F) ^ (m + a) • x) atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_smul] using
        (hp.comp (tendsto_add_atTop_nat a)).smul (tendsto_const_nhds (x := x))
    obtain ⟨m, hm⟩ := (ht'.eventually (hao.mem_nhds h0)).exists
    apply aux m x
    rwa [Units.smul_def, Units.val_pow_eq_pow_val]
  obtain ⟨W, hw, hW⟩ := finiteRestriction L ho hc J C hc' sep
  refine ⟨W, hw, ?_⟩
  filter_upwards [eventually_ge_atTop b] with n hn
  exact hW _ (Submodule.subset_span ⟨n, hn, rfl⟩)

end ShellDescent

universe g

/-- Descent on a compact shell: the conic vanishing, the local shell averages
and eventual lattice invariance give `LocalHoweBounds` at the level `L`. -/
theorem shellDescent : ShellDescentStatement.{g} := by
  intro F _ _ _ _ Y _ _ _ _ _ G _ _ _ _ p N A L ho hc R hp hN ha hao h0 hi hv hd
  let := IsModuleTopology.isTopologicalAddGroup F Y
  let := locallyCompactSpace_of_finiteDimensional F Y
  let := secondCountableTopology_of_finiteDimensional F Y
  let := compactOpenExhaustion_of_finiteDimensional F Y
  exact ⟨ShellDescent.concentrates hv, L, ho, hc, ShellDescent.restrict L ho hc hp ha hao h0
    (ShellDescent.uniform L ho hc hN hp ha hao hi hv hd)⟩

end Langlands.Endoscopy.Tempered
