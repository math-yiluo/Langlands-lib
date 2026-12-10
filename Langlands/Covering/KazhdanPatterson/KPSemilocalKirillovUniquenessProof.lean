import Langlands.Covering.KazhdanPatterson.KPSemilocalKirillovUniquenessStatement
import Langlands.Covering.KazhdanPatterson.KPWhittakerCuspidalPieceProof
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Semilocal Kirillov uniqueness for covered mirabolic groups -/

noncomputable section

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection inl range_inl_eq_ker_projection)
open HarmonicAnalysis (UnitaryAdditiveCharacter)

attribute [local instance] trivialCoefficientAction

universe u v

section Local

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (ε : rootsOfUnity n F →* ℂˣ) (ψ : UnitaryAdditiveCharacter F)
  {V : Type v} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ σ.Extension V)

private theorem exists_localWhittakerOrbitVector
    (hρ : letI := D.topology; IsSmooth ρ)
    (hε : ∀ a y, ρ (inl σ a) y = (ε a : ℂ) • y) (x : V) :
    ∃ y : V, (∀ ℓ ∈ kpWhittakerFunctionals σ D hn ψ ρ, ℓ y = ℓ x) ∧
      ∀ p : kpMirabolicPreimage σ, ∃ a : ℂ,
        ∀ ℓ ∈ kpWhittakerFunctionals σ D hn ψ ρ, ℓ (ρ p.val y) = a • ℓ x := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let H := kpMirabolicPreimage σ
  let C := kpMirabolicCover σ D hn
  let π := ρ.comp H.subtype
  have hπ : IsSmooth π := isSmooth_comp H.subtype continuous_subtype_val hρ
  have hscalar (g : H) (hg : C.proj g = 1) : ∃ a : ℂ, ∀ v, π g v = a • v := by
    have hker : g.val ∈ (projection σ).ker :=
      congrArg (fun p : GeneralLinear.mirabolic r F => p.val) hg
    rw [← range_inl_eq_ker_projection] at hker
    obtain ⟨z, hz⟩ := hker
    refine ⟨ε z, fun v => ?_⟩
    change ρ g.val v = (ε z : ℂ) • v
    rw [← hz, hε]
  obtain ⟨y, hy, htranslate⟩ := MirabolicRank.exists_whittakerOrbitVector ψ r C π hπ hscalar x
  refine ⟨y, fun ℓ hℓ => hy ℓ (kpMirabolicCover_isWhittakerForm σ D hn ψ ρ hℓ), ?_⟩
  intro p
  obtain ⟨a, ha⟩ := htranslate p
  exact ⟨a, fun ℓ hℓ => ha ℓ (kpMirabolicCover_isWhittakerForm σ D hn ψ ρ hℓ)⟩

end Local

section Semilocal

variable {ι : Type u} {F : ι → Type u} [∀ i, Field (F i)] {r n : ℕ}
  (σ : ∀ i, CentralTwoCocycle (GeneralLinear (r + 1) (F i)) (rootsOfUnity n (F i)))
  {V : Type v} [AddCommGroup V] [Module ℂ V] (ρ : ∀ i, Representation ℂ (σ i).Extension V)

private def mirabolicOperatorsOn (s : Finset ι) : Submonoid (Module.End ℂ V) :=
  Submonoid.closure (⋃ i ∈ s, Set.range fun p : kpMirabolicPreimage (σ i) => ρ i p.val)

variable (hc : ∀ i j, i ≠ j → ∀ (g : (σ i).Extension) (h : (σ j).Extension),
  ρ i g * ρ j h = ρ j h * ρ i g)

include hc in
private theorem commute_mirabolicOperatorsOn {i : ι} {s : Finset ι} (hi : i ∉ s)
    (g : (σ i).Extension) {a : Module.End ℂ V} (ha : a ∈ mirabolicOperatorsOn σ ρ s) :
    Commute (ρ i g) a := by
  unfold mirabolicOperatorsOn at ha
  induction ha using Submonoid.closure_induction with
  | mem a ha =>
    simp only [Set.mem_iUnion, Set.mem_range] at ha
    obtain ⟨j, hj, p, rfl⟩ := ha
    exact hc i j (fun h => hi (h ▸ hj)) g p.val
  | one => exact Commute.one_right _
  | mul _ _ _ _ ha hb => exact ha.mul_right hb

include hc in
private theorem mem_mirabolicOperatorsOn_insert [DecidableEq ι] {i : ι} {s : Finset ι}
    (hi : i ∉ s) {a : Module.End ℂ V} (ha : a ∈ mirabolicOperatorsOn σ ρ (insert i s)) :
    ∃ (b : Module.End ℂ V), b ∈ mirabolicOperatorsOn σ ρ s ∧
      ∃ p : kpMirabolicPreimage (σ i), a = b * ρ i p.val := by
  unfold mirabolicOperatorsOn at ha
  induction ha using Submonoid.closure_induction with
  | mem a ha =>
    simp only [Set.mem_iUnion, Set.mem_range] at ha
    obtain ⟨j, hj, p, rfl⟩ := ha
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ⟨1, one_mem _, p, (one_mul _).symm⟩
    · have hp : ρ j p.val ∈ mirabolicOperatorsOn σ ρ s :=
        Submonoid.subset_closure (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj, ⟨p, rfl⟩⟩⟩)
      exact ⟨ρ j p.val, hp, 1, by simp⟩
  | one => exact ⟨1, one_mem _, 1, by simp⟩
  | mul _ _ _ _ ha hb =>
    obtain ⟨b, hb', p, rfl⟩ := ha
    obtain ⟨c, hc', q, rfl⟩ := hb
    refine ⟨b * c, mul_mem hb' hc', p * q, ?_⟩
    have h := (commute_mirabolicOperatorsOn σ ρ hc hi p.val hc').eq
    calc
      (b * ρ i p.val) * (c * ρ i q.val) = b * (ρ i p.val * c) * ρ i q.val := by
        simp only [mul_assoc]
      _ = (b * c) * ρ i (p * q).val := by
        rw [h, Subgroup.coe_mul, map_mul]
        simp only [mul_assoc]

end Semilocal

/-- Semilocal Kirillov uniqueness for the Kazhdan–Patterson Whittaker character. -/
theorem kpSemilocalKirillovUniqueness : KPSemilocalKirillovUniquenessStatement.{u,v} := by
  classical
  intro ι _ F _ _ _ _ r n σ D hn ε ψ V _ _ ρ hρ hε hc ℓ μ hℓ hμ hvanish
  let := Fintype.ofFinite ι
  have hker : LinearMap.ker ℓ ≤ LinearMap.ker μ := by
    intro x hx
    have hx₀ : ℓ x = 0 := hx
    have hfinite (s : Finset ι) :
        ∃ y : V, μ y = μ x ∧ ∀ a ∈ mirabolicOperatorsOn σ ρ s, ℓ (a y) = 0 := by
      induction s using Finset.induction_on with
      | empty =>
        refine ⟨x, rfl, fun a ha => ?_⟩
        have ha' : a = 1 := by simpa [mirabolicOperatorsOn] using ha
        simpa only [ha', Module.End.one_apply] using hx₀
      | insert i s hi ih =>
        obtain ⟨z, hz, hzero⟩ := ih
        obtain ⟨y, hy, htranslate⟩ := exists_localWhittakerOrbitVector
          (σ i) (D i) (hn i) (ε i) (ψ i) (ρ i) (hρ i) (hε i) z
        refine ⟨y, (hy μ (hμ i)).trans hz, fun a ha => ?_⟩
        obtain ⟨b, hb, p, rfl⟩ := mem_mirabolicOperatorsOn_insert σ ρ hc hi ha
        have htest : ℓ.comp b ∈ kpWhittakerFunctionals (σ i) (D i) (hn i) (ψ i) (ρ i) := by
          apply (mem_kpWhittakerFunctionals _ _ _ _ _ _).mpr
          intro u v
          change ℓ (b (ρ i u.val v)) = (kpWhittakerCharacter (σ i) (D i) (hn i) (ψ i) u : ℂ) *
            ℓ (b v)
          rw [← Module.End.mul_apply, ← (commute_mirabolicOperatorsOn σ ρ hc hi u.val hb).eq,
            Module.End.mul_apply, (mem_kpWhittakerFunctionals _ _ _ _ _ _).mp (hℓ i)]
        obtain ⟨c, hvalue⟩ := htranslate p
        change (ℓ.comp b) (ρ i p.val y) = 0
        rw [hvalue _ htest]
        change c • ℓ (b z) = 0
        rw [hzero b hb, smul_zero]
    obtain ⟨y, hy, hzero⟩ := hfinite Finset.univ
    have hyker : y ∈ kpSemilocalMirabolicKernel σ ρ ℓ := by
      change ∀ a ∈ kpSemilocalMirabolicOperators σ ρ, ℓ (a y) = 0
      simpa only [mirabolicOperatorsOn, Finset.mem_univ, Set.iUnion_true,
        kpSemilocalMirabolicOperators] using hzero
    exact hy.symm.trans (hvanish y hyker)
  have hm : μ ∈ Submodule.span ℂ (Set.range (fun _ : Unit => ℓ)) :=
    mem_span_of_iInf_ker_le_ker (by simpa using hker)
  rw [Set.range_const, Submodule.mem_span_singleton] at hm
  obtain ⟨c, hc⟩ := hm
  exact ⟨c, hc.symm⟩

end Langlands.KazhdanPatterson
