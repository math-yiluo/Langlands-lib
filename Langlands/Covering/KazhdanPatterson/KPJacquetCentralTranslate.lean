import Langlands.Representation.Character.CompositionFactorCharacter
import Langlands.Representation.Smooth.Schur.Proof
import Langlands.BaseChange.EllipticCharacterCentralProduct

/-! # Removing a central translation from local character identities -/

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory JacquetLanglands HarmonicAnalysis

private theorem removeTranslate {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (P : Submodule ℂ V) (D : V →ₗ[ℂ] V) (hi : Function.Injective D) (v : V)
    (h : ∀ᶠ j : ℕ in atTop, (D ^ j) v ∈ P) : v ∈ P := by
  let S : Submodule ℂ V := ⨅ j : ℕ, P.comap (D ^ j)
  have mem (w : V) : w ∈ S ↔ ∀ j : ℕ, (D ^ j) w ∈ P := Submodule.mem_iInf _
  have hs : ∀ w ∈ S, D w ∈ S := by
    intro w hw
    apply (mem _).mpr
    intro j
    simpa only [pow_succ, Module.End.mul_apply] using (mem w).mp hw (j + 1)
  have hinj : Function.Injective (D.restrict hs) := by
    intro x y he
    exact Subtype.ext (hi (congrArg Subtype.val he))
  have hsurj := LinearMap.surjective_of_injective hinj
  have down (j : ℕ) (hj : (D ^ j) v ∈ S) : v ∈ S := by
    induction j with
    | zero => simpa using hj
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply] at hj
      obtain ⟨w, hw⟩ := hsurj ⟨_, hj⟩
      have he : w.val = (D ^ j) v := hi (congrArg Subtype.val hw)
      exact ih (he ▸ w.property)
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  have hv := down N ((mem _).mpr fun j => by
    simpa only [pow_add, Module.End.mul_apply] using hN (j + N) (Nat.le_add_left _ _))
  simpa using (mem v).mp hv 0

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

/-- A geometric formula on all sufficiently far central translates determines
an actual character value at the starting point. -/
theorem hasCharacterValue_of_central_tail (J : SmoothRep.{0, 0, 0} ℂ G)
    (hJ : J.IsAdmissible) (hfl : J.HasFiniteLength) (z g : G) (hz : z ∈ Subgroup.center G)
    (c : ℂˣ) (b : ℂ)
    (h : ∀ᶠ j : ℕ in atTop, HasCharacterValue J.representation hJ (z ^ j * g) ((c : ℂ) ^ j * b)) :
    HasCharacterValue J.representation hJ g b := by
  classical
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  obtain ⟨r, σ, hσ, hirr, -, hsum⟩ :=
    Character.exists_irreducible_subquotients_distribution_sum J hJ hfl
  choose χ hχ using fun i => (admissibleSchur_centralCharacter
    (σ i).representation (hσ i) (hirr i)).exists
  let u : Fin r → ℂˣ := fun i => χ i ⟨z, hz⟩
  intro μ _
  let Θ := fun i => Character.distribution μ (σ i).representation (hσ i)
  let V := (Fin r → ℂ) × ℂ
  let P : Submodule ℂ ((Fin r → ℂ) × ℂ) :=
    { carrier := {v | ∃ U : Set G, IsOpen U ∧ g ∈ U ∧ ∀ f : SchwartzBruhat G,
        Function.support f ⊆ U → (∑ i, v.1 i * Θ i f) = v.2 * ∫ x, f x ∂μ}
      zero_mem' := ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun _ _ => by simp⟩
      add_mem' := by
        rintro v w ⟨U, hU, hg, hf⟩ ⟨U', hU', hg', hf'⟩
        refine ⟨U ∩ U', hU.inter hU', ⟨hg, hg'⟩, fun f hs => ?_⟩
        simp only [Prod.fst_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, Prod.snd_add,
          hf f (hs.trans Set.inter_subset_left), hf' f (hs.trans Set.inter_subset_right)]
      smul_mem' := by
        rintro a v ⟨U, hU, hg, hf⟩
        refine ⟨U, hU, hg, fun f hs => ?_⟩
        simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, mul_assoc,
          ← Finset.mul_sum, hf f hs, Prod.smul_snd] }
  let D : V →ₗ[ℂ] V :=
    { toFun := fun v => (fun i => (u i : ℂ) * v.1 i, (c : ℂ) * v.2)
      map_add' := by intros; ext <;> simp [V, mul_add]
      map_smul' := by intros; ext <;> simp [V, mul_left_comm] }
  have hinj : Function.Injective D := by
    intro v w he
    apply Prod.ext
    · funext i
      exact mul_left_cancel₀ (u i).ne_zero (congrFun (congrArg Prod.fst he) i)
    · exact mul_left_cancel₀ c.ne_zero (congrArg Prod.snd he)
  have hp (j : ℕ) : (D ^ j) (1, b) = (fun i => (u i : ℂ) ^ j, (c : ℂ) ^ j * b) := by
    induction j with
    | zero => ext <;> simp
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply, ih]
      ext <;> simp [D, pow_succ', mul_assoc]
  have hv : (1, b) ∈ P := by
    apply removeTranslate P D hinj
    filter_upwards [h] with j hj
    rw [hp]
    obtain ⟨U, hU, hg, hf⟩ := hj μ
    refine ⟨(fun x => z ^ j * x) ⁻¹' U, hU.preimage (continuous_const.mul continuous_id),
      hg, fun f hs => ?_⟩
    let k := Hecke.TestFunction.leftTranslate (z ^ j) f
    have hk : Function.support (k : G → ℂ) ⊆ U := by
      intro x hx
      have hx' : z ^ j * ((z ^ j)⁻¹ * x) ∈ U := hs (show (z ^ j)⁻¹ * x ∈ Function.support
        (f : G → ℂ) from hx)
      simpa using hx'
    have he := hf k hk
    rw [hsum μ, LinearMap.sum_apply] at he
    have htr (i : Fin r) : Θ i k = (u i : ℂ) ^ j * Θ i f := by
      apply BaseChange.distribution_leftTranslate_of_scalar
      intro v
      have hact := (hχ i).2 ((⟨z, hz⟩ : Subgroup.center G) ^ j) v
      rw [map_pow (χ i)] at hact
      simpa [u] using hact
    change (∑ i, Θ i k) = _ at he
    simp_rw [htr] at he
    simpa only [k, Hecke.TestFunction.leftTranslate_apply, integral_mul_left_eq_self] using he
  obtain ⟨U, hU, hg, hf⟩ := hv
  refine ⟨U, hU, hg, fun f hs => ?_⟩
  rw [hsum μ, LinearMap.sum_apply]
  simpa only [Pi.one_apply, one_mul] using hf f hs

end Langlands.KazhdanPatterson
