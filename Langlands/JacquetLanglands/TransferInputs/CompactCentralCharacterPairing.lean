import Langlands.Representation.Finite.CharacterTheoryProof
import Langlands.Representation.MatrixCoefficient.ModuloCenter
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # Character pairing on a compact central quotient -/

noncomputable section

open MeasureTheory Set

namespace Langlands.JacquetLanglands

section ScaledFiniteOrder

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V]

/-- An operator with a positive power equal to a unitary scalar has reciprocal
eigenvalues equal to their conjugates. -/
private theorem character_inv_eq_star_of_pow (ρ : Representation ℂ G V) (g : G)
    {n : ℕ} (hn : n ≠ 0) {a : ℂ} (ha : ‖a‖ = 1) (hpow : ρ g ^ n = a • 1) :
    ρ.character g⁻¹ = star (ρ.character g) := by
  classical
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at ha
  have hss : Module.End.IsSemisimple (ρ g) := by
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (p := (Polynomial.X ^ n - Polynomial.C a : Polynomial ℂ))
    · exact (Polynomial.separable_X_pow_sub_C a (by exact_mod_cast hn) ha0).squarefree
    · simp [hpow, Algebra.algebraMap_eq_smul_one]
  let decomp := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (Module.End.eigenspaces_iSupIndep (ρ g)) hss.iSup_eigenspace_eq_top
  let I := (c : ℂ) × Fin (Module.finrank ℂ (Module.End.eigenspace (ρ g) c))
  let b : Module.Basis I ℂ V :=
    decomp.collectedBasis fun c => Module.finBasis ℂ (Module.End.eigenspace (ρ g) c)
  let : Fintype I := FiniteDimensional.fintypeBasisIndex b
  let c : I → ℂ := Sigma.fst
  have hv (i : I) : Module.End.HasEigenvector (ρ g) (c i) (b i) :=
    ⟨decomp.collectedBasis_mem _ i, b.ne_zero i⟩
  have hc (i : I) : c i ^ n = a := by
    have h := (hv i).pow_apply n
    rw [hpow, LinearMap.smul_apply, Module.End.one_apply] at h
    exact smul_left_injective ℂ (b.ne_zero i) h.symm
  have hnorm (i : I) : ‖c i‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hn).mp
    rw [← norm_pow, hc, ha, one_pow]
  have hInv (i : I) : ρ g⁻¹ (b i) = (c i)⁻¹ • b i := by
    have h := congrArg (ρ g⁻¹) (hv i).apply_eq_smul
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
      Module.End.one_apply, map_smul] at h
    have hc0 : c i ≠ 0 := by
      intro hzero
      simpa [hzero] using hnorm i
    calc
      ρ g⁻¹ (b i) = (c i)⁻¹ • (c i • ρ g⁻¹ (b i)) := by
        rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
      _ = (c i)⁻¹ • b i := congrArg ((c i)⁻¹ • ·) h.symm
  rw [Representation.character, Representation.character,
    FiniteCharacter.trace_eq_sum_of_eigenbasis b _ _ (fun i => (hv i).apply_eq_smul),
    FiniteCharacter.trace_eq_sum_of_eigenbasis b _ _ hInv, star_sum]
  exact Finset.sum_congr rfl fun i _ => Complex.inv_eq_conj (hnorm i)

end ScaledFiniteOrder

section FiniteQuotient

variable {G V W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

private theorem isOpen_representation_ker (ρ : Representation ℂ G V)
    (hρ : IsSmooth ρ) : IsOpen (ρ.ker : Set G) := by
  let b := Module.finBasis ℂ V
  choose K hK using fun i => hρ (b i)
  let H : Subgroup G := ⨅ i, (K i).toSubgroup
  have hH : IsOpen (H : Set G) := by
    rw [show (H : Set G) = ⋂ i, (K i : Set G) from Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun i => (K i).isOpen
  apply Subgroup.isOpen_mono _ hH
  intro g hg
  apply MonoidHom.mem_ker.mpr
  apply b.ext
  intro i
  exact (hK i) ⟨g, (Subgroup.mem_iInf.mp hg) i⟩

private theorem probability_integral_eq_average {Q : Type*} [Group Q] [Fintype Q]
    [MeasurableSpace Q] [MeasurableSingletonClass Q] [MeasurableMul Q]
    (μ : Measure Q) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (f : Q → ℂ) :
    (∫ x, f x ∂μ) = (Fintype.card Q : ℂ)⁻¹ * ∑ x, f x := by
  have hmass (x : Q) : μ.real {x} = μ.real {1} := by
    simp only [measureReal_def]
    have he : (x * ·) ⁻¹' ({x} : Set Q) = {1} := by
      ext y
      simp
    rw [← he, measure_preimage_mul]
  have htotal : (Fintype.card Q : ℝ) * μ.real {1} = 1 := by
    simpa only [hmass, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.coe_univ,
      probReal_univ] using (sum_measureReal_singleton (μ := μ) (Finset.univ : Finset Q))
  have hmass' (x : Q) : μ.real {x} = (Fintype.card Q : ℝ)⁻¹ := by
    rw [hmass]
    exact eq_inv_of_mul_eq_one_right htotal
  rw [integral_fintype (Integrable.of_finite (f := f))]
  simp only [hmass', Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
    Finset.mul_sum]

variable [CompactSpace (G ⧸ Subgroup.center G)] [MeasurableSpace (G ⧸ Subgroup.center G)]
  [BorelSpace (G ⧸ Subgroup.center G)]

/-- The product of two smooth characters with common unitary central character descends
to the compact quotient. Its Haar probability integral is the dimension of intertwiners. -/
theorem exists_compactCentralCharacterPairing
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    (hρ : IsSmooth ρ) (hσ : IsSmooth σ)
    (cρ : UnitaryCentralCharacter ρ) (cσ : UnitaryCentralCharacter σ)
    (hχ : cρ.character = cσ.character)
    (ν : Measure (G ⧸ Subgroup.center G)) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] :
    ∃ p : G ⧸ Subgroup.center G → ℂ,
      (∀ g : G, p (QuotientGroup.mk g) = star (ρ.character g) * σ.character g) ∧
      Integrable p ν ∧ (∫ q, p q ∂ν) = (Module.finrank ℂ (ρ.IntertwiningMap σ) : ℂ) := by
  let N := Subgroup.center G ⊔ (ρ.ker ⊓ σ.ker)
  have hN : IsOpen (N : Set G) :=
    Subgroup.isOpen_mono le_sup_right ((isOpen_representation_ker ρ hρ).inter
      (isOpen_representation_ker σ hσ))
  let Q := G ⧸ N
  let q : G →* Q := QuotientGroup.mk' N
  let proj : G ⧸ Subgroup.center G →* Q :=
    QuotientGroup.map (Subgroup.center G) N (MonoidHom.id G) le_sup_left
  have hproj : Continuous proj :=
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr QuotientGroup.continuous_mk
  have hsurj : Function.Surjective proj := by
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    exact ⟨QuotientGroup.mk g, rfl⟩
  let : CompactSpace Q := hsurj.compactSpace hproj
  let : DiscreteTopology Q := QuotientGroup.discreteTopology hN
  let : Finite Q := finite_of_compact_of_discrete
  let : Fintype Q := Fintype.ofFinite Q
  have hscalar (x : G) (hx : x ∈ N) :
      ∃ a : ℂ, ‖a‖ = 1 ∧ ρ x = a • 1 ∧ σ x = a • 1 := by
    obtain ⟨z, hz, k, hk, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hx
    refine ⟨(cρ.character ⟨z, hz⟩ : ℂ), cρ.norm_eq_one _, ?_, ?_⟩
    · rw [map_mul, MonoidHom.mem_ker.mp hk.1, mul_one]
      exact LinearMap.ext fun v => cρ.acts ⟨z, hz⟩ v
    · rw [map_mul, MonoidHom.mem_ker.mp hk.2, mul_one, hχ]
      exact LinearMap.ext fun v => cσ.acts ⟨z, hz⟩ v
  have hNker : N ≤ (Representation.linHom ρ σ).ker := by
    intro x hx
    obtain ⟨a, -, hρa, hσa⟩ := hscalar x hx
    refine MonoidHom.mem_ker.mpr (LinearMap.ext fun f => LinearMap.ext fun v => ?_)
    change σ x (f (ρ x⁻¹ v)) = f v
    have heq (w : V) : σ x (f w) = f (ρ x w) := by
      simp only [hρa, hσa, LinearMap.smul_apply, Module.End.one_apply, map_smul]
    rw [heq, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  let L : Representation ℂ Q (V →ₗ[ℂ] W) :=
    QuotientGroup.lift N (Representation.linHom ρ σ) hNker
  have hL (g : G) : L (q g) = Representation.linHom ρ σ g := rfl
  let p : G ⧸ Subgroup.center G → ℂ := fun x => L.character (proj x)
  have hp : ∀ g : G, p (QuotientGroup.mk g) = star (ρ.character g) * σ.character g := by
    intro g
    have hpow : g ^ Fintype.card Q ∈ N := by
      apply (QuotientGroup.eq_one_iff _).mp
      change q (g ^ Fintype.card Q) = 1
      rw [map_pow, pow_card_eq_one]
    obtain ⟨a, ha, hρa, -⟩ := hscalar _ hpow
    change L.character (q g) = _
    rw [Representation.character, hL, ← Representation.character, Representation.char_linHom,
      character_inv_eq_star_of_pow ρ g Fintype.card_ne_zero ha ((map_pow ρ g _).symm.trans hρa)]
  let : MeasurableSpace Q := borel Q
  let : BorelSpace Q := ⟨rfl⟩
  let μ := ν.map proj
  let : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  let : μ.IsMulLeftInvariant := isMulLeftInvariant_map proj.toMulHom hproj.measurable hsurj
  have hcontinuous : Continuous L.character := continuous_of_discreteTopology
  have hinv : L.invariants = (Representation.linHom ρ σ).invariants := by
    ext f
    simp only [Representation.mem_invariants]
    constructor
    · intro hf g
      exact hL g ▸ hf (q g)
    · intro hf x
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      exact (hL g).symm ▸ hf g
  refine ⟨p, hp, (hcontinuous.comp hproj).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _), ?_⟩
  rw [← integral_map hproj.measurable.aemeasurable hcontinuous.aestronglyMeasurable,
    probability_integral_eq_average μ]
  let : Invertible (Nat.card Q : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [← Nat.card_eq_fintype_card, Representation.card_inv_mul_sum_char_eq_finrank,
    hinv, (Representation.invariantsEquivIntertwiningMap ρ σ).finrank_eq]

end FiniteQuotient

end Langlands.JacquetLanglands
