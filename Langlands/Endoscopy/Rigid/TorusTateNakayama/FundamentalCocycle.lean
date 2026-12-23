import Langlands.Endoscopy.Rigid.TorusTateNakayama.FundamentalClass
import Langlands.Endoscopy.Rigid.LevelArchimedean
import Langlands.GaloisCohomology.Local.FiniteInvariantProof

/-! # Fundamental cocycles exist at every level -/

noncomputable section

universe u

open CategoryTheory IntermediateField

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Rigid

open GaloisCohomology ClassFieldTheory.Local ProfiniteCohomology Langlands.BrauerComparison
open ArchimedeanGalois

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]

/-- The `2`-cochain of `Γ_{E/F}` with values in `Kˣ` given by a `2`-cocycle `a` of `Gal(E/F)`
with values in `Eˣ`, read through `Γ_{E/F} ≃ Gal(E/F)` and the inclusion `E ⊆ K`. -/
def Level.liftCochain (i : Level F K)
    (a : groupCohomology.cocycles₂ (unitsRepresentation F i.field)) (x y : i.Quot) : Kˣ :=
  Additive.toMul (unitInclusion i.field K (a (i.quotEquiv x, i.quotEquiv y)))

/-- The values of `Level.liftCochain` lie in `E`, so they are fixed by `Gal(K/E)`. -/
theorem Level.liftCochain_fixed (i : Level F K)
    (a : groupCohomology.cocycles₂ (unitsRepresentation F i.field)) (σ : K ≃ₐ[F] K)
    (hσ : σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K))) (x y : i.Quot) :
    Units.map (σ : K →* K) (i.liftCochain a x y) = i.liftCochain a x y := by
  apply Units.ext
  exact (mem_fixedField_iff _ _).mp
    ((Additive.toMul (a (i.quotEquiv x, i.quotEquiv y)) : i.fieldˣ) : i.field).2 σ hσ

omit [IsSepClosure F K] in
/-- A function on `Γ_{E/F}²`, read on `Γ × Γ`, is locally constant: `Γ_{E/F}` is discrete. -/
theorem Level.isLocallyConstant_quot (i : Level F K) {A : Type*} (f : i.Quot → i.Quot → A) :
    IsLocallyConstant (fun p : (K ≃ₐ[F] K) × (K ≃ₐ[F] K) => f (p.1 : i.Quot) (p.2 : i.Quot)) := by
  have hc : Continuous fun p : (K ≃ₐ[F] K) × (K ≃ₐ[F] K) => ((p.1 : i.Quot), (p.2 : i.Quot)) :=
    (QuotientGroup.continuous_mk.comp continuous_fst).prodMk
      (QuotientGroup.continuous_mk.comp continuous_snd)
  exact (IsLocallyConstant.of_discrete (fun q : i.Quot × i.Quot => f q.1 q.2)).comp_continuous hc

/-- `σ` acts on a value of `Level.liftCochain` through its restriction to `E`. -/
theorem Level.liftCochain_smul (i : Level F K)
    (a : groupCohomology.cocycles₂ (unitsRepresentation F i.field)) (σ τ ρ : K ≃ₐ[F] K) :
    σ • i.liftCochain a τ ρ = Additive.toMul (unitInclusion i.field K
      ((unitsRepresentation F i.field).ρ (AlgEquiv.restrictNormalHom i.field σ)
        (a (AlgEquiv.restrictNormalHom i.field τ, AlgEquiv.restrictNormalHom i.field ρ)))) := by
  apply Units.ext
  exact (AlgEquiv.restrictNormal_commutes σ i.field _).symm

/-- Read on `Γ`, `Level.liftCochain` is a locally constant `2`-cocycle. -/
theorem Level.isTwoCocycle_liftCochain (i : Level F K)
    (a : groupCohomology.cocycles₂ (unitsRepresentation F i.field)) :
    IsTwoCocycle (fun σ τ : K ≃ₐ[F] K => i.liftCochain a σ τ) := by
  refine ⟨i.isLocallyConstant_quot (i.liftCochain a), fun σ τ ρ => ?_⟩
  have key := (groupCohomology.mem_cocycles₂_iff (a : _ → _)).mp a.2
    (AlgEquiv.restrictNormalHom i.field σ) (AlgEquiv.restrictNormalHom i.field τ)
    (AlgEquiv.restrictNormalHom i.field ρ)
  rw [← map_mul, ← map_mul] at key
  have h := congrArg (fun x => Additive.toMul (unitInclusion i.field K x)) key
  simp only [map_add, toMul_add] at h
  rw [i.liftCochain_smul]
  exact h.symm.trans (mul_comm _ _)

/-- Read on `Γ`, `Level.liftCochain a` represents the inflation of the class of `a`; so it has
invariant `1/[E : F]` when that inflation does. -/
theorem Level.hasInvariant_liftCochain (inv : cohomology (unitsModule F K) 2 → RationalModIntegers)
    (i : Level F K) (a : groupCohomology.cocycles₂ (unitsRepresentation F i.field))
    (ha : inv ((unitsModuleContinuousEquiv F K 2).symm (relativeToContinuous F i.field K 2
      (groupCohomology.H2π (unitsRepresentation F i.field) a))) =
      rationalClass (1 / (Module.finrank F i.field : ℚ))) :
    HasInvariant inv (fun σ τ => i.liftCochain a σ τ)
      (rationalClass (1 / ((i.subgroup : Subgroup (K ≃ₐ[F] K)).index : ℚ))) := by
  obtain ⟨w, hw, hwv⟩ := exists_cocycle_relativeToContinuous_H2π F i.field K a
  have hidx : ((i.subgroup : Subgroup (K ≃ₐ[F] K)).index : ℚ) = (Module.finrank F i.field : ℚ) := by
    have h := IntermediateField.finrank_eq_fixingSubgroup_index K i.field
    rw [Level.fixingSubgroup_field] at h
    exact_mod_cast h.symm
  refine ⟨w, funext fun v => hwv v, ?_⟩
  rw [hw, hidx]
  exact ha

/-- A `2`-cocycle of `Gal(E/F)` with values in `Eˣ` whose inflation has invariant `1/[E : F]`
gives a fundamental cocycle of the level. -/
theorem Level.isFundamentalCocycle_liftCochain
    (inv : cohomology (unitsModule F K) 2 → RationalModIntegers)
    (i : Level F K) (a : groupCohomology.cocycles₂ (unitsRepresentation F i.field))
    (ha : inv ((unitsModuleContinuousEquiv F K 2).symm (relativeToContinuous F i.field K 2
      (groupCohomology.H2π (unitsRepresentation F i.field) a))) =
      rationalClass (1 / (Module.finrank F i.field : ℚ))) :
    IsFundamentalCocycle inv i (i.liftCochain a) :=
  ⟨fun σ hσ x y => i.liftCochain_fixed a σ hσ x y, i.isTwoCocycle_liftCochain a,
    i.hasInvariant_liftCochain inv a ha⟩

section Nonarchimedean

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Over a nonarchimedean local field every level has a fundamental cocycle: lift a cocycle
representing the fundamental class of `E/F`. -/
theorem Level.exists_isFundamentalCocycle_invariant (i : Level F K) :
    ∃ c, IsFundamentalCocycle (GaloisCohomology.Local.invariant F K) i c := by
  obtain ⟨x, hx, -⟩ := GaloisCohomology.Local.existsUnique_finiteFundamentalClass F i.field K
  obtain ⟨a, rfl⟩ : ∃ a, groupCohomology.H2π (unitsRepresentation F i.field) a = x :=
    groupCohomology.H2_induction_on x fun a => ⟨a, rfl⟩
  exact ⟨i.liftCochain a, i.isFundamentalCocycle_liftCochain _ a hx⟩

end Nonarchimedean

/-- Over `F ≅ ℝ` or `F ≅ ℂ`, every level has a fundamental cocycle for a local invariant whose
nonzero values are `1/2`: the constant cocycle `1` when `Γ_{E/F}` is trivial, and otherwise the
cocycle of `Γ_{E/F} = Gal(ℂ/ℝ)` with value `-1` at `(c, c)` and `1` elsewhere. -/
theorem Level.exists_isFundamentalCocycle_of_archimedean
    (hF : Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))
    {inv : cohomology (unitsModule F K) 2 → RationalModIntegers} (hinv : IsLocalInvariant F K inv)
    (hhalf : ∀ y, y ≠ 0 → inv y = rationalClass (1 / 2)) (i : Level F K) :
    ∃ c, IsFundamentalCocycle inv i c := by
  classical
  have : DiscreteTopology (K ≃ₐ[F] K) := discreteTopology_of_archimedean hF
  by_cases htop : ∀ σ : K ≃ₐ[F] K, σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K))
  · have hN : (i.subgroup : Subgroup (K ≃ₐ[F] K)) = ⊤ := eq_top_iff.mpr fun σ _ => htop σ
    have hidx : (i.subgroup : Subgroup (K ≃ₐ[F] K)).index = 1 := by
      rw [hN, Subgroup.index_top]
    have h1 : rationalClass (1 / ((1 : ℕ) : ℚ)) = 0 := by
      rw [Nat.cast_one, div_one]
      exact (ClassFieldTheory.Global.FundamentalClass.rationalClass_eq_zero_iff _).mpr ⟨1, by simp⟩
    refine ⟨fun _ _ => 1, fun σ _ _ _ => map_one _,
      ⟨IsLocallyConstant.const 1, fun _ _ _ => by simp⟩, ?_⟩
    rw [hidx, h1]
    exact hasInvariant_one hinv
  · simp only [not_forall] at htop
    obtain ⟨σ, hσ⟩ := htop
    rcases hF with hF | hF
    swap
    · obtain ⟨e⟩ := hF
      exact absurd (by rw [eq_one_of_complex e σ]; exact one_mem _) hσ
    obtain ⟨e⟩ := hF
    have hσc : σ = conj e :=
      (eq_one_or_eq_conj e σ).resolve_left (by rintro rfl; exact hσ (one_mem _))
    rw [hσc] at hσ
    have hmem : ∀ τ : K ≃ₐ[F] K, τ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)) ↔ τ = 1 := by
      intro τ
      refine ⟨fun hτ => (eq_one_or_eq_conj e τ).resolve_right ?_, fun hτ => hτ ▸ one_mem _⟩
      rintro rfl
      exact hσ hτ
    have hbot : (i.subgroup : Subgroup (K ≃ₐ[F] K)) = ⊥ :=
      eq_bot_iff.mpr fun τ hτ => (hmem τ).mp hτ
    have hmk : ∀ τ : K ≃ₐ[F] K,
        (τ : i.Quot) = (QuotientGroup.mk (conj (K := K) e) : i.Quot) ↔ τ = conj e := by
      intro τ
      rw [QuotientGroup.eq, hmem]
      exact inv_mul_eq_one
    have hneg : conj (K := K) e • (-1 : Kˣ) = -1 := by
      rw [conj_smul_units_of_pow_eq_one e two_pos (neg_one_sq)]
      exact inv_neg_one
    have hc2 : IsTwoCocycle (orderTwoCocycle (conj (K := K) e) (-1 : Kˣ)) :=
      isTwoCocycle_orderTwoCocycle (eq_one_or_eq_conj e) (conj_ne_one e) (conj_mul_self e) hneg
    let c : i.Quot → i.Quot → Kˣ := orderTwoCocycle (QuotientGroup.mk (conj (K := K) e) : i.Quot) (-1)
    have hcf : (fun σ τ : K ≃ₐ[F] K => c σ τ) = orderTwoCocycle (conj (K := K) e) (-1 : Kˣ) := by
      funext τ ρ
      simp only [c, orderTwoCocycle]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd ((and_congr (hmk τ) (hmk ρ)).mp h1) h2
      · exact absurd ((and_congr (hmk τ) (hmk ρ)).mpr h2) h1
      · rfl
    refine ⟨c, fun τ hτ _ _ => ?_, hcf ▸ hc2, ?_⟩
    · obtain rfl := (hmem τ).mp hτ
      exact Units.ext rfl
    · rw [hcf, hbot, Subgroup.index_bot, card_eq_two_of_real e, hasInvariant_iff inv hc2,
        Nat.cast_ofNat]
      exact hhalf _ fun h0 => not_isTwoCoboundary_of_orderTwoValue_eq_neg_one e hc2
        (orderTwoValue_orderTwoCocycle (conj_ne_one e) _) ((isTwoCoboundary_iff _ hc2).2 h0)

/-- **Fundamental cocycles exist.** For a local invariant `inv` (Kaletha §4.3), every level
`(E/F, n)` has a fundamental cocycle: a `2`-cocycle of `Γ_{E/F}` with values in `Eˣ ⊆ Kˣ` whose
class has invariant `1/[E : F]`. -/
theorem exists_isFundamentalCocycle
    {inv : cohomology (unitsModule F K) 2 → RationalModIntegers} (hinv : IsLocalInvariant F K inv)
    (i : Level F K) : ∃ c, IsFundamentalCocycle inv i c := by
  cases hinv with
  | nonarchimedean v t hF h0 =>
    let _ := v
    let _ := t
    have _ := hF
    exact i.exists_isFundamentalCocycle_invariant
  | archimedean hF =>
    exact i.exists_isFundamentalCocycle_of_archimedean hF (IsLocalInvariant.archimedean hF)
      fun y hy => by simp [hy]

end Langlands.Endoscopy.Rigid
