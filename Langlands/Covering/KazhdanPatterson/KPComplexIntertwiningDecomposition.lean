import Langlands.Covering.KazhdanPatterson.KPComplexIntertwiningComposition

/-!
# The intertwining integral of a `U(r)`-finite flat family as a holomorphic combination of flat
families

Let `F` be a flat family for `k` (`IsKPComplexFlatFamily`) whose member `F 0` is `U(r)`-finite and
let `σ` be a permutation. Assuming the convergence and holomorphy statement
`KPComplexIntertwiningConvergenceStatement`, there are finitely many flat families `G i` for
`k ∘ σ⁻¹` and functions `c i` holomorphic on `kpComplexIntertwiningRegion σ` with
`I_σ (F s) = ∑ i, c i s • G i (s ∘ σ⁻¹)` for every `s` in that region
(`exists_kpComplexIntertwiningIntegral_decomposition`).

The proof. The right translates `R(κ) F 0`, `κ ∈ U(r)`, span a finite-dimensional space; choose
finitely many `κ'_φ` whose translates `φ = R(κ'_φ) F 0` span it and coefficients with
`R(κ) F 0 = ∑_φ a_φ(κ) φ`. Since a function of the principal series is determined by its values on
`U(r)`, `R(κ) (F s) = ∑_φ a_φ(κ) R(κ'_φ) (F s)` for every `s`, and the linearity of `I_σ` gives
`I_σ (F s) (κ) = ∑_φ a_φ(κ) I_σ (F s) (κ'_φ)` on the region of convergence. Hence the restrictions
`y s` of `I_σ (F s)` to `U(r)` lie in the finite-dimensional span of the functions `a_φ`; choose
parameters `s_b` whose restrictions `y s_b` form a basis of the span of all `y s`, extend the
coordinate functionals of this basis to linear forms `L_b`, and put `c_b s = L_b (y s)`, a linear
combination of the holomorphic functions `s ↦ I_σ (F s) (κ'_φ)`, and
`G_b = kpComplexFlatExtension (I_σ (F s_b))`. Both sides of the identity lie in the principal series
of `(k ∘ σ⁻¹, s ∘ σ⁻¹)` and agree on `U(r)`.
-/

noncomputable section

open MeasureTheory Filter Topology Set

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Archimedean

variable {r : ℕ}

/-- On its region of convergence, `I_σ` is linear on finite combinations of functions of the
principal series. -/
theorem kpComplexIntertwiningIntegral_sum (hA : KPComplexIntertwiningConvergenceStatement)
    {k : Fin r → ℤ} {σ : Equiv.Perm (Fin r)} {s : Fin r → ℂ}
    (hs : s ∈ kpComplexIntertwiningRegion σ) {ι : Type*} (t : Finset ι) (c : ι → ℂ)
    (f : ι → Langlands.GeneralLinear r ℂ → ℂ)
    (hf : ∀ i ∈ t, f i ∈ principalSeries ℂ r (kpComplexCharacterFamily k s)) :
    kpComplexIntertwiningIntegral σ (∑ i ∈ t, c i • f i) =
      ∑ i ∈ t, c i • kpComplexIntertwiningIntegral σ (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have := kpComplexIntertwiningIntegral_smul σ 0 (0 : Langlands.GeneralLinear r ℂ → ℂ)
    simpa using this
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa : f a ∈ principalSeries ℂ r (kpComplexCharacterFamily k s) :=
      hf a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, f i ∈ principalSeries ℂ r (kpComplexCharacterFamily k s) :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have h₁ : c a • f a ∈ principalSeries ℂ r (kpComplexCharacterFamily k s) :=
      Submodule.smul_mem _ _ hfa
    have h₂ : ∑ i ∈ t, c i • f i ∈ principalSeries ℂ r (kpComplexCharacterFamily k s) :=
      Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (hft i hi)
    funext g
    rw [kpComplexIntertwiningIntegral_add σ (((hA r k σ).1 s hs _ h₁).1 g)
      (((hA r k σ).1 s hs _ h₂).1 g), ih hft, kpComplexIntertwiningIntegral_smul]
    rfl

/-- **Decomposition.** For a flat family `F` for `k` whose member at `0` is `U(r)`-finite,
`I_σ (F s) = ∑ i, c i s • G i (s ∘ σ⁻¹)` on `kpComplexIntertwiningRegion σ`, with finitely many
flat families `G i` for `k ∘ σ⁻¹` and functions `c i` holomorphic on that region. -/
theorem exists_kpComplexIntertwiningIntegral_decomposition
    (hA : KPComplexIntertwiningConvergenceStatement) {k : Fin r → ℤ} (σ : Equiv.Perm (Fin r))
    {F : (Fin r → ℂ) → Langlands.GeneralLinear r ℂ → ℂ} (hF : IsKPComplexFlatFamily k F)
    (h0 : F 0 ∈ kFiniteFunctions (principalSeries ℂ r (kpComplexCharacterFamily k 0))
      (unitaryCompact ℂ r)) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → (Fin r → ℂ) → ℂ)
      (G : ι → (Fin r → ℂ) → Langlands.GeneralLinear r ℂ → ℂ),
      (∀ i, DifferentiableOn ℂ (c i) (kpComplexIntertwiningRegion σ)) ∧
      (∀ i, IsKPComplexFlatFamily (k ∘ σ.symm) (G i)) ∧
      ∀ s ∈ kpComplexIntertwiningRegion σ,
        kpComplexIntertwiningIntegral σ (F s) = ∑ i, c i s • G i (s ∘ σ.symm) := by
  classical
  -- Finitely many right translates of `F 0` span all of them.
  let R := Whittaker.rightTranslation ℂ (Langlands.GeneralLinear r ℂ)
  have hfin : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun κ : unitaryCompact ℂ r =>
      R (κ : Langlands.GeneralLinear r ℂ) (F 0))) :=
    (mem_kFiniteVectors_iff _ _ _).mp (Submodule.mem_inf.mp h0).2
  obtain ⟨T, hTsub, -, hTspan, -⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℂ
    (Set.range fun κ : unitaryCompact ℂ r => R (κ : Langlands.GeneralLinear r ℂ) (F 0))
  have hT : ∀ φ ∈ T, ∃ κ : unitaryCompact ℂ r, R (κ : Langlands.GeneralLinear r ℂ) (F 0) = φ :=
    fun φ hφ => hTsub hφ
  choose! κ' hκ' using hT
  have hcoef : ∀ κ : unitaryCompact ℂ r, ∃ a : (Langlands.GeneralLinear r ℂ → ℂ) → ℂ,
      ∑ φ ∈ T, a φ • φ = R (κ : Langlands.GeneralLinear r ℂ) (F 0) := by
    intro κ
    have hmem : R (κ : Langlands.GeneralLinear r ℂ) (F 0) ∈ Submodule.span ℂ (T : Set _) := by
      rw [hTspan]
      exact Submodule.subset_span ⟨κ, rfl⟩
    obtain ⟨a, -, ha⟩ := Submodule.mem_span_finset.mp hmem
    exact ⟨a, ha⟩
  choose a ha using hcoef
  -- The same relation holds in every member of the family.
  have htrans : ∀ (s : Fin r → ℂ) (κ : unitaryCompact ℂ r),
      R (κ : Langlands.GeneralLinear r ℂ) (F s) =
        ∑ φ ∈ T, a κ φ • R (κ' φ : Langlands.GeneralLinear r ℂ) (F s) := by
    intro s κ
    refine ComplexPrincipalSeriesExtension.eq_of_eqOn_unitary
      (rightTranslation_mem_principalSeries _ (hF.1 s) _)
      (Submodule.sum_mem _ fun φ _ => Submodule.smul_mem _ _
        (rightTranslation_mem_principalSeries _ (hF.1 s) _)) fun x hx => ?_
    have e₁ : R (κ : Langlands.GeneralLinear r ℂ) (F s) x =
        R (κ : Langlands.GeneralLinear r ℂ) (F 0) x :=
      hF.2 s 0 _ (mul_mem hx κ.2)
    have e₂ : ∀ φ ∈ T, R (κ' φ : Langlands.GeneralLinear r ℂ) (F s) x = φ x := by
      intro φ hφ
      rw [← congrFun (hκ' φ hφ) x]
      exact hF.2 s 0 _ (mul_mem hx (κ' φ).2)
    rw [e₁, ← ha κ, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun φ hφ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [e₂ φ hφ]
  -- Hence the values of `I_σ (F s)` on `U(r)` are combinations of its values at the `κ'_φ`.
  have hval : ∀ s ∈ kpComplexIntertwiningRegion σ, ∀ κ : unitaryCompact ℂ r,
      kpComplexIntertwiningIntegral σ (F s) κ =
        ∑ φ ∈ T, a κ φ * kpComplexIntertwiningIntegral σ (F s) (κ' φ) := by
    intro s hs κ
    have h₁ := kpComplexIntertwiningIntegral_rightTranslation σ (F s) κ 1
    rw [one_mul] at h₁
    rw [← h₁, htrans s κ, kpComplexIntertwiningIntegral_sum hA hs T _ _
      (fun φ _ => rightTranslation_mem_principalSeries _ (hF.1 s) _), Finset.sum_apply]
    refine Finset.sum_congr rfl fun φ _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, kpComplexIntertwiningIntegral_rightTranslation, one_mul]
  -- The restrictions to `U(r)` span a finite-dimensional space.
  let y : (Fin r → ℂ) → unitaryCompact ℂ r → ℂ :=
    fun s κ => kpComplexIntertwiningIntegral σ (F s) κ
  let α : (Langlands.GeneralLinear r ℂ → ℂ) → unitaryCompact ℂ r → ℂ := fun φ κ => a κ φ
  have hy : ∀ s ∈ kpComplexIntertwiningRegion σ,
      y s = ∑ φ ∈ T, kpComplexIntertwiningIntegral σ (F s) (κ' φ) • α φ := by
    intro s hs
    funext κ
    rw [Finset.sum_apply]
    simp only [y, α, Pi.smul_apply, smul_eq_mul]
    rw [hval s hs κ]
    exact Finset.sum_congr rfl fun φ _ => mul_comm _ _
  have hle : Submodule.span ℂ (y '' kpComplexIntertwiningRegion σ) ≤
      Submodule.span ℂ (α '' (T : Set (Langlands.GeneralLinear r ℂ → ℂ))) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨s, hs, rfl⟩
    rw [hy s hs]
    exact Submodule.sum_mem _ fun φ hφ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨φ, hφ, rfl⟩)
  have : FiniteDimensional ℂ (Submodule.span ℂ (α '' (T : Set (Langlands.GeneralLinear r ℂ → ℂ)))) :=
    FiniteDimensional.span_of_finite ℂ (T.finite_toSet.image α)
  have : FiniteDimensional ℂ (Submodule.span ℂ (y '' kpComplexIntertwiningRegion σ)) :=
    Submodule.finiteDimensional_of_le hle
  -- A basis of restrictions `y s_b`, and linear forms extending its coordinates.
  obtain ⟨B, hBsub, -, hBspan, hBli⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn ℂ (y '' kpComplexIntertwiningRegion σ)
  have hBpar : ∀ b ∈ B, ∃ s ∈ kpComplexIntertwiningRegion σ, y s = b := fun b hb => hBsub hb
  choose! sb hsb hsby using hBpar
  have hli : LinearIndependent ℂ (fun b : (B : Set (unitaryCompact ℂ r → ℂ)) =>
      (b : unitaryCompact ℂ r → ℂ)) := hBli
  let Bs := Module.Basis.span hli
  have hrange : Set.range (fun b : (B : Set (unitaryCompact ℂ r → ℂ)) =>
      (b : unitaryCompact ℂ r → ℂ)) = (B : Set (unitaryCompact ℂ r → ℂ)) :=
    Subtype.range_coe
  have hext : ∀ b : (B : Set (unitaryCompact ℂ r → ℂ)), ∃ L : (unitaryCompact ℂ r → ℂ) →ₗ[ℂ] ℂ,
      L.comp (Submodule.span ℂ (Set.range fun b : (B : Set (unitaryCompact ℂ r → ℂ)) =>
        (b : unitaryCompact ℂ r → ℂ))).subtype = Bs.coord b :=
    fun b => LinearMap.exists_extend _
  choose L hL using hext
  -- Every `y s` is the combination of the basis with coefficients `L b (y s)`.
  have hexp : ∀ s ∈ kpComplexIntertwiningRegion σ,
      y s = ∑ b : (B : Set (unitaryCompact ℂ r → ℂ)), L b (y s) • (b : unitaryCompact ℂ r → ℂ) := by
    intro s hs
    have hmem : y s ∈ Submodule.span ℂ (Set.range fun b : (B : Set (unitaryCompact ℂ r → ℂ)) =>
        (b : unitaryCompact ℂ r → ℂ)) := by
      rw [hrange, hBspan]
      exact Submodule.subset_span ⟨s, hs, rfl⟩
    have h := Bs.sum_repr ⟨y s, hmem⟩
    have h' := congrArg Subtype.val h
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h'
    conv_lhs => rw [← h']
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Module.Basis.span_apply]
    congr 1
    rw [← Module.Basis.coord_apply, ← hL b]
    rfl
  refine ⟨(B : Set (unitaryCompact ℂ r → ℂ)), inferInstance, fun b s => L b (y s),
    fun b => kpComplexFlatExtension (kpComplexIntertwiningIntegral σ (F (sb b))), ?_, ?_, ?_⟩
  · -- Holomorphy of the coefficients.
    intro b
    have hd : DifferentiableOn ℂ (fun s => ∑ φ ∈ T,
        kpComplexIntertwiningIntegral σ (F s) (κ' φ) * L b (α φ))
        (kpComplexIntertwiningRegion σ) :=
      DifferentiableOn.fun_sum fun φ _ =>
        ((hA r k σ).2 F hF (κ' φ)).mul_const _
    refine hd.congr fun s hs => ?_
    simp only
    rw [hy s hs, map_sum]
    exact Finset.sum_congr rfl fun φ _ => by rw [map_smul, smul_eq_mul]
  · -- The families `G b` are flat.
    intro b
    have hbB : (b : unitaryCompact ℂ r → ℂ) ∈ B := b.2
    exact isKPComplexFlatFamily_flatExtension (kpComplexIntertwiningIntegral_mem_kFinite hA
      (hsb _ hbB) (SimpleLineFamily.mem_kFinite hF h0 _))
  · -- The identity, checked on `U(r)`.
    intro s hs
    have hG : ∀ b : (B : Set (unitaryCompact ℂ r → ℂ)),
        kpComplexFlatExtension (kpComplexIntertwiningIntegral σ (F (sb b))) (s ∘ σ.symm) ∈
          principalSeries ℂ r (kpComplexCharacterFamily (k ∘ σ.symm) (s ∘ σ.symm)) := by
      intro b
      have hbB : (b : unitaryCompact ℂ r → ℂ) ∈ B := b.2
      exact (Submodule.mem_inf.mp (kpComplexFlatExtension_mem (kpComplexIntertwiningIntegral_mem_kFinite
        hA (hsb _ hbB) (SimpleLineFamily.mem_kFinite hF h0 _)) _)).1
    refine ComplexPrincipalSeriesExtension.eq_of_eqOn_unitary ((hA r k σ).1 s hs (F s) (hF.1 s)).2
      (Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (hG b)) fun x hx => ?_
    have hyx := congrFun (hexp s hs) ⟨x, hx⟩
    rw [Finset.sum_apply]
    change y s ⟨x, hx⟩ = _
    rw [hyx, Finset.sum_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hbB : (b : unitaryCompact ℂ r → ℂ) ∈ B := b.2
    simp only [Pi.smul_apply, smul_eq_mul]
    congr 1
    have e₁ := kpComplexFlatExtension_unitary (kpComplexIntertwiningIntegral σ (F (sb b)))
      (s ∘ σ.symm) (⟨(x : Matrix (Fin r) (Fin r) ℂ), hx⟩ : Matrix.unitaryGroup (Fin r) ℂ)
    rw [← eq_toUnits_of_mem_unitaryCompact hx] at e₁
    rw [e₁]
    exact (congrFun (hsby _ hbB) ⟨x, hx⟩).symm

end Langlands.KazhdanPatterson
