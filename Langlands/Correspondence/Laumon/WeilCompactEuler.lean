import Langlands.MathlibBase
import WeilConjectures.WeilSheaf.CohomologySequence
import WeilConjectures.WeilSheaf.CohomologyShift
import WeilConjectures.WeilSheaf.CohomologyNonneg
import WeilConjectures.WeilSheaf.Finiteness
import WeilConjectures.WeilSheaf.VerdierDualFinite
import WeilConjectures.WeilSheaf.HomologySequence

/-!
# The compact-support Euler characteristic of a Weil complex

For a Weil complex `K` on a separated `k₀`-scheme `X` of finite type over a finite field `k₀`, this
file defines `χ_c(X_k̄, K) = Σ_n (-1)ⁿ dim H^n_c(X_k̄, K)`
(`AlgebraicGeometry.WeilComplex.compactEulerCharacteristic`) and proves:

* `AlgebraicGeometry.WeilComplex.compactEulerCharacteristic_of_distTriang`: additivity along a
  distinguished triangle `K₁ → K₂ → K₃ → K₁[1]`, `χ_c(K₂) = χ_c(K₁) + χ_c(K₃)`, from the long
  exact sequence of compactly supported cohomology and the alternating sum of dimensions along a
  bounded long exact sequence (`finsum_negOnePow_finrank_of_exact`);
* `AlgebraicGeometry.WeilComplex.compactEulerCharacteristic_shift`: `χ_c(K[a]) = (-1)^a χ_c(K)`;
* `AlgebraicGeometry.WeilComplex.compactEulerCharacteristic_eq_finsum_homologySheaf`: the
  dévissage `χ_c(K) = Σ_i (-1)^i χ_c(𝓗^i K)`, along the truncation triangles of the canonical
  t-structure on Weil complexes.

The Euler characteristic is defined as the alternating sum of the dimensions of the compactly
supported cohomology groups; the expansion along the cohomology sheaves is the dévissage theorem
`compactEulerCharacteristic_eq_finsum_homologySheaf` proved here. Additivity is the additivity of
the left side of the Euler–Poincaré formula used in Raynaud, Séminaire Bourbaki 286 (1965), §4,
printed p. 136.
-/

noncomputable section

universe u

open CategoryTheory Limits Pretriangulated

-- Weil complexes are defined with the derived category of `HasDerivedCategory.ofIsGrothendieckAbelian`.
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

section LinearAlgebra

variable {K : Type*} [Field K] {V₁ V₂ V₃ : ℤ → Type*}
  [∀ n, AddCommGroup (V₁ n)] [∀ n, Module K (V₁ n)] [∀ n, FiniteDimensional K (V₁ n)]
  [∀ n, AddCommGroup (V₂ n)] [∀ n, Module K (V₂ n)] [∀ n, FiniteDimensional K (V₂ n)]
  [∀ n, AddCommGroup (V₃ n)] [∀ n, Module K (V₃ n)] [∀ n, FiniteDimensional K (V₃ n)]

/-- **Alternating dimensions along a long exact sequence.** For a long exact sequence
`⋯ → V₁ⁿ → V₂ⁿ → V₃ⁿ → V₁ⁿ⁺¹ → ⋯` of finite-dimensional vector spaces, only finitely many of
which are nonzero, `Σ_n (-1)ⁿ dim V₂ⁿ = Σ_n (-1)ⁿ dim V₁ⁿ + Σ_n (-1)ⁿ dim V₃ⁿ`. -/
theorem finsum_negOnePow_finrank_of_exact
    (f : ∀ n, V₁ n →ₗ[K] V₂ n) (g : ∀ n, V₂ n →ₗ[K] V₃ n) (d : ∀ n, V₃ n →ₗ[K] V₁ (n + 1))
    (hfg : ∀ n, Function.Exact (f n) (g n)) (hgd : ∀ n, Function.Exact (g n) (d n))
    (hdf : ∀ n, Function.Exact (d n) (f (n + 1)))
    (h₂ : (Function.support fun n ↦ Module.finrank K (V₂ n)).Finite)
    (h₃ : (Function.support fun n ↦ Module.finrank K (V₃ n)).Finite) :
    ∑ᶠ n : ℤ, (n.negOnePow : ℤ) * (Module.finrank K (V₂ n) : ℤ) =
      ∑ᶠ n : ℤ, (n.negOnePow : ℤ) * (Module.finrank K (V₁ n) : ℤ) +
        ∑ᶠ n : ℤ, (n.negOnePow : ℤ) * (Module.finrank K (V₃ n) : ℤ) := by
  set r₁ : ℤ → ℤ := fun n ↦ Module.finrank K (LinearMap.range (f n)) with hr₁
  set r₂ : ℤ → ℤ := fun n ↦ Module.finrank K (LinearMap.range (g n)) with hr₂
  set r₃ : ℤ → ℤ := fun n ↦ Module.finrank K (LinearMap.range (d n)) with hr₃
  have e₂ : ∀ n, (Module.finrank K (V₂ n) : ℤ) = r₁ n + r₂ n := fun n ↦ by
    have := LinearMap.finrank_range_add_finrank_ker (g n)
    rw [(hfg n).linearMap_ker_eq] at this
    simp only [hr₁, hr₂]
    omega
  have e₃ : ∀ n, (Module.finrank K (V₃ n) : ℤ) = r₂ n + r₃ n := fun n ↦ by
    have := LinearMap.finrank_range_add_finrank_ker (d n)
    rw [(hgd n).linearMap_ker_eq] at this
    simp only [hr₂, hr₃]
    omega
  have e₁ : ∀ n, (Module.finrank K (V₁ (n + 1)) : ℤ) = r₃ n + r₁ (n + 1) := fun n ↦ by
    have := LinearMap.finrank_range_add_finrank_ker (f (n + 1))
    rw [(hdf n).linearMap_ker_eq] at this
    simp only [hr₁, hr₃]
    omega
  have p₁ : ∀ n, 0 ≤ r₁ n := fun n ↦ Int.natCast_nonneg _
  have p₂ : ∀ n, 0 ≤ r₂ n := fun n ↦ Int.natCast_nonneg _
  have p₃ : ∀ n, 0 ≤ r₃ n := fun n ↦ Int.natCast_nonneg _
  -- the supports of the ranks are finite
  have s₁ : (Function.support r₁).Finite := h₂.subset fun n hn h ↦ hn (by
    have h' : Module.finrank K (V₂ n) = 0 := h
    have := e₂ n; rw [h'] at this; have := p₁ n; have := p₂ n; push_cast at *; omega)
  have s₂ : (Function.support r₂).Finite := h₂.subset fun n hn h ↦ hn (by
    have h' : Module.finrank K (V₂ n) = 0 := h
    have := e₂ n; rw [h'] at this; have := p₁ n; have := p₂ n; push_cast at *; omega)
  have s₃ : (Function.support r₃).Finite := h₃.subset fun n hn h ↦ hn (by
    have h' : Module.finrank K (V₃ n) = 0 := h
    have := e₃ n; rw [h'] at this; have := p₂ n; have := p₃ n; push_cast at *; omega)
  have s₁' : (Function.support fun n ↦ r₁ (n + 1)).Finite :=
    (s₁.preimage (Set.injOn_of_injective (add_left_injective (1 : ℤ)))).subset fun _ h ↦ h
  have sm : ∀ {φ : ℤ → ℤ}, (Function.support φ).Finite →
      (Function.support fun n : ℤ ↦ (n.negOnePow : ℤ) * φ n).Finite :=
    fun hφ ↦ hφ.subset fun _ h ↦ right_ne_zero_of_mul h
  have shift : ∀ φ : ℤ → ℤ, ∑ᶠ n : ℤ, φ (n + 1) = ∑ᶠ n : ℤ, φ n :=
    fun φ ↦ finsum_comp_equiv (Equiv.addRight (1 : ℤ))
  have E₂ : ∑ᶠ n : ℤ, (n.negOnePow : ℤ) * (Module.finrank K (V₂ n) : ℤ) =
      ∑ᶠ n : ℤ, (n.negOnePow : ℤ) * r₁ n + ∑ᶠ n : ℤ, (n.negOnePow : ℤ) * r₂ n := by
    rw [← finsum_add_distrib (sm s₁) (sm s₂)]
    exact finsum_congr fun n ↦ by rw [e₂, mul_add]
  have E₃ : ∑ᶠ n : ℤ, (n.negOnePow : ℤ) * (Module.finrank K (V₃ n) : ℤ) =
      ∑ᶠ n : ℤ, (n.negOnePow : ℤ) * r₂ n + ∑ᶠ n : ℤ, (n.negOnePow : ℤ) * r₃ n := by
    rw [← finsum_add_distrib (sm s₂) (sm s₃)]
    exact finsum_congr fun n ↦ by rw [e₃, mul_add]
  have E₁ : ∑ᶠ n : ℤ, (n.negOnePow : ℤ) * (Module.finrank K (V₁ n) : ℤ) =
      ∑ᶠ n : ℤ, (n.negOnePow : ℤ) * r₁ n - ∑ᶠ n : ℤ, (n.negOnePow : ℤ) * r₃ n := by
    rw [← shift (fun n ↦ (n.negOnePow : ℤ) * (Module.finrank K (V₁ n) : ℤ)),
      ← shift (fun n ↦ (n.negOnePow : ℤ) * r₁ n), sub_eq_add_neg, ← finsum_neg_distrib,
      ← finsum_add_distrib ((sm s₁').subset fun n h ↦ by
        simp only [Function.mem_support, ne_eq, Int.negOnePow_succ, Units.val_neg,
          neg_mul, neg_eq_zero] at h ⊢
        exact h) ((sm s₃).subset fun _ h ↦ neg_ne_zero.mp h)]
    refine finsum_congr fun n ↦ ?_
    simp only
    rw [e₁, Int.negOnePow_succ, Units.val_neg]
    ring
  rw [E₁, E₂, E₃]
  ring

end LinearAlgebra

namespace AlgebraicGeometry

namespace WeilComplex

section SpecEuler

variable {k₀ : Type u} [Field k₀] [Finite k₀] {l : ℕ} [Fact l.Prime] [Fact (ringChar k₀ ≠ l)]

/-- The **Euler characteristic** `Σ_n (-1)ⁿ dim Hⁿ(Spec k̄, M)` of a Weil complex `M` on
`Spec k₀`. -/
def cohomologyEulerCharacteristic (M : WeilComplex k₀ l (Spec (CommRingCat.of k₀))) : ℤ :=
  ∑ᶠ n : ℤ, (n.negOnePow : ℤ) *
    (Module.finrank (PadicAlgCl l) (M.cohomologyFrobeniusModule n).carrier : ℤ)

/-- Only finitely many cohomology groups of a Weil complex on `Spec k₀` are nonzero. -/
theorem finite_support_finrank_cohomologyFrobeniusModule
    (M : WeilComplex k₀ l (Spec (CommRingCat.of k₀))) :
    (Function.support fun n : ℤ ↦
      Module.finrank (PadicAlgCl l) (M.cohomologyFrobeniusModule n).carrier).Finite := by
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, -⟩ := M.property
  refine (Set.finite_Icc a b).subset fun n hn ↦ ?_
  by_contra hab
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hab
  have hz : IsZero ((homologySheaf n).obj M) :=
    IsZero.of_full_of_faithful_of_isZero (WeilSheaf.objectProperty k₀ l _).ι _
      (hab.elim (fun h ↦ _root_.DerivedCategory.isZero_of_isGE M.obj a n h)
        (fun h ↦ _root_.DerivedCategory.isZero_of_isLE M.obj b n h))
  have : Subsingleton (M.cohomologyFrobeniusModule n).carrier :=
    WeilSheaf.subsingleton_globalSections_of_isZero hz
  exact hn Module.finrank_zero_of_subsingleton

/-- **Additivity of the Euler characteristic on `Spec k₀`.** For a distinguished triangle
`M₁ → M₂ → M₃ → M₁[1]` of Weil complexes on `Spec k₀`, `χ(M₂) = χ(M₁) + χ(M₃)`. -/
theorem cohomologyEulerCharacteristic_of_distTriang
    (T : Triangle (WeilComplex k₀ l (Spec (CommRingCat.of k₀)))) (hT : T ∈ distTriang _) :
    T.obj₂.cohomologyEulerCharacteristic =
      T.obj₁.cohomologyEulerCharacteristic + T.obj₃.cohomologyEulerCharacteristic :=
  finsum_negOnePow_finrank_of_exact
    (V₁ := fun n ↦ (T.obj₁.cohomologyFrobeniusModule n).carrier)
    (V₂ := fun n ↦ (T.obj₂.cohomologyFrobeniusModule n).carrier)
    (V₃ := fun n ↦ (T.obj₃.cohomologyFrobeniusModule n).carrier)
    (fun n ↦ cohomologyMap T.mor₁ n)
    (fun n ↦ cohomologyMap T.mor₂ n)
    (fun n ↦ cohomologyδ T n (n + 1) rfl)
    (fun n ↦ exact_cohomologyMap T n hT)
    (fun n ↦ exact_cohomologyδ_left T n (n + 1) rfl hT)
    (fun n ↦ exact_cohomologyδ_right T n (n + 1) rfl hT)
    (finite_support_finrank_cohomologyFrobeniusModule T.obj₂)
    (finite_support_finrank_cohomologyFrobeniusModule T.obj₃)

end SpecEuler

end WeilComplex

variable {k₀ : Type u} [Field k₀] [Finite k₀] {l : ℕ} [Fact l.Prime] [Fact (ringChar k₀ ≠ l)]
  {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k₀))]
  [IsSeparated (X ↘ Spec (CommRingCat.of k₀))]
  [LocallyOfFiniteType (X ↘ Spec (CommRingCat.of k₀))]
  [QuasiCompact (X ↘ Spec (CommRingCat.of k₀))]

namespace WeilComplex

/-- The **compact-support Euler characteristic** `χ_c(X_k̄, K) = Σ_n (-1)ⁿ dim H^n_c(X_k̄, K)` of a
Weil complex on a separated `k₀`-scheme of finite type. -/
def compactEulerCharacteristic (K : WeilComplex k₀ l X) : ℤ :=
  ∑ᶠ n : ℤ, (n.negOnePow : ℤ) *
    (Module.finrank (PadicAlgCl l) (K.compactlySupportedCohomology n).carrier : ℤ)

/-- The compact-support Euler characteristic of `K` is the Euler characteristic of `Ra_! K` on
`Spec k₀`. -/
theorem compactEulerCharacteristic_eq_cohomologyEulerCharacteristic (K : WeilComplex k₀ l X) :
    K.compactEulerCharacteristic =
      ((derivedLowerShriek k₀ l (X ↘ Spec (CommRingCat.of k₀))).obj K).cohomologyEulerCharacteristic :=
  rfl

/-- Only finitely many compactly supported cohomology groups of a Weil complex are nonzero. -/
theorem finite_support_finrank_compactlySupportedCohomology (K : WeilComplex k₀ l X) :
    (Function.support fun n : ℤ ↦
      Module.finrank (PadicAlgCl l) (K.compactlySupportedCohomology n).carrier).Finite := by
  obtain ⟨a, b, h⟩ := exists_subsingleton_compactlySupportedCohomology K
  refine (Set.finite_Icc a b).subset fun n hn ↦ ?_
  by_contra hab
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hab
  have := h n hab
  exact hn Module.finrank_zero_of_subsingleton

/-- Isomorphic Weil complexes have the same compact-support Euler characteristic. -/
theorem compactEulerCharacteristic_congr {K L : WeilComplex k₀ l X} (e : K ≅ L) :
    K.compactEulerCharacteristic = L.compactEulerCharacteristic :=
  finsum_congr fun n ↦ by
    rw [(compactlySupportedCohomologyEquivOfIso e n).toLinearEquiv.finrank_eq]

/-- A zero Weil complex has compact-support Euler characteristic zero. -/
theorem compactEulerCharacteristic_eq_zero_of_isZero {K : WeilComplex k₀ l X} (hK : IsZero K) :
    K.compactEulerCharacteristic = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun n ↦ ?_
  have : Subsingleton (K.compactlySupportedCohomology n).carrier :=
    WeilSheaf.subsingleton_globalSections_of_isZero
      ((homologySheaf n).map_isZero ((derivedLowerShriek k₀ l _).map_isZero hK))
  rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]

/-- **Additivity of the compact-support Euler characteristic.** For a distinguished triangle
`K₁ → K₂ → K₃ → K₁[1]` of Weil complexes, `χ_c(K₂) = χ_c(K₁) + χ_c(K₃)`: the long exact sequence
of compactly supported cohomology is bounded. -/
theorem compactEulerCharacteristic_of_distTriang (T : Triangle (WeilComplex k₀ l X))
    (hT : T ∈ distTriang _) :
    T.obj₂.compactEulerCharacteristic =
      T.obj₁.compactEulerCharacteristic + T.obj₃.compactEulerCharacteristic :=
  finsum_negOnePow_finrank_of_exact
    (V₁ := fun n ↦ (T.obj₁.compactlySupportedCohomology n).carrier)
    (V₂ := fun n ↦ (T.obj₂.compactlySupportedCohomology n).carrier)
    (V₃ := fun n ↦ (T.obj₃.compactlySupportedCohomology n).carrier)
    (fun n ↦ compactlySupportedCohomologyMap T.mor₁ n)
    (fun n ↦ compactlySupportedCohomologyMap T.mor₂ n)
    (fun n ↦ compactlySupportedCohomologyδ T n (n + 1) rfl)
    (fun n ↦ exact_compactlySupportedCohomologyMap T n hT)
    (fun n ↦ exact_compactlySupportedCohomologyδ_left T n (n + 1) rfl hT)
    (fun n ↦ exact_compactlySupportedCohomologyδ_right T n (n + 1) rfl hT)
    (finite_support_finrank_compactlySupportedCohomology T.obj₂)
    (finite_support_finrank_compactlySupportedCohomology T.obj₃)

/-- **The Euler characteristic of a shift**: `χ_c(K[a]) = (-1)^a χ_c(K)`, from
`H^n_c(K[a]) ≅ H^{a+n}_c(K)`. -/
theorem compactEulerCharacteristic_shift (K : WeilComplex k₀ l X) (a : ℤ) :
    (K⟦a⟧).compactEulerCharacteristic = (a.negOnePow : ℤ) * K.compactEulerCharacteristic := by
  rw [compactEulerCharacteristic, compactEulerCharacteristic, mul_finsum]
  rw [← finsum_comp_equiv (Equiv.addLeft a) (f := fun n : ℤ ↦ (a.negOnePow : ℤ) *
    ((n.negOnePow : ℤ) * (Module.finrank (PadicAlgCl l) (K.compactlySupportedCohomology n).carrier
      : ℤ)))]
  refine finsum_congr fun n ↦ ?_
  have hs : (a.negOnePow : ℤ) * ((a + n).negOnePow : ℤ) = n.negOnePow := by
    rw [Int.negOnePow_add, Units.val_mul, ← mul_assoc, ← Units.val_mul, Int.units_mul_self,
      Units.val_one, one_mul]
  show _ = (a.negOnePow : ℤ) * (((a + n).negOnePow : ℤ) * _)
  rw [(compactlySupportedCohomologyShiftEquiv K a n (a + n) rfl).toLinearEquiv.finrank_eq,
    ← mul_assoc, hs]
  rfl

section Devissage

omit [IsSeparated (X ↘ Spec (CommRingCat.of k₀))] [QuasiCompact (X ↘ Spec (CommRingCat.of k₀))] in
/-- The cohomology sheaves of a Weil complex in degrees `≥ n` vanish below `n`. -/
theorem isZero_homologySheaf_of_isGE (K : WeilComplex k₀ l X) (n i : ℤ) (hi : i < n)
    (h : (tStructure k₀ l X).IsGE K n) : IsZero ((homologySheaf i).obj K) :=
  IsZero.of_full_of_faithful_of_isZero (WeilSheaf.objectProperty k₀ l X).ι _
    (isZero_homologyFunctor_of_isGE K n i hi h)

omit [IsSeparated (X ↘ Spec (CommRingCat.of k₀))] [QuasiCompact (X ↘ Spec (CommRingCat.of k₀))] in
/-- The cohomology sheaves of a Weil complex in degrees `≤ n` vanish above `n`. -/
theorem isZero_homologySheaf_of_isLE (K : WeilComplex k₀ l X) (n i : ℤ) (hi : n < i)
    (h : (tStructure k₀ l X).IsLE K n) : IsZero ((homologySheaf i).obj K) :=
  IsZero.of_full_of_faithful_of_isZero (WeilSheaf.objectProperty k₀ l X).ι _
    (isZero_homologyFunctor_of_isLE K n i hi h)

/-- Only finitely many cohomology sheaves of a Weil complex have nonzero compact-support Euler
characteristic. -/
theorem finite_support_compactEulerCharacteristic_homologySheaf (K : WeilComplex k₀ l X) :
    (Function.support fun i : ℤ ↦ (i.negOnePow : ℤ) *
      (WeilSheaf.toComplex.obj ((homologySheaf i).obj K)).compactEulerCharacteristic).Finite := by
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, -⟩ := K.property
  have hGE : (tStructure k₀ l X).IsGE K a := (tStructure_isGE_iff _ _).2 ha
  have hLE : (tStructure k₀ l X).IsLE K b := (tStructure_isLE_iff _ _).2 hb
  refine (Set.finite_Icc a b).subset fun i hi ↦ ?_
  by_contra hab
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hab
  refine hi (show (i.negOnePow : ℤ) * _ = 0 from ?_)
  have hz : IsZero ((homologySheaf i).obj K) := hab.elim
    (fun h ↦ isZero_homologySheaf_of_isGE K a i h hGE)
    (fun h ↦ isZero_homologySheaf_of_isLE K b i h hLE)
  rw [compactEulerCharacteristic_eq_zero_of_isZero (WeilSheaf.toComplex.map_isZero hz), mul_zero]

/-- **Dévissage of the compact-support Euler characteristic**:
`χ_c(K) = Σ_i (-1)^i χ_c(𝓗^i K)`, by induction on the number of degrees of an interval
`[a, b]` containing the cohomological amplitude of `K`, along the truncation triangle
`τ_{≤ b-1} K → K → τ_{≥ b} K →` of the canonical t-structure: `τ_{≤ b-1} K` has amplitude in
`[a, b - 1]` and `τ_{≥ b} K` is concentrated in degree `b`. -/
theorem compactEulerCharacteristic_eq_finsum_homologySheaf (K : WeilComplex k₀ l X) :
    K.compactEulerCharacteristic = ∑ᶠ i : ℤ, (i.negOnePow : ℤ) *
      (WeilSheaf.toComplex.obj ((homologySheaf i).obj K)).compactEulerCharacteristic := by
  set t := tStructure k₀ l X
  suffices H : ∀ (n : ℕ) (a : ℤ) (K : WeilComplex k₀ l X), t.IsGE K a → t.IsLE K (a + n - 1) →
      K.compactEulerCharacteristic = ∑ᶠ i : ℤ, (i.negOnePow : ℤ) *
        (WeilSheaf.toComplex.obj ((homologySheaf i).obj K)).compactEulerCharacteristic by
    obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, -⟩ := K.property
    have hGE : t.IsGE K a := (tStructure_isGE_iff _ _).2 ha
    have hLE : t.IsLE K b := (tStructure_isLE_iff _ _).2 hb
    refine H (b - a + 1).toNat a K hGE (t.isLE_of_le K b _ ?_)
    have := Int.self_le_toNat (b - a + 1)
    lia
  intro n
  induction n with
  | zero =>
    intro a K _ hK
    have : t.IsLE K (a - 1) := t.isLE_of_le K (a + ((0 : ℕ) : ℤ) - 1) _ (by push_cast; lia)
    have hz : IsZero K := t.isZero K (a - 1) a (by lia)
    rw [compactEulerCharacteristic_eq_zero_of_isZero hz]
    refine (finsum_eq_zero_of_forall_eq_zero fun i ↦ ?_).symm
    rw [compactEulerCharacteristic_eq_zero_of_isZero
      (WeilSheaf.toComplex.map_isZero ((homologySheaf i).map_isZero hz)), mul_zero]
  | succ n ih =>
    intro a K _ hK
    have : t.IsLE K (a + n) := t.isLE_of_le K (a + ((n + 1 : ℕ) : ℤ) - 1) _ (by push_cast; lia)
    set T := (t.triangleLEGE (a + n - 1) (a + n) (by lia)).obj K
    have hT : T ∈ distTriang _ := t.triangleLEGE_distinguished _ _ _ K
    have h₁ : t.IsGE T.obj₁ a := inferInstanceAs (t.IsGE ((t.truncLE (a + n - 1)).obj K) a)
    have h₁' : t.IsLE T.obj₁ (a + n - 1) :=
      inferInstanceAs (t.IsLE ((t.truncLE (a + n - 1)).obj K) (a + n - 1))
    have h₃ : t.IsGE T.obj₃ (a + n) :=
      inferInstanceAs (t.IsGE ((t.truncGE (a + n)).obj K) (a + n))
    have h₃' : t.IsLE T.obj₃ (a + n) :=
      inferInstanceAs (t.IsLE ((t.truncGE (a + n)).obj K) (a + n))
    obtain ⟨e⟩ := nonempty_iso_shift_toComplex_homologySheaf T.obj₃ (a + n)
    -- the Euler characteristic of `τ_{≥ a+n} K`
    have E₃ : T.obj₃.compactEulerCharacteristic = ∑ᶠ i : ℤ, (i.negOnePow : ℤ) *
        (WeilSheaf.toComplex.obj ((homologySheaf i).obj T.obj₃)).compactEulerCharacteristic := by
      rw [finsum_eq_single _ (a + n) fun i hi ↦ by
        rcases lt_or_gt_of_ne hi with h | h
        · rw [compactEulerCharacteristic_eq_zero_of_isZero (WeilSheaf.toComplex.map_isZero
            (isZero_homologySheaf_of_isGE _ _ _ h h₃)), mul_zero]
        · rw [compactEulerCharacteristic_eq_zero_of_isZero (WeilSheaf.toComplex.map_isZero
            (isZero_homologySheaf_of_isLE _ _ _ h h₃')), mul_zero]]
      rw [compactEulerCharacteristic_congr e, compactEulerCharacteristic_shift,
        Int.negOnePow_neg]
    -- pointwise comparison of the cohomology sheaves
    have hpt : ∀ i : ℤ,
        (WeilSheaf.toComplex.obj ((homologySheaf i).obj K)).compactEulerCharacteristic =
          (WeilSheaf.toComplex.obj ((homologySheaf i).obj T.obj₁)).compactEulerCharacteristic +
          (WeilSheaf.toComplex.obj ((homologySheaf i).obj T.obj₃)).compactEulerCharacteristic := by
      intro i
      rcases lt_or_ge i (a + n) with hi | hi
      · have i₁ := _root_.DerivedCategory.isIso_homologyMap_mor₁ _
          (map_ι_distinguished T hT) (i - 1) i (by lia)
          (isZero_homologyFunctor_of_isGE T.obj₃ (a + n) (i - 1) (by lia) h₃)
          (isZero_homologyFunctor_of_isGE T.obj₃ (a + n) i hi h₃)
        let e₁ : (homologySheaf i).obj T.obj₁ ≅ (homologySheaf i).obj T.obj₂ :=
          ObjectProperty.isoMk _ (@asIso _ _ _ _ _ i₁)
        rw [compactEulerCharacteristic_eq_zero_of_isZero (WeilSheaf.toComplex.map_isZero
          (isZero_homologySheaf_of_isGE T.obj₃ (a + n) i hi h₃)), add_zero]
        exact (compactEulerCharacteristic_congr (WeilSheaf.toComplex.mapIso e₁)).symm
      · have i₂ := _root_.DerivedCategory.isIso_homologyMap_mor₂ _
          (map_ι_distinguished T hT) i (i + 1) rfl
          (isZero_homologyFunctor_of_isLE T.obj₁ (a + n - 1) i (by lia) h₁')
          (isZero_homologyFunctor_of_isLE T.obj₁ (a + n - 1) (i + 1) (by lia) h₁')
        let e₂ : (homologySheaf i).obj T.obj₂ ≅ (homologySheaf i).obj T.obj₃ :=
          ObjectProperty.isoMk _ (@asIso _ _ _ _ _ i₂)
        rw [compactEulerCharacteristic_eq_zero_of_isZero (WeilSheaf.toComplex.map_isZero
          (isZero_homologySheaf_of_isLE T.obj₁ (a + n - 1) i (by lia) h₁')), zero_add]
        exact compactEulerCharacteristic_congr (WeilSheaf.toComplex.mapIso e₂)
    have hK₂ : K.compactEulerCharacteristic = T.obj₂.compactEulerCharacteristic := rfl
    rw [hK₂, compactEulerCharacteristic_of_distTriang T hT, ih a T.obj₁ h₁ h₁', E₃,
      ← finsum_add_distrib (finite_support_compactEulerCharacteristic_homologySheaf T.obj₁)
        (finite_support_compactEulerCharacteristic_homologySheaf T.obj₃)]
    exact finsum_congr fun i ↦ by rw [hpt i, mul_add]

end Devissage

end WeilComplex

end AlgebraicGeometry
