import Langlands.Correspondence.Laumon.FourierRankComparisons
import Langlands.Correspondence.Laumon.InfinityMonodromyProperties
import Langlands.Correspondence.Laumon.SlopeLineTwist

/-!
# The invariants at `∞` of a perverse complex on the affine line through its local monodromy

For a bounded constructible complex `K` on the affine line `A` over a finite field `k` whose
Weil realization is perverse, only `V = (𝓗⁻¹K)_{η_∞}` contributes at `∞`
(`PerverseInfinityDegreeStatement`). This module expresses the signed invariants of the module
`FourierRanks` through the slope summands `V_μ` of `V` (Laumon 1987, (2.1.2.4)–(2.1.2.5)):
`r(K) = -dim V`, `s_∞(K) = -s(V)`, `r_I(K) = -Σ_{μ ∈ I} dim V_μ`, `s_I(K) = -Σ_{μ ∈ I} μ dim V_μ`,
and computes the twisted invariants `s_∞(K ⊗ Lψ(ax))` and the signed Swan conductor of the
twisted slope-one part through the twist of `V` by the character of the kernel line at `∞`
(`InfinityKernelLineStatement`). It also compares the invariants of `K` with those of its
pullback `K_{k₁}` to a finite extension `k₁` of `k` (`InfinitySlopeBaseChangeStatement`).
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale
open ValuativeRel
open Langlands.Ramification.Local (localWildInertia)
open Langlands.Henniart.LocalNumerical (IsLadicContinuous IsLadicDefinedOverFiniteExtension)

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

section Signs

/-- A signed sum `Σ_n (-1)ⁿ g(n)` whose terms vanish outside `n = -1` is `-g(-1)`. -/
theorem finsum_negOnePow_eq_neg_real {g : ℤ → ℝ} (hg : ∀ n, n ≠ -1 → g n = 0) :
    ∑ᶠ n : ℤ, (n.negOnePow : ℝ) * g n = -g (-1) := by
  rw [finsum_eq_single _ (-1) fun n hn => by rw [hg n hn, mul_zero]]
  simp

/-- A signed sum `Σ_n (-1)ⁿ g(n)` whose terms vanish outside `n = -1` is `-g(-1)`. -/
theorem finsum_negOnePow_eq_neg_int {g : ℤ → ℤ} (hg : ∀ n, n ≠ -1 → g n = 0) :
    ∑ᶠ n : ℤ, (n.negOnePow : ℤ) * g n = -g (-1) := by
  rw [finsum_eq_single _ (-1) fun n hn => by rw [hg n hn, mul_zero]]
  simp

end Signs

section SlopeArithmetic

/-- A finitely supported sum over the real line splits at `1`:
`Σ_μ g(μ) = Σ_{μ < 1} g(μ) + g(1) + Σ_{μ > 1} g(μ)`. -/
theorem finsum_eq_Iio_add_one_add_Ioi {g : ℝ → ℝ} (hg : (Function.support g).Finite) :
    ∑ᶠ μ : ℝ, g μ = (∑ᶠ μ ∈ Set.Iio (1 : ℝ), g μ) + g 1 + ∑ᶠ μ ∈ Set.Ioi (1 : ℝ), g μ := by
  have huniv : (Set.univ : Set ℝ) = Set.Iio 1 ∪ ({1} ∪ Set.Ioi 1) := by
    ext μ
    simp only [Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff, Set.mem_Ioi,
      true_iff]
    rcases lt_trichotomy μ 1 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hfin : ∀ s : Set ℝ, (s ∩ Function.support g).Finite := fun s =>
    hg.subset Set.inter_subset_right
  have hd1 : Disjoint ({1} : Set ℝ) (Set.Ioi 1) :=
    Set.disjoint_singleton_left.2 (by simp)
  have hd2 : Disjoint (Set.Iio (1 : ℝ)) ({1} ∪ Set.Ioi 1) := by
    rw [Set.disjoint_left]
    rintro μ (h : μ < 1) (h' | (h' : 1 < μ))
    · exact lt_irrefl 1 ((Set.mem_singleton_iff.1 h') ▸ h)
    · exact lt_asymm h h'
  rw [← finsum_mem_univ, huniv, finsum_mem_union' hd2 (hfin _) (hfin _),
    finsum_mem_union' hd1 (hfin _) (hfin _), finsum_mem_singleton, add_assoc]

/-- A sum over `[0, 1[` equals the sum over `]-∞, 1[` of a function vanishing on the negative
reals. -/
theorem finsum_mem_Ico_eq_Iio {M : Type*} [AddCommMonoid M] {g : ℝ → M}
    (hg : ∀ μ : ℝ, μ < 0 → g μ = 0) :
    ∑ᶠ μ ∈ Set.Ico (0 : ℝ) 1, g μ = ∑ᶠ μ ∈ Set.Iio (1 : ℝ), g μ := by
  have hs : Set.Ico (0 : ℝ) 1 ∩ Function.support g = Set.Iio 1 ∩ Function.support g := by
    ext μ
    simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_Iio, Function.mem_support]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨not_lt.1 fun h0 => h.2 (hg μ h0), h.1⟩, h.2⟩⟩
  rw [← finsum_mem_inter_support g (Set.Ico 0 1), hs, finsum_mem_inter_support]

/-- The cast to `ℝ` of a finitely supported sum of integers over a set. -/
theorem intCast_finsum_mem {g : ℝ → ℤ} (hg : (Function.support g).Finite) (s : Set ℝ) :
    ((∑ᶠ μ ∈ s, g μ : ℤ) : ℝ) = ∑ᶠ μ ∈ s, (g μ : ℝ) :=
  (Int.castAddHom ℝ).map_finsum_mem' (hg.subset Set.inter_subset_right)

end SlopeArithmetic

section ZeroDimension

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  {H : Type*} [Group H] (f : H →* (Ω ≃ₐ[K] Ω)) {ℓ : ℕ} [Fact ℓ.Prime]

local notation "E" => PadicAlgCl ℓ

/-- The slope summands of a zero-dimensional representation are zero-dimensional. -/
theorem finrank_slopeSummand_eq_zero_of_finrank {A : FiniteRepresentation E H}
    (hA : Module.finrank E A = 0) (μ : ℝ) : Module.finrank E (slopeSummand f A μ) = 0 :=
  Nat.eq_zero_of_le_zero (hA ▸ Submodule.finrank_le _)

/-- A zero-dimensional representation has Swan conductor `0`. -/
theorem ladicSwan_eq_zero_of_finrank_eq_zero {A : FiniteRepresentation E H}
    (hA : Module.finrank E A = 0) : ladicSwan f A = 0 := by
  unfold ladicSwan
  simp [finrank_slopeSummand_eq_zero_of_finrank f hA]

/-- The twisted slope-one Swan conductor of a zero-dimensional representation is `0`. -/
theorem slopeOneSwan_eq_zero_of_finrank_eq_zero (χ : H →* Eˣ) {A : FiniteRepresentation E H}
    (hA : Module.finrank E A = 0) : slopeOneSwan f χ A = 0 := by
  have h0 : ∀ μ : ℝ, Module.finrank E
      ↥(slopeSummand f (FiniteRepresentation.twist χ A) μ ⊓ slopeSummand f A 1) = 0 :=
    fun μ => Nat.eq_zero_of_le_zero
      ((Submodule.finrank_le _).trans_eq (show Module.finrank E A = 0 from hA))
  unfold slopeOneSwan
  simp [h0]

end ZeroDimension

section SlopeSum

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  {H : Type*} [Group H] [TopologicalSpace H] (f : H →* (Ω ≃ₐ[K] Ω)) {ℓ : ℕ} [Fact ℓ.Prime]

local notation "E" => PadicAlgCl ℓ

/-- The dimension of a continuous representation with a finite model is the sum of the
dimensions of its slope summands. -/
theorem finrank_eq_finsum_slopeSummand (hℓ : ((ℓ : ℕ) : 𝓀[K]) ≠ 0)
    (hf : Topology.IsEmbedding f) (hP : localWildInertia K Ω ≤ f.range)
    (A : FiniteRepresentation E H) (hc : IsLadicContinuous ℓ A)
    (hd : IsLadicDefinedOverFiniteExtension ℓ A) :
    Module.finrank E A = ∑ᶠ μ : ℝ, Module.finrank E (slopeSummand f A μ) :=
  finrank_eq_finsum_of_isInternal _
    ((slopesExact K Ω ℓ hℓ H f hf hP).1 A hc hd).2.1

/-- A continuous representation with a finite model has finitely many slopes. -/
theorem finite_support_finrank_slopeSummand (hℓ : ((ℓ : ℕ) : 𝓀[K]) ≠ 0)
    (hf : Topology.IsEmbedding f) (hP : localWildInertia K Ω ≤ f.range)
    (A : FiniteRepresentation E H) (hc : IsLadicContinuous ℓ A)
    (hd : IsLadicDefinedOverFiniteExtension ℓ A) :
    (Function.support fun μ : ℝ => Module.finrank E (slopeSummand f A μ)).Finite :=
  (Submodule.finite_ne_bot_of_iSupIndep
    ((slopesExact K Ω ℓ hℓ H f hf hP).1 A hc hd).2.1.submodule_iSupIndep).subset
    fun _ hμ h => hμ (Submodule.finrank_eq_zero.2 h)

/-- The dimension of a continuous representation with a finite model splits at the slope `1`:
`dim V = Σ_{μ < 1} dim V_μ + dim V_1 + Σ_{μ > 1} dim V_μ`. -/
theorem finrank_eq_Iio_add_one_add_Ioi (hℓ : ((ℓ : ℕ) : 𝓀[K]) ≠ 0)
    (hf : Topology.IsEmbedding f) (hP : localWildInertia K Ω ≤ f.range)
    (A : FiniteRepresentation E H) (hc : IsLadicContinuous ℓ A)
    (hd : IsLadicDefinedOverFiniteExtension ℓ A) :
    (Module.finrank E A : ℝ) =
      (∑ᶠ μ ∈ Set.Iio (1 : ℝ), (Module.finrank E (slopeSummand f A μ) : ℝ)) +
        Module.finrank E (slopeSummand f A 1) +
        ∑ᶠ μ ∈ Set.Ioi (1 : ℝ), (Module.finrank E (slopeSummand f A μ) : ℝ) := by
  have hN := finite_support_finrank_slopeSummand f hℓ hf hP A hc hd
  rw [finrank_eq_finsum_slopeSummand f hℓ hf hP A hc hd,
    ← finsum_eq_Iio_add_one_add_Ioi (hN.subset (by intro μ hμ; simpa using hμ))]
  exact (Nat.castAddMonoidHom ℝ).map_finsum hN

/-- The Swan conductor of a continuous representation with a finite model splits at the slope
`1`: `s(V) = Σ_{μ < 1} μ dim V_μ + dim V_1 + Σ_{μ > 1} μ dim V_μ`. -/
theorem ladicSwan_eq_Iio_add_one_add_Ioi (hℓ : ((ℓ : ℕ) : 𝓀[K]) ≠ 0)
    (hf : Topology.IsEmbedding f) (hP : localWildInertia K Ω ≤ f.range)
    (A : FiniteRepresentation E H) (hc : IsLadicContinuous ℓ A)
    (hd : IsLadicDefinedOverFiniteExtension ℓ A) :
    ladicSwan f A =
      (∑ᶠ μ ∈ Set.Iio (1 : ℝ), μ * (Module.finrank E (slopeSummand f A μ) : ℝ)) +
        Module.finrank E (slopeSummand f A 1) +
        ∑ᶠ μ ∈ Set.Ioi (1 : ℝ), μ * (Module.finrank E (slopeSummand f A μ) : ℝ) := by
  have hN := finite_support_finrank_slopeSummand f hℓ hf hP A hc hd
  unfold ladicSwan
  rw [finsum_eq_Iio_add_one_add_Ioi (hN.subset (by
    intro μ hμ
    simp only [Function.mem_support, ne_eq] at hμ ⊢
    intro h
    exact hμ (by rw [h]; simp))), one_mul]

end SlopeSum

section AffineLine

variable (k : Type u) [Field k] (ℓ : ℕ) [Fact ℓ.Prime]

/-- The prime `ℓ` is invertible in the residue field `k` of `k((t))`. -/
theorem laurentSeries_residue_natCast_ne_zero [Finite k] [Fact (ringChar k ≠ ℓ)] :
    ((ℓ : ℕ) : 𝓀[LaurentSeries k]) ≠ 0 := by
  have hk : (ℓ : k) ≠ 0 := by
    intro h
    exact (Fact.out : ringChar k ≠ ℓ) ((Nat.prime_dvd_prime_iff_eq (CharP.prime_ringChar k)
      (Fact.out : ℓ.Prime)).mp ((CharP.cast_eq_zero_iff k (ringChar k) ℓ).mp h))
  intro h
  apply hk
  simpa only [map_natCast, map_zero] using congrArg (LocalField.Laurent.residueEquiv k) h

/-- The identity of the absolute Galois group of `k((t))` is an embedding. -/
theorem isEmbedding_galoisId :
    Topology.IsEmbedding (MonoidHom.id Gal(SeparableClosure (LaurentSeries k)/LaurentSeries k)) :=
  Topology.IsEmbedding.id

/-- The range of the identity of the absolute Galois group of `k((t))` is everything. -/
theorem le_range_galoisId (P : Subgroup Gal(SeparableClosure (LaurentSeries k)/LaurentSeries k)) :
    P ≤ (MonoidHom.id Gal(SeparableClosure (LaurentSeries k)/LaurentSeries k)).range :=
  fun σ _ => ⟨σ, rfl⟩

variable {k ℓ}

section Finite

variable [Finite k]

/-- If the local monodromy at `∞` of `𝓗ⁿK` vanishes for `n ≠ -1`, the signed rank of its part with
slopes in `I` is `-Σ_{μ ∈ I} dim V_μ` for `V = (𝓗⁻¹K)_{η_∞}`. -/
theorem infinitySlopeRank_eq_neg_of_concentrated
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (hK : ∀ n : ℤ, n ≠ -1 → Module.finrank (PadicAlgCl ℓ) (infinityMonodromy k ℓ K n) = 0)
    (I : Set ℝ) :
    infinitySlopeRank k ℓ K I = -∑ᶠ (μ : ℝ) (_ : μ ∈ I), (Module.finrank (PadicAlgCl ℓ)
      (slopeSummand (MonoidHom.id _) (infinityMonodromy k ℓ K (-1)) μ) : ℤ) := by
  unfold infinitySlopeRank
  refine finsum_negOnePow_eq_neg_int fun n hn => ?_
  simp [finrank_slopeSummand_eq_zero_of_finrank _ (hK n hn)]

/-- If the local monodromy at `∞` of `𝓗ⁿK` vanishes for `n ≠ -1`, the signed Swan conductor of its
part with slopes in `I` is `-Σ_{μ ∈ I} μ dim V_μ` for `V = (𝓗⁻¹K)_{η_∞}`. -/
theorem infinitySlopeSwan_eq_neg_of_concentrated
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (hK : ∀ n : ℤ, n ≠ -1 → Module.finrank (PadicAlgCl ℓ) (infinityMonodromy k ℓ K n) = 0)
    (I : Set ℝ) :
    infinitySlopeSwan k ℓ K I = -∑ᶠ (μ : ℝ) (_ : μ ∈ I), μ * (Module.finrank (PadicAlgCl ℓ)
      (slopeSummand (MonoidHom.id _) (infinityMonodromy k ℓ K (-1)) μ) : ℝ) := by
  unfold infinitySlopeSwan
  refine finsum_negOnePow_eq_neg_real fun n hn => ?_
  simp [finrank_slopeSummand_eq_zero_of_finrank _ (hK n hn)]

/-- If the local monodromy at `∞` of `𝓗ⁿK` vanishes for `n ≠ -1`, then `s_∞(K) = -s(V)` for
`V = (𝓗⁻¹K)_{η_∞}`. -/
theorem infinitySwan_eq_neg (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (hK : ∀ n : ℤ, n ≠ -1 → Module.finrank (PadicAlgCl ℓ) (infinityMonodromy k ℓ K n) = 0) :
    infinitySwan k ℓ K = -ladicSwan (MonoidHom.id _) (infinityMonodromy k ℓ K (-1)) := by
  unfold infinitySwan
  exact finsum_negOnePow_eq_neg_real fun n hn => ladicSwan_eq_zero_of_finrank_eq_zero _ (hK n hn)

end Finite

variable [Fintype k] [Fact (ringChar k ≠ ℓ)]

/-- If the local monodromy at `∞` of `𝓗ⁿK` vanishes for `n ≠ -1` and has the generic rank of
`𝓗ⁿK` (`InfinityMonodromyRankStatement`), then `r(K) = -dim V` for `V = (𝓗⁻¹K)_{η_∞}`. -/
theorem genericRank_eq_neg_finrank (hN2 : InfinityMonodromyRankStatement.{u})
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (hK : ∀ n : ℤ, n ≠ -1 → Module.finrank (PadicAlgCl ℓ) (infinityMonodromy k ℓ K n) = 0) :
    genericRank ℓ (fourierLine k).left K =
      -(Module.finrank (PadicAlgCl ℓ) (infinityMonodromy k ℓ K (-1)) : ℤ) := by
  unfold genericRank
  simp_rw [← hN2 k ℓ K]
  exact finsum_negOnePow_eq_neg_int fun n hn => by simp [hK n hn]

/-- Under a finite extension `k₁` of the constants, the signed slope ranks at `∞` do not change
(`InfinitySlopeBaseChangeStatement`). -/
theorem infinitySlopeRank_fourierBaseChange (hF2 : InfinitySlopeBaseChangeStatement.{u})
    (k₁ : Type u) [Field k₁] [Fintype k₁] [Algebra k k₁]
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧) (I : Set ℝ) :
    infinitySlopeRank k₁ ℓ (fourierBaseChange k ℓ k₁ K) I = infinitySlopeRank k ℓ K I := by
  unfold infinitySlopeRank
  simp_rw [hF2 k ℓ k₁ K]

/-- Under a finite extension `k₁` of the constants, the signed slope Swan conductors at `∞` do not
change (`InfinitySlopeBaseChangeStatement`). -/
theorem infinitySlopeSwan_fourierBaseChange (hF2 : InfinitySlopeBaseChangeStatement.{u})
    (k₁ : Type u) [Field k₁] [Fintype k₁] [Algebra k k₁]
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧) (I : Set ℝ) :
    infinitySlopeSwan k₁ ℓ (fourierBaseChange k ℓ k₁ K) I = infinitySlopeSwan k ℓ K I := by
  unfold infinitySlopeSwan
  simp_rw [hF2 k ℓ k₁ K]

/-- Under a finite extension `k₁` of the constants, the signed Swan conductor at `∞` does not
change (`InfinitySlopeBaseChangeStatement`). -/
theorem infinitySwan_fourierBaseChange (hF2 : InfinitySlopeBaseChangeStatement.{u})
    (k₁ : Type u) [Field k₁] [Fintype k₁] [Algebra k k₁]
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧) :
    infinitySwan k₁ ℓ (fourierBaseChange k ℓ k₁ K) = infinitySwan k ℓ K := by
  unfold infinitySwan ladicSwan
  simp_rw [hF2 k ℓ k₁ K]

/-- Under a finite extension `k₁` of the constants, the local monodromy at `∞` keeps its
dimension, when both monodromies are continuous with finite models: both dimensions are the sums
of the dimensions of the slope summands (`InfinitySlopeBaseChangeStatement`). -/
theorem finrank_infinityMonodromy_fourierBaseChange (hF2 : InfinitySlopeBaseChangeStatement.{u})
    (k₁ : Type u) [Field k₁] [Fintype k₁] [Algebra k k₁] [Fact (ringChar k₁ ≠ ℓ)]
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧) (n : ℤ)
    (hc : IsLadicContinuous ℓ (infinityMonodromy k ℓ K n))
    (hd : IsLadicDefinedOverFiniteExtension ℓ (infinityMonodromy k ℓ K n))
    (hc₁ : IsLadicContinuous ℓ (infinityMonodromy k₁ ℓ (fourierBaseChange k ℓ k₁ K) n))
    (hd₁ : IsLadicDefinedOverFiniteExtension ℓ
      (infinityMonodromy k₁ ℓ (fourierBaseChange k ℓ k₁ K) n)) :
    Module.finrank (PadicAlgCl ℓ) (infinityMonodromy k₁ ℓ (fourierBaseChange k ℓ k₁ K) n) =
      Module.finrank (PadicAlgCl ℓ) (infinityMonodromy k ℓ K n) := by
  rw [finrank_eq_finsum_slopeSummand _ (laurentSeries_residue_natCast_ne_zero k₁ ℓ)
      (isEmbedding_galoisId k₁) (le_range_galoisId k₁ _) _ hc₁ hd₁,
    finrank_eq_finsum_slopeSummand _ (laurentSeries_residue_natCast_ne_zero k ℓ)
      (isEmbedding_galoisId k) (le_range_galoisId k _) _ hc hd]
  simp_rw [hF2 k ℓ k₁ K]

/-- The local monodromy at `∞` of `𝓗ⁿK` tensored with that of the kernel line `Lψ(a x)`, the
latter equivalent to the character line of `χ`, is equivalent to the twist by `χ`. -/
def infinityTwistedMonodromyEquiv (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (n : ℤ) (ψ : AddChar k (PadicAlgCl ℓ)) (a : k)
    {χ : Gal(SeparableClosure (LaurentSeries k)/LaurentSeries k) →* (PadicAlgCl ℓ)ˣ}
    (φ : FiniteRepresentation.Equiv (infinityMonodromy k ℓ (fourierFibreKernel k ℓ ψ a) 0)
      (ladicCharacterLine χ)) :
    FiniteRepresentation.Equiv (infinityTwistedMonodromy k ℓ K n ψ a)
      (FiniteRepresentation.twist χ (infinityMonodromy k ℓ K n)) :=
  tprodLineEquiv (infinityMonodromy k ℓ K n) φ

/-- If the local monodromy at `∞` of `𝓗ⁿK` vanishes for `n ≠ -1`, then
`s_∞(K ⊗ Lψ(a x)) = -s(V ⊗ L)` for `V = (𝓗⁻¹K)_{η_∞}`, with the kernel line at `∞` equivalent to
the character line of `χ` and `V ⊗ L` the twist of `V` by `χ` (`FourierKernelTwistStatement`). -/
theorem infinitySwan_tensor_fourierFibreKernel (hN3 : FourierKernelTwistStatement.{u})
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (hK : ∀ n : ℤ, n ≠ -1 → Module.finrank (PadicAlgCl ℓ) (infinityMonodromy k ℓ K n) = 0)
    (ψ : AddChar k (PadicAlgCl ℓ)) (a : k)
    {χ : Gal(SeparableClosure (LaurentSeries k)/LaurentSeries k) →* (PadicAlgCl ℓ)ˣ}
    (φ : FiniteRepresentation.Equiv (infinityMonodromy k ℓ (fourierFibreKernel k ℓ ψ a) 0)
      (ladicCharacterLine χ)) :
    infinitySwan k ℓ (K ⊗ fourierFibreKernel k ℓ ψ a) =
      -ladicSwan (MonoidHom.id _)
        (FiniteRepresentation.twist χ (infinityMonodromy k ℓ K (-1))) := by
  have h : ∀ n : ℤ, ladicSwan (MonoidHom.id _)
      (infinityMonodromy k ℓ (K ⊗ fourierFibreKernel k ℓ ψ a) n) =
      ladicSwan (MonoidHom.id _) (FiniteRepresentation.twist χ (infinityMonodromy k ℓ K n)) :=
    fun n => (ladicSwan_of_equiv _ ((hN3 k ℓ ψ a K).2.2 n).some).trans
      (ladicSwan_of_equiv _ (infinityTwistedMonodromyEquiv K n ψ a φ))
  unfold infinitySwan
  simp_rw [h]
  exact finsum_negOnePow_eq_neg_real fun n hn => ladicSwan_eq_zero_of_finrank_eq_zero _ (hK n hn)

/-- If the local monodromy at `∞` of `𝓗ⁿK` vanishes for `n ≠ -1`, the signed Swan conductor of
the twisted slope-one part is `-s(V_1 ⊗ L)` for `V = (𝓗⁻¹K)_{η_∞}`, with the kernel line at `∞`
equivalent to the character line of `χ`. -/
theorem slopeOneTwistedSwan_eq_neg_of_concentrated
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (hK : ∀ n : ℤ, n ≠ -1 → Module.finrank (PadicAlgCl ℓ) (infinityMonodromy k ℓ K n) = 0)
    (ψ : AddChar k (PadicAlgCl ℓ)) (a : k)
    {χ : Gal(SeparableClosure (LaurentSeries k)/LaurentSeries k) →* (PadicAlgCl ℓ)ˣ}
    (φ : FiniteRepresentation.Equiv (infinityMonodromy k ℓ (fourierFibreKernel k ℓ ψ a) 0)
      (ladicCharacterLine χ)) :
    slopeOneTwistedSwan k ℓ K ψ a =
      -slopeOneSwan (MonoidHom.id _) χ (infinityMonodromy k ℓ K (-1)) := by
  unfold slopeOneTwistedSwan
  refine (finsum_negOnePow_eq_neg_real fun n hn => ?_).trans (congrArg Neg.neg ?_)
  · have h0 : Module.finrank (PadicAlgCl ℓ) (infinityTwistedMonodromy k ℓ K n ψ a) = 0 :=
      (infinityTwistedMonodromyEquiv K n ψ a φ).toLinearEquiv.finrank_eq.trans (hK n hn)
    have h1 : ∀ μ : ℝ, Module.finrank (PadicAlgCl ℓ)
        ↥(slopeSummand (MonoidHom.id _) (infinityTwistedMonodromy k ℓ K n ψ a) μ ⊓
          slopeOneTwistedSubspace k ℓ K n ψ a) = 0 :=
      fun μ => Nat.eq_zero_of_le_zero ((Submodule.finrank_le _).trans_eq h0)
    simp [h1]
  · unfold slopeOneSwan
    refine finsum_congr fun μ => ?_
    have hS : (slopeOneTwistedSubspace k ℓ K (-1) ψ a).map
        (infinityTwistedMonodromyEquiv K (-1) ψ a φ).toLinearEquiv.toLinearMap =
        slopeSummand (MonoidHom.id _) (infinityMonodromy k ℓ K (-1)) 1 :=
      map_tprodLineEquiv_range _ φ _
    rw [finrank_slopeSummand_inf_of_equiv _ (infinityTwistedMonodromyEquiv K (-1) ψ a φ) μ, hS]

end AffineLine

end Langlands.Henniart.Laumon
