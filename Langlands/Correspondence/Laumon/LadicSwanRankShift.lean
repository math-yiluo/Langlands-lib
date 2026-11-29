import Langlands.Correspondence.Laumon.SwanComparison

/-! # Restriction of a rank-shifting map to ℓ-adic Swan strata -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Henniart.Laumon

open FiniteRepresentation LocalNumerical
open scoped ValuativeRel

universe uK uΩ uV

variable (K : Type uK) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  (Ω : Type uΩ) [Field Ω] [Algebra K Ω] [IsSepClosure K Ω] (ℓ : ℕ) [Fact ℓ.Prime]

local notation "Γ" => Ω ≃ₐ[K] Ω
local notation "E" => PadicAlgCl ℓ
local notation "Swan" => LadicHasSwan K Ω ℓ

variable (hSwan : TransportedLadicSwanStatement.{uK, uΩ, uV})
  (hℓ : (ℓ : 𝓀[K]) ≠ 0) (ι : PadicAlgCl ℓ →+* ℂ)
  (hSlope : ∀ A : FiniteRepresentation.{0, uΩ, uV} (PadicAlgCl ℓ) (Ω ≃ₐ[K] Ω),
    IsLadicContinuous ℓ A → IsLadicDefinedOverFiniteExtension ℓ A →
    Representation.IsIrreducible A.representation →
      slopeSupport (MonoidHom.id (Ω ≃ₐ[K] Ω)) A =
        {ladicSwan (MonoidHom.id (Ω ≃ₐ[K] Ω)) A / (A.rank : ℝ)})

include hSwan hℓ hSlope in
private theorem exists_rep_slopes_lt_one
    {k s : ℕ} (ρ : IrreducibleLadicClass.{uK, uΩ, uV} K Ω ℓ k.succPNat)
    (hρ : Swan ι ρ s) (hs : s < k + 1) :
    ∃ A : FiniteRepresentation.{0, uΩ, uV} E Γ,
      classOf A = ladicClassForget K Ω ℓ ρ ∧
      slopeSupport (MonoidHom.id Γ) A ⊆ Set.Iio (1 : ℝ) := by
  obtain ⟨c, hRank⟩ := ρ
  obtain ⟨⟨A, hc, hf, hi⟩, rfl⟩ := Quotient.exists_rep c
  have hRankA : A.rank = k + 1 := hRank
  let ρ : IrreducibleLadicClass.{uK, uΩ, uV} K Ω ℓ k.succPNat := ⟨⟦⟨A, hc, hf, hi⟩⟧, hRank⟩
  have hSw := (hSwan K Ω ℓ hℓ ι k ρ s).2.1.mp hρ A rfl
  refine ⟨A, rfl, ?_⟩
  rw [hSlope A hc hf hi, hSw, hRankA]
  apply Set.singleton_subset_iff.mpr
  change (s : ℝ) / ((k + 1 : ℕ) : ℝ) < 1
  have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  rw [div_lt_iff₀ hk, one_mul]
  exact_mod_cast hs

variable (F : IrreducibleLadicClassesByRank.{uK, uΩ, uV} K Ω ℓ →
    IrreducibleLadicClassesByRank.{uK, uΩ, uV} K Ω ℓ)
  (hRankSwan : ∀ c, ∃ A B : FiniteRepresentation.{0, uΩ, uV} (PadicAlgCl ℓ) (Ω ≃ₐ[K] Ω),
    classOf A = ladicClassForget K Ω ℓ c.2 ∧
    classOf B = ladicClassForget K Ω ℓ (F c).2 ∧
      (B.rank : ℝ) = A.rank + ladicSwan (MonoidHom.id (Ω ≃ₐ[K] Ω)) A ∧
        ladicSwan (MonoidHom.id (Ω ≃ₐ[K] Ω)) B = ladicSwan (MonoidHom.id (Ω ≃ₐ[K] Ω)) A)

include hSwan hℓ hRankSwan in
private theorem map_swan_rank (c : IrreducibleLadicClassesByRank.{uK, uΩ, uV} K Ω ℓ) (s : ℕ) :
    (Swan ι c.2 s ↔ Swan ι (F c).2 s) ∧
    (Swan ι c.2 s → (F c).1 = c.1 + s) := by
  obtain ⟨A, B, hA, hB, hr, hs⟩ := hRankSwan c
  have hA' : Swan ι c.2 s ↔ ladicSwan (MonoidHom.id Γ) A = s := by
    constructor
    · exact fun h => (hSwan K Ω ℓ hℓ ι c.1 c.2 s).2.1.mp h A hA
    · exact fun h => (hSwan K Ω ℓ hℓ ι c.1 c.2 s).1.mpr ⟨A, hA, h⟩
  have hB' : Swan ι (F c).2 s ↔ ladicSwan (MonoidHom.id Γ) B = s := by
    constructor
    · exact fun h => (hSwan K Ω ℓ hℓ ι (F c).1 (F c).2 s).2.1.mp h B hB
    · exact fun h => (hSwan K Ω ℓ hℓ ι (F c).1 (F c).2 s).1.mpr ⟨B, hB, h⟩
  constructor
  · rw [hA', hB', hs]
  · intro h
    have hrA : A.rank = c.1 + 1 := (congrArg classRank hA).trans c.2.property
    have hrB : B.rank = (F c).1 + 1 := (congrArg classRank hB).trans (F c).2.property
    rw [hA'.mp h, hrA, hrB] at hr
    have hn : (F c).1 + 1 = c.1 + 1 + s := by exact_mod_cast hr
    omega

variable (hInj : Function.Injective F)
  (hSurj : ∀ b,
    (∃ B : FiniteRepresentation.{0, uΩ, uV} (PadicAlgCl ℓ) (Ω ≃ₐ[K] Ω),
      classOf B = ladicClassForget K Ω ℓ b.2 ∧
      slopeSupport (MonoidHom.id (Ω ≃ₐ[K] Ω)) B ⊆ Set.Iio (1 : ℝ)) →
    ∃ a, F a = b)

/-- An injective map with Laumon's rank and Swan identities, whose image contains the
classes of slope support below one, induces a bijection on each fixed Swan stratum. -/
def ladicSwanRankShiftEquiv (k s : ℕ) :
    let A := {ρ : IrreducibleLadicClass.{uK, uΩ, uV} K Ω ℓ k.succPNat // Swan ι ρ s}
    let B := {ρ : IrreducibleLadicClass.{uK, uΩ, uV} K Ω ℓ (k + s).succPNat // Swan ι ρ s}
    {φ : A ≃ B // ∀ a : A, F ⟨k, a.val⟩ = ⟨k + s, (φ a).val⟩} := by
  let A := {ρ : IrreducibleLadicClass.{uK, uΩ, uV} K Ω ℓ k.succPNat // Swan ι ρ s}
  let B := {ρ : IrreducibleLadicClass.{uK, uΩ, uV} K Ω ℓ (k + s).succPNat // Swan ι ρ s}
  have hMap (a : A) : ∃ b : B, F ⟨k, a.val⟩ = ⟨k + s, b.val⟩ := by
    obtain ⟨hS, hR⟩ := map_swan_rank K Ω ℓ hSwan hℓ ι F hRankSwan ⟨k, a.val⟩ s
    have hs := hS.mp a.property
    have hr := hR a.property
    cases h : F ⟨k, a.val⟩ with
    | mk n b =>
      rw [h] at hr hs
      change n = k + s at hr
      subst n
      exact ⟨⟨b, hs⟩, rfl⟩
  let φ : A → B := fun a => (hMap a).choose
  have hφ (a : A) : F ⟨k, a.val⟩ = ⟨k + s, (φ a).val⟩ := (hMap a).choose_spec
  refine ⟨Equiv.ofBijective φ ⟨?_, ?_⟩, hφ⟩
  · intro a a' ha
    have hImage : F ⟨k, a.val⟩ = F ⟨k, a'.val⟩ := by rw [hφ a, hφ a', ha]
    exact Subtype.ext (Sigma.mk.inj (hInj hImage)).2.eq
  · intro b
    have hLow := exists_rep_slopes_lt_one K Ω ℓ hSwan hℓ ι hSlope b.val b.property (by omega)
    obtain ⟨⟨m, a⟩, ha⟩ := hSurj ⟨k + s, b.val⟩ hLow
    obtain ⟨hS, hR⟩ := map_swan_rank K Ω ℓ hSwan hℓ ι F hRankSwan ⟨m, a⟩ s
    have hs := hS.mpr (ha.symm ▸ b.property)
    have hr := hR hs
    rw [ha] at hr
    change k + s = m + s at hr
    have hm : m = k := Nat.add_right_cancel hr.symm
    subst m
    exact ⟨⟨a, hs⟩, Subtype.ext (Sigma.mk.inj ((hφ ⟨a, hs⟩).symm.trans ha)).2.eq⟩

include hSwan hℓ hSlope hRankSwan hInj hSurj in
/-- If the class map commutes with unramified twists, its restriction to the
fixed-Swan strata commutes with those twists. -/
theorem exists_ladicSwanRankShiftEquiv_of_twist
    (hTwist : let := ladicUnramifiedTwistAction.{uK, uΩ, uV} K Ω ℓ
      ∀ (χ : ladicUnramifiedCharacters K Ω ℓ)
        (c : IrreducibleLadicClassesByRank.{uK, uΩ, uV} K Ω ℓ),
        F (χ • c) = χ • F c)
    (k s : ℕ) :
    let A := {ρ : IrreducibleLadicClass.{uK, uΩ, uV} K Ω ℓ k.succPNat // Swan ι ρ s}
    let B := {ρ : IrreducibleLadicClass.{uK, uΩ, uV} K Ω ℓ (k + s).succPNat // Swan ι ρ s}
    ∃ φ : A ≃ B, ∀ (χ : ladicUnramifiedCharacters K Ω ℓ) (a : A),
      ∃ h : Swan ι (ladicUnramifiedTwist K Ω ℓ k χ a.val) s,
        (φ ⟨ladicUnramifiedTwist K Ω ℓ k χ a.val, h⟩).val =
          ladicUnramifiedTwist K Ω ℓ (k + s) χ (φ a).val := by
  obtain ⟨φ, hφ⟩ := ladicSwanRankShiftEquiv K Ω ℓ hSwan hℓ ι hSlope F hRankSwan hInj hSurj k s
  refine ⟨φ, fun χ a => ?_⟩
  have hs := ((hSwan K Ω ℓ hℓ ι k a.val s).2.2.2 χ).mpr a.property
  refine ⟨hs, ?_⟩
  let := ladicUnramifiedTwistAction.{uK, uΩ, uV} K Ω ℓ
  have hImage : F ⟨k, ladicUnramifiedTwist K Ω ℓ k χ a.val⟩ =
      ⟨k + s, ladicUnramifiedTwist K Ω ℓ (k + s) χ (φ a).val⟩ := by
    change F (χ • ⟨k, a.val⟩) = χ • ⟨k + s, (φ a).val⟩
    rw [hTwist, hφ a]
  exact (Sigma.mk.inj ((hφ ⟨_, hs⟩).symm.trans hImage)).2.eq

end Langlands.Henniart.Laumon
