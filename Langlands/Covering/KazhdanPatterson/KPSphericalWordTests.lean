import Langlands.Covering.KazhdanPatterson.KPSupportedWordComparison

/-! # Realization of words by simultaneous spherical tests -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory MeasureTheory.Measure Langlands.Global Langlands.Automorphic
open Langlands.BaseChange Langlands.Correspondence Langlands.Unramified Langlands.TraceFormula
open IsDedekindDomain NumberField KTheory GlobalClassFieldTheory.Reciprocity CompletionPadic

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{0} p} {r : ℕ}

local instance (F : PadicField.{0} p) (r : ℕ) : IsInvInvariant (sphericalHaar F r) :=
  sphericalHaar_isInvInvariant F r

local instance (F : PadicField.{0} p) (r : ℕ) : IsMulRightInvariant (sphericalHaar F r) := by
  rw [sphericalHaar_eq_generalLinearHaar F r]
  exact RankinSelberg.generalLinearHaarRightInvariant F.Carrier r

/-- Evaluation on the linear spherical algebra at the prescribed spectrum. -/
def kpSatakeEvaluation (F : PadicField.{0} p) (u : Eigenvalues (r + 1)) :
    SphericalHeckeAlgebra F r →ₐ[ℂ] ℂ :=
  ((satakeCharacter _ F r).1 u).choose

theorem kpSatakeEvaluation_spec (F : PadicField.{0} p) (u : Eigenvalues (r + 1)) :
    IsSatakeCharacter F r u (kpSatakeEvaluation F u) :=
  ((satakeCharacter _ F r).1 u).choose_spec

private theorem standard_bound (F : PadicField.{0} p) (j : Fin (r + 2)) :
    ∃ B : ℝ, ∀ u : Eigenvalues (r + 1), KPUnitarySatakeParameter F u →
      ‖standardHeckeScalar F u j‖ ≤ B := by
  let h := standardHeckeElement F r j
  refine ⟨∫ g, ‖h g‖ ∂sphericalHaar F r, fun u hu => ?_⟩
  rw [← kpSatakeEvaluation_spec F u j]
  exact (hu.bound_star (kpSatakeEvaluation_spec F u) h).1

section Tests

variable {W : Type} {q : W → ℕ} [∀ w, Fact (q w).Prime] (E : ∀ w, PadicField.{0} (q w))

/-- A single array of local tests works simultaneously for every system of
unitarizable parameters. All occurrences of a place use the same local algebra. -/
theorem exists_kpSphericalWordTest (l : List (W × Fin (r + 2) × Bool)) (S : Finset W)
    (hl : ∀ z ∈ l, z.1 ∈ S) :
    ∃ h : ∀ w, SphericalHeckeAlgebra (E w) r,
      ∀ u : W → Eigenvalues (r + 1), (∀ w, KPUnitarySatakeParameter (E w) (u w)) →
        (l.map (fun z => let a := standardHeckeScalar (E z.1) (u z.1) z.2.1
                         if z.2.2 then starRingEnd ℂ a else a)).prod =
          ∏ w ∈ S, kpSatakeEvaluation (E w) (u w) (h w) := by
  classical
  induction l with
  | nil => exact ⟨fun _ => 1, fun _ _ => by simp⟩
  | cons z l ih =>
    obtain ⟨h, hh⟩ := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    obtain ⟨w, j, b⟩ := z
    let g := standardHeckeElement (E w) r j
    let a : ∀ v, SphericalHeckeAlgebra (E v) r :=
      Function.update (fun _ => 1) w (if b then star g else g)
    refine ⟨fun v => a v * h v, fun u hu => ?_⟩
    simp only [List.map_cons, List.prod_cons, hh u hu, map_mul, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single_of_mem w (hl _ List.mem_cons_self)]
    · have hχ := kpSatakeEvaluation_spec (E w) (u w)
      unfold a
      rw [Function.update_self]
      cases b
      · exact (hχ j).symm
      · exact ((hu w).bound_star hχ g).2.trans (congrArg (starRingEnd ℂ) (hχ j)) |>.symm
    · intro v _ hv
      simp [a, Function.update_of_ne hv]

/-- For summable coefficients, the finite test products are absolutely
summable using unitarizability only where the coefficient is nonzero. -/
theorem summable_kpSatakeEvaluation {Y : Type} {c : Y → ℂ} (hc : Summable c)
    (u : Y → W → Eigenvalues (r + 1))
    (hu : ∀ y, c y ≠ 0 → ∀ w, KPUnitarySatakeParameter (E w) (u y w))
    (S : Finset W) (h : ∀ w, SphericalHeckeAlgebra (E w) r) :
    Summable fun y => c y * ∏ w ∈ S, kpSatakeEvaluation (E w) (u y w) (h w) := by
  let B := fun w => ∫ g, ‖h w g‖ ∂sphericalHaar (E w) r
  apply (hc.norm.mul_right (∏ w ∈ S, B w)).of_norm_bounded
  intro y
  by_cases hy : c y = 0
  · simp [hy]
  rw [norm_mul, norm_prod]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun w _ => ((hu y hy w).bound_star (kpSatakeEvaluation_spec _ _) (h w)).1)) (norm_nonneg _)

end Tests

namespace KPSphericalCuspidalFamily

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
  {n : ℕ} {e : ∀ v : HeightOneSpectrum (𝓞 K),
    FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion}
  {V : Finset (Global.FinitePlace K)} {X J : Type}

local notation "I" => KPSphericalCuspidalFamily n r e V
local notation "W" => {v // v ∉ V}
local notation "P" => (W → Eigenvalues (r + 1))
local notation "C" => PositiveRankCuspidalClass K

set_option maxHeartbeats 3200000 in
/-- Convert a comparison of spherical test products to the three word sums.
Only summability for the unweighted coefficients is needed. -/
theorem SupportedWordComparison.of_sphericalTests {L : I → X → Prop}
    {b : X → ℂ} {a : C → ℂ} {d : J → ℂ} {u : X ⊕ C ⊕ J → P}
    (hb : Summable b) (ha : Summable a) (hd : Summable d)
    (hu : ∀ k, Sum.elim b (Sum.elim a d) k ≠ 0 → ∀ w : W,
      KPUnitarySatakeParameter (padicField w.val) (u k w))
    (ht : ∀ (S : Finset W) (h : ∀ w : W, SphericalHeckeAlgebra (padicField w.val) r),
      let F := fun k => ∏ w ∈ S, kpSatakeEvaluation (padicField w.val) (u k w) (h w)
      (∑' x, b x * F (.inl x)) + (∑' j, d j * F (.inr (.inr j))) =
        ∑' A, a A * F (.inr (.inl A)))
    (hx : ∀ x, b x ≠ 0 → ∀ i, L i x ↔ u (.inl x) = i.parameters)
    (hi : ∀ i : I, a i.cusp ≠ 0 → u (.inr (.inl i.cusp)) = i.parameters)
    (hc : ∀ A, a A ≠ 0 → KPHasIsobaricParameters (V := V) (IsobaricData.ofCuspidal A)
      (u (.inr (.inl A))))
    (hj : ∀ j, d j ≠ 0 → ∃ k, k ≠ 1 ∧ ∃ f : Fin k → C,
      KPIsobaricBlockProduct (V := V) f (u (.inr (.inr j)))) :
    SupportedWordComparison L b a d u := by
  classical
  refine ⟨?_, ?_, hx, hi, hc, hj⟩
  · intro w j
    obtain ⟨B, hB⟩ := standard_bound (padicField w.val) j
    exact ⟨B, fun k hk => hB _ (hu k hk w)⟩
  intro l
  let E := fun w : W => padicField w.val
  let S := (l.map Prod.fst).toFinset
  obtain ⟨h, hh⟩ := exists_kpSphericalWordTest E l S (fun z hz => by
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨z, hz, rfl⟩))
  let F := fun k => ∏ w ∈ S, kpSatakeEvaluation (E w) (u k w) (h w)
  let c := Sum.elim b (Sum.elim a d)
  have he (k) : c k * (l.map (heckeLetters (u k))).prod = c k * F k := by
    by_cases hk : c k = 0
    · simp [hk]
    exact congrArg (c k * ·) (hh _ (hu k hk))
  have hs := summable_kpSatakeEvaluation E hb (fun x => u (.inl x))
    (fun x => hu (.inl x)) S h
  have ht' := summable_kpSatakeEvaluation E ha (fun A => u (.inr (.inl A)))
    (fun A => hu (.inr (.inl A))) S h
  have hz := summable_kpSatakeEvaluation E hd (fun j => u (.inr (.inr j)))
    (fun j => hu (.inr (.inr j))) S h
  refine ⟨_, _, hs.hasSum.congr_fun (fun x => he (.inl x)),
    ht'.hasSum.congr_fun (fun A => he (.inr (.inl A))), ?_⟩
  have hsum := ht S h
  exact (sub_eq_of_eq_add' hsum.symm) ▸ hz.hasSum.congr_fun (fun j => he (.inr (.inr j)))

end KPSphericalCuspidalFamily

end Langlands.KazhdanPatterson
