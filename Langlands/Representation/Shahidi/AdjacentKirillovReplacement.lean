import Langlands.Representation.Shahidi.StandardKirillovTest
import Langlands.Representation.Shahidi.AdjacentTargetSymmetry
import Langlands.Representation.Shahidi.AdjacentExchangeTruncations
import Langlands.Representation.Shahidi.EqualRankPrincipalFourier

/-! # A smooth test for the adjacent-rank stabilized target integral -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory
open scoped TensorProduct

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (m : ℕ)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2
private local instance fieldSecondCountable : SecondCountableTopology F.Carrier := (T).secondCountableTopology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel _
private local instance fieldBorel : BorelSpace F.Carrier := ⟨rfl⟩

local notation "r" => m + 1
local notation "b" => (1 + m) + 1
local notation "hr" => Nat.succ_pos m
local notation "hb" => Nat.succ_pos (1 + m)
local notation "G" => GeneralLinear (m + 1) F.Carrier
local notation "G₂" => GeneralLinear ((m + 1) + ((1 + m) + 1)) F.Carrier
local notation "Mat" => Matrix (Fin (m + 1)) (Fin ((1 + m) + 1)) F.Carrier
local notation "IMat" => Matrix (Fin ((1 + m) + 1)) (Fin (m + 1)) F.Carrier
local notation "w" => blockWeyl r b F.Carrier

private local instance matrixBorel (i j : ℕ) : BorelSpace (Matrix (Fin i) (Fin j) F.Carrier) :=
  inferInstanceAs (BorelSpace (Fin i → Fin j → F.Carrier))

variable {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  (π₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear ((1 + m) + 1) F.Carrier) V₂)
  (s : ℂ)

local notation "E" => PadicField.TopologicalData.shahidiSourceEval T hr hb s π₁ π₂
local notation "R" => PadicField.TopologicalData.shahidiSource T hr hb s π₁ π₂

open Whittaker
open scoped Pointwise

local notation "G₀" => GeneralLinear m F.Carrier
local notation "Q" => KirillovQuotient m F.Carrier
local notation "ι" => standardKirillovInclusion F m
local notation "J" => standardKirillovLevel F m
local notation "O" => standardKirillovOrbit F m
local notation "XMat" => Matrix (Fin (m + 1)) (Fin 1) F.Carrier
local notation "BMat" => Matrix (Fin (m + 1)) (Fin (m + 1)) F.Carrier
local notation "L" => adjacentExchangeColumnProduct F m
local notation "K[" j "]" => Conductor.principalLevelSubgroup F.Carrier m j

private local instance glTopologicalGroup : IsTopologicalGroup (GeneralLinear (m + 1) F.Carrier) :=
  (T).generalLinearTopologicalGroup (m + 1)

variable (ψ : UnitaryAdditiveCharacter F.Carrier) (ℓ₁ : glFunctionals ψ m π₁)
  [MeasurableSpace (KirillovQuotient m F.Carrier)] (ν : Measure (KirillovQuotient m F.Carrier))

/-- The first source vector is fixed at the indicated level and the second
vector of the pairing has prescribed Whittaker values on the smaller group. -/
def IsAdjacentKirillovTest (j : ℕ) (v t : V₁) : Prop :=
  (∀ k ∈ K[j], π₁ k v = v) ∧
  (∀ k ∈ J j, ℓ₁.val (π₁ (ι k) t) = ((ν.real (O j))⁻¹ : ℝ)) ∧
  (∀ g : G₀, (Quotient.mk _ g : Q) ∉ O j → ℓ₁.val (π₁ (ι g) t) = 0)

variable [BorelSpace (KirillovQuotient m F.Carrier)] [ν.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts ν]

set_option maxHeartbeats 4400000 in
set_option maxRecDepth 3600 in
/-- After fixing a sufficiently deep principal level, one test works on a
cofinal family of product truncations. The head lattice may be enlarged to
contain any prescribed compact set before choosing the square threshold. -/
theorem exists_adjacentKirillovReplacement
    (μI : Measure IMat) (μJ : Measure Mat) [μI.IsAddHaarMeasure] [μJ.IsAddHaarMeasure]
    (hπ₁ : IsSmooth π₁) (hπ₂ : IsSmooth π₂)
    (hcusp : IsSupercuspidal π₁) (hirr : π₁.IsIrreducible) (hℓ₁ : ℓ₁.val ≠ 0)
    (β : InvariantPositiveForm π₁) (hβ : IsStandardKirillovPairingNormalized F m π₁ ψ ℓ₁ β ν)
    (v : V₁) (ℓ₂ : V₂ →ₗ[ℂ] ℂ)
    (f : (T).ShahidiSourceSpace hr hb s π₁ π₂)
    (A : G₂ → PiTensorProduct ℂ (pairCarrier V₁ V₂))
    (hA : HasIntertwiningIntegral r b (pairRepresentation hr hb π₁ π₂) μI (E f) A)
    (y : ℂ) (hy : HasLeviSwappedJacquetIntegral m (1 + m) ψ (pairFunctional ℓ₁.val ℓ₂) μJ A y) :
    ∃ j₀ : ℕ, 0 < j₀ ∧ ∀ j : ℕ, j₀ ≤ j →
      ∃ t : V₁, IsAdjacentKirillovTest F m π₁ ψ ℓ₁ ν j v t ∧
        ∀ C : Set XMat, IsCompact C →
          ∃ P : OpenAddSubgroup XMat, IsCompact (P : Set XMat) ∧ C ⊆ (P : Set XMat) ∧
            ∀ D : Set BMat, IsCompact D →
              ∃ B : OpenAddSubgroup BMat, IsCompact (B : Set BMat) ∧ D ⊆ (B : Set BMat) ∧
                y = ∫ Y in (L P B : Set Mat), swappedJacquetIntegrand m (1 + m) ψ
                  (pairFunctional (β.toSmoothDual hπ₁ t).val ℓ₂) A Y ∂μJ := by
  obtain ⟨Γ, hΓ, L₀, hL₀, hyL⟩ := hy
  obtain ⟨j₁, hj₁, htr⟩ := exists_adjacentExchangeTruncations F m Γ hΓ
  let f' := R w f
  have hA' : HasIntertwiningIntegral r b (pairRepresentation hr hb π₁ π₂) μI (E (R w⁻¹ f')) A := by
    simpa only [f', ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
      Module.End.one_apply] using hA
  obtain ⟨j₂, _, hsrc⟩ := exists_adjacentSourceBlockFixed F m π₁ π₂ s hπ₁ v f'
  let j₀ := max (max j₁ j₂) (-(T).additiveConductor ψ).toNat
  refine ⟨j₀, hj₁.trans_le ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro j hj
  have hj' : -(j : ℤ) ≤ (T).additiveConductor ψ := by unfold j₀ at hj; omega
  have hfix := hsrc j ((le_max_right _ _).trans ((le_max_left _ _).trans hj))
  obtain ⟨t, ht, ht₀, hagree⟩ := exists_standardKirillovTest F m π₁ ψ ℓ₁ ν hℓ₁ hcusp hirr hπ₁ β hβ j hj'
  refine ⟨t, ⟨fun k hk => (hfix k hk).1, ht, ht₀⟩, ?_⟩
  intro C hC
  obtain ⟨P, hP, hCP, hB⟩ := htr j ((le_max_left _ _).trans ((le_max_left _ _).trans hj)) _ hL₀ C hC
  refine ⟨P, hP, hCP, ?_⟩
  intro D hD
  obtain ⟨B, hBc, hDB, hL, hΓL, hKL⟩ := hB D hD
  have hLc := isCompact_adjacentExchangeColumnProduct F m P B hP hBc
  let S := (J j).toSubgroup.map ι
  have hS : ∀ k ∈ S, k ∈ K[j] := by
    rintro k ⟨g, hg, rfl⟩
    exact standardKirillovInclusion_mem_principalLevel F m g hg
  have hrow : ∀ k ∈ S, ∀ i, k.val (Fin.last m) i =
      (1 : Matrix (Fin r) (Fin r) F.Carrier) (Fin.last m) i := by
    rintro k ⟨g, _, rfl⟩ i
    rw [standardKirillovInclusion_eq_mirabolicLevi, Mirabolic.levi_bottom, Matrix.one_apply]
    simp only [eq_comm]
  refine ⟨B, hBc, hDB, (hyL (L P B) hLc hL hΓL).2.symm.trans ?_⟩
  exact adjacentSwappedTruncation_replaceFunctional F m π₁ π₂ s μI μJ ψ hπ₁ hπ₂ f' A hA' S
    (fun k hk => NormalizedIntertwining.determinantNorm_eq_one_of_mem_integralSubgroup k
      (equalRankPrincipalLevel_le_integral F m j (hS k hk))) hrow
    (fun k hk => (hfix k (hS k hk)).2) (L P B) hLc (fun k hk => hKL k (hS k hk))
    ℓ₂ ℓ₁.val (β.toSmoothDual hπ₁ t).val hagree

end Langlands.Shahidi
