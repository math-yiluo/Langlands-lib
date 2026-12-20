import Langlands.Covering.KazhdanPatterson.KPCompactInducingAction
import Langlands.TraceFormula.LowerArchimedeanPositivityOperators

/-! # The common Hilbert space for normalized block induction at infinity -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open scoped Classical NNReal InnerProductSpace Matrix.Norms.Operator
open MeasureTheory MeasureTheory.Measure NumberField Topology

namespace Langlands.KazhdanPatterson
open Langlands.GeneralLinear Langlands.Global Langlands.Analysis
open Langlands.TraceFormula Langlands.TraceFormula.ArchimedeanUnitary
open Langlands.TraceFormula.RestrictedTensor

variable (K : Type*) [Field K] [NumberField K] {n : ℕ} (B : BlockShape n)

local notation "G" => InfiniteAdelicGL K n
local notation "Q" => B.parabolic (InfiniteAdeles K)
local notation "L" => standardInfiniteCompact K n
local notation "A" => Fin B.length → ℝ
local notation "Y" => MonoidHom.ker (kpInfiniteBlockHeight K B)

section Ambient
private local instance {R : Type*} [CommRing R] [TopologicalSpace R] (k : ℕ) :
    MeasurableSpace (GeneralLinear k R) := borel _
private local instance {R : Type*} [CommRing R] [TopologicalSpace R] (k : ℕ) :
    BorelSpace (GeneralLinear k R) := ⟨rfl⟩
private local instance (v : NumberField.InfinitePlace K) :
    LocallyCompactSpace (GeneralLinear n v.Completion) := by
  let : LocallyCompactSpace (Matrix (Fin n) (Fin n) v.Completion) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → v.Completion))
  infer_instance

/-- Unimodularity of the ambient infinite adelic general linear group. -/
theorem kpInfiniteGL_modularCharacter (g : G) : modularCharacter g = 1 := by
  let m : ∀ v : NumberField.InfinitePlace K, Measure (GeneralLinear n v.Completion) := fun _ => haar
  have : ∀ v, (m v).IsHaarMeasure := fun _ => inferInstanceAs haar.IsHaarMeasure
  let μ := infiniteAdelicProductHaar K n m
  have : μ.IsHaarMeasure := isHaarMeasure_infiniteAdelicProductHaar K n m
  have : μ.IsInvInvariant := isInvInvariant_infiniteAdelicProductHaar K n m
  have : μ.IsMulRightInvariant := inv_eq_self μ ▸ (inferInstance : μ.inv.IsMulRightInvariant)
  have hfactor (ν : Measure G) [ν.IsHaarMeasure] (hν : ν = μ) : ν.haarScalarFactor μ = 1 := by
    subst ν
    exact haarScalarFactor_self μ
  change modularCharacterFun g = 1
  rw [modularCharacterFun_eq_haarScalarFactor μ]
  exact hfactor _ (map_mul_right_eq_self μ g)

end Ambient

private local instance : SecondCountableTopology G := infiniteGL_secondCountableTopology K n
private local instance : CompactSpace L := isCompact_iff_compactSpace.mp (isCompact_standardInfiniteCompact K n)
private local instance : LocallyCompactSpace Q := (B.isClosed_parabolic _).locallyCompactSpace

variable [MeasurableSpace (InfiniteAdelicGL K n)] [BorelSpace (InfiniteAdelicGL K n)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  (ν : Measure (standardInfiniteCompact K n)) [ν.IsHaarMeasure]
  (ρ : B.parabolic (InfiniteAdeles K) →* F →L[ℂ] F)
  (hδ : ∀ p : B.parabolic (InfiniteAdeles K), modularCharacter p = (kpInfiniteBlockModulus K B p : ℝ≥0))
  (hn : ∀ p w, ‖ρ p w‖ = ‖w‖) (hc : Continuous fun x : B.parabolic (InfiniteAdeles K) × F => ρ x.1 x.2)
  (hs : ∀ t, ρ (kpInfiniteBlockSection K B t) = 1)

/-- The Hilbert space in the compact picture for the entire parameter family. -/
abbrev kpCompactBlockSpace : Submodule ℂ (Lp F 2 ν) :=
  compactInductionSpace ν (kpBlockCompactAction K B ρ)

local notation "H" => kpCompactBlockSpace K B ν ρ
local notation "J" => Submodule.subtypeL (kpCompactBlockSpace K B ν ρ)

variable {D : Type*} [Group D]

include hδ hn hc hs in
/-- The same compact realization works for every block parameter and every
finite level already acting trivially on the model. -/
theorem exists_kpCompactBlockModel :
    ∃ π : A → G →* H →L[ℂ] H, (∀ a, IsUnitaryRepresentation (π a)) ∧
      ∀ (τ : A → D →* H →L[ℂ] H) (U : Subgroup D), (∀ a (u : U), τ a u = 1) →
        HasKPNormalizedBlockOrbits K B ν ρ π τ U J := by
  let σ := kpBlockCompactAction K B ρ
  have hm (a : A) (p : Q) (v : F) : ‖kpInfiniteInducingAction K B ρ a p v‖ ^ 2 =
      (modularCharacter p : ℝ) * ‖v‖ ^ 2 :=
    (kpInfiniteInducingAction_norm_sq K B ρ hn a p v).trans
      (congrArg (fun d : ℝ≥0 => (d : ℝ) * ‖v‖ ^ 2) (hδ p).symm)
  have h (a : A) := exists_compactInductionAction ν σ (kpInfiniteBlockFactorization K B).factor
    (B.isClosed_parabolic _) (kpInfiniteGL_modularCharacter K) (hm a)
    (kpBlockCompactAction_agrees K B ρ a) (continuous_kpInfiniteInducingAction K B ρ hc a)
  choose π hp using h
  refine ⟨π, fun a => ⟨(hp a).1,(hp a).2.1⟩, fun τ U hτ => ⟨hs,fun a => ?_⟩⟩
  refine ⟨Set.range (compactSectionVector ν σ),
    (compactSectionVector_dense ν σ).mono Submodule.subset_span, ?_⟩
  rintro _ ⟨w,rfl⟩
  obtain ⟨f,hf,ht,he⟩ := (hp a).2.2 w
  refine ⟨f,?_,?_,he⟩
  · filter_upwards [compactSectionVector_ae ν σ w] with k hk using hk.trans (hf k).symm
  · have hfix : compactSectionVector ν σ w ∈ fixedSubspace ((τ a).comp U.subtype) := by
      intro u
      change τ a u (compactSectionVector ν σ w) = _
      rw [hτ]
      rfl
    rw [fixedProjection_eq_self _ hfix]
    exact ht

variable [IsProbabilityMeasure ν]
  (m : Measure (InfiniteAdelicGL K n)) [m.IsHaarMeasure]

include hδ hn hc hs in
/-- Rapid estimates for the constructed family at any level that fixes
the model, under the smoothing condition on the inducing fibre. -/
theorem exists_kpRapidCompactBlockModel
    (hf : FiniteDimensional ℂ F ∨ ∀ η : Measure Y, η.IsHaarMeasure →
      IsKPFibreSmoothing η (kpInductionFibreCoordinates (kpInfiniteBlockKernel K B)) (fun z => ρ z.val)) :
    ∃ (π : A → G →* H →L[ℂ] H) (hπ : ∀ a, IsUnitaryRepresentation (π a)),
      ∀ (τ : A → D →* H →L[ℂ] H) (U : Subgroup D), (∀ a (u : U), τ a u = 1) →
        HasKPNormalizedBlockOrbits K B ν ρ π τ U J ∧ IsKPRapidAtLevel m π hπ τ U := by
  obtain ⟨π,hπ,ho⟩ := exists_kpCompactBlockModel (D := D) K B ν ρ hδ hn hc hs
  refine ⟨π,hπ,fun τ U hu => ⟨ho τ U hu, ?_⟩⟩
  refine IsKPRapidAtLevel.of_normalizedBlocks B ν ρ π hπ τ U J (H).orthogonalProjectionOnto
    (fun _ w _ => Submodule.orthogonalProjectionOnto_mem_subspace_eq_self w) ?_
    (fun z => hn z.val) ?_ (ho τ U hu) hf
  · intro a g u
    rw [hu]
    rfl
  · intro w
    exact hc.comp (continuous_subtype_val.prodMk continuous_const)

end Langlands.KazhdanPatterson
