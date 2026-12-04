import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalDynamicWeakCasselmanCoefficient
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionRegularConstantsReduction
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionRegularDecompositionSteps
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionRegularOrdinaryLength
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.WeakJacquetPairingDiagonal

/-! # The common-Levi dynamic weak expansion from its regular Jacquet maps -/

noncomputable section

universe u uV uW uI

open AlgebraicGeometry CategoryTheory Filter Topology
open scoped CategoryTheory.MonObj NNReal TensorProduct
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.BruhatTits.DynamicUnipotentContainment Langlands.HarishChandraSchwartz

namespace Langlands.Jacquet

open Langlands.HarishChandraSchwartz.WeakExpansion

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [Smooth G.X.hom]

attribute [local instance] dynamicCasselmanIsAffine dynamicCasselmanTopology
  dynamicCasselmanT2Field dynamicCasselmanTopologicalGroup dynamicCasselmanLocallyCompact
  dynamicCasselmanNonarchimedean dynamicWeakLeviNonarchimedean dynamicWeakLeviLocallyCompact

variable (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (t : Fˣ) (ht : Tendsto (fun n : ℕ => (t : F) ^ n) atTop (𝓝 0))
  (π : SmoothRep.{0, u, uV} ℂ (RationalPoint F G.X)) (hπ : π.IsAdmissible)

set_option hygiene false in
local notation "D" => dynamicCasselmanPairingData χ t ht
set_option hygiene false in
local notation "δ" => dynamicParabolicModulus χ
set_option hygiene false in
local notation "R" => normalizedActionOfModulus π.representation (unipotentPoints χ)
  (dynamicLeviPoints χ) (dynamicLeviPoints_le_normalizer_radical χ) δ
set_option hygiene false in
local notation "L" => characterTwistedAction (smoothContragredient π.representation)
  (unipotentPoints (Dynamic.inverseCocharacter χ)) (dynamicLeviPoints χ)
  (dynamicLeviPoints_le_normalizer_oppositeRadical χ) (inverseHalfCharacter δ)⁻¹
set_option hygiene false in
local notation "j" => dynamicContractingHom χ t
set_option hygiene false in
local notation "hj" => dynamicContractingHom_mem_center χ t

/-- The actual dynamic weak constant term of one smooth matrix coefficient. -/
def dynamicWeakCoefficient (v : π) (ℓ : SmoothDual π.representation) : dynamicLeviPoints χ → ℂ :=
  weakPart j (dynamicConstantTerm χ t (fun g => smoothDualPairing π.representation ℓ
    (π.representation g v)))

variable {Branch : Type uI} [Fintype Branch] {V : Branch → Type uW} [∀ s, AddCommGroup (V s)]
  [∀ s, Module ℂ (V s)]
  (σ : ∀ s, Representation ℂ (dynamicLeviPoints χ) (V s))
  (α : ∀ s, (R).IntertwiningMap (σ s))
  (β : ∀ s, (L).IntertwiningMap (smoothContragredient (σ s)))
  (gamma : ℂ)

set_option hygiene false in
local notation "mapOrd" => (fun (v : π) (s : Branch) => α s (mk π.representation (D).Nbar v))
set_option hygiene false in
local notation "mapDual" => (fun (ℓ : SmoothDual π.representation) (s : Branch) =>
  β s (mk (smoothContragredient π.representation) (D).N ℓ))
set_option hygiene false in
local notation "term" => (fun (s : Branch) (v : π) (ℓ : SmoothDual π.representation)
  (m : dynamicLeviPoints χ) => gamma⁻¹ * (mapDual ℓ s).val (σ s m (mapOrd v s)))

include hπ in
set_option maxHeartbeats 4200000 in
/-- The regular-point weak expansion follows from the actual ordinary and
opposite Jacquet maps, the ordinary length bound and the normalized
compact-cell test for each Weyl branch. -/
theorem dynamicWeakCoefficient_eq_sum_of_JacquetMaps
    (hσ : ∀ s, IsAdmissible (σ s)) (hirr : ∀ s, (σ s).IsIrreducible)
    (hne : ∀ s s', s ≠ s' → IsEmpty ((σ s).Equiv (σ s')))
    (ψ : Branch → Multiplicative ℤ →* ℂˣ) (hψ : ∀ s n, ‖(ψ s n : ℂ)‖ = 1)
    (hscalar : ∀ s n x, σ s (j n) x = (ψ s n : ℂ) • x)
    (hα : ∀ s, α s ≠ 0) (hβ : ∀ s, β s ≠ 0) (hγ : gamma ≠ 0)
    (hlen : Module.length (MonoidAlgebra ℂ (dynamicLeviPoints χ))
      (unitaryWeightPart j hj R).toRepresentation.asModule ≤ Fintype.card Branch)
    (htest : ∀ s, ∃ ℓ : SmoothDual π.representation,
      mapDual ℓ s ≠ 0 ∧ ∀ v m, dynamicWeakCoefficient χ t π v ℓ m = term s v ℓ m)
    (v : π) (ℓ : SmoothDual π.representation) (m : dynamicLeviPoints χ) :
    dynamicWeakCoefficient χ t π v ℓ m = ∑ s, term s v ℓ m := by
  classical
  let : NonarchimedeanGroup (D).M := dynamicWeakLeviNonarchimedean χ
  let : LocallyCompactSpace (D).M := dynamicWeakLeviLocallyCompact χ
  have admissible : IsAdmissible R ∧ IsAdmissible L :=
    dynamicCasselmanNormalizedActions_isAdmissible χ t ht π hπ
  have hA : (D).Admits π.representation hπ.1 :=
    dynamicCasselmanPairingData_admits χ t ht π.representation hπ
  obtain ⟨b, hb⟩ := (D).exists_isStablePairing hA
  have hlenDual := (length_unitaryWeightPart_opposite_le D j hj π.representation π.isSmooth hA δ
    (isOpen_ker_dynamicParabolicModulus χ) admissible.1).trans hlen
  obtain ⟨e, he⟩ := exists_unitaryWeightPart_equiv_product (M := dynamicLeviPoints χ) j hj R admissible.1
    σ hirr hne ψ hψ hscalar α hα hlen
  obtain ⟨hirrDual, hneDual⟩ :=
    smoothContragredient_family_irreducible_inequivalent (M := dynamicLeviPoints χ) σ hσ hirr hne
  obtain ⟨eDual, heDual⟩ := exists_unitaryWeightPart_equiv_product (M := dynamicLeviPoints χ) j hj L admissible.2
    (fun s => smoothContragredient (σ s)) hirrDual hneDual (fun s => (ψ s)⁻¹)
    (fun s => norm_inv_character_eq_one (ψ s) (hψ s))
    (fun s => smoothContragredient_scalar j (σ s) (ψ s) (hscalar s)) β hβ hlenDual
  have hcofinal := compactOpenCofinal_of_nonarchimedean (M := dynamicLeviPoints χ)
  obtain ⟨c, hc⟩ := (D).weakJacquetPairingDiagonal π.representation δ j hj σ hcofinal hσ hirr hne
    admissible.1 admissible.2 π.isSmooth hA b hb e eDual
  have heOrd : mapOrd = (fun v => e (unitaryWeightProjection (M := dynamicLeviPoints χ) j hj R admissible.1
      (mk π.representation (D).Nbar v))) := by
    funext v s
    exact (he _ s).symm
  have heOpp : mapDual = (fun ℓ => eDual (unitaryWeightProjection (M := dynamicLeviPoints χ) j hj L admissible.2
      (mk (smoothContragredient π.representation) (D).N ℓ))) := by
    funext ℓ s
    exact (heDual _ s).symm
  have hOrd : Function.Surjective mapOrd := by
    rw [heOrd]
    exact e.surjective.comp ((unitaryWeightProjection_surjective (M := dynamicLeviPoints χ) j hj R admissible.1).comp
      (mk_surjective π.representation (D).Nbar))
  have hOpp : Function.Surjective mapDual := by
    rw [heOpp]
    exact eDual.surjective.comp ((unitaryWeightProjection_surjective (M := dynamicLeviPoints χ)
      j hj L admissible.2).comp
      (mk_surjective (smoothContragredient π.representation) (D).N))
  have hcoef (v : π) (ℓ : SmoothDual π.representation) (m : dynamicLeviPoints χ) (s : Branch) :
      (mapDual ℓ s).val (σ s m (mapOrd v s)) = gamma * term s v ℓ m := by
    change _ = gamma * (gamma⁻¹ * _)
    rw [← mul_assoc, mul_inv_cancel₀ hγ, one_mul]
  let c' : Branch → ℂ := fun s => c s * gamma
  have hsum (v : π) (ℓ : SmoothDual π.representation) (m : dynamicLeviPoints χ) :
      dynamicWeakCoefficient χ t π v ℓ m = ∑ s, c' s * term s v ℓ m := by
    have hpair : dynamicWeakCoefficient χ t π v ℓ m =
        ∑ s, c s * (mapDual ℓ s).val (σ s m (mapOrd v s)) := by
      have hf : dynamicWeakCoefficient χ t π v ℓ =
          (D).unitaryCoefficientTensorConstantTerm (ρ := π.representation) δ j hj
            admissible.1 admissible.2 b (v ⊗ₜ[ℂ] ℓ) :=
        dynamicWeakConstantTerm_eq_unitaryPairing χ t ht π hπ b hb ℓ v
      rw [heOrd, heOpp]
      exact (congrFun hf m).trans (hc v ℓ m)
    rw [hpair]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hcoef, ← mul_assoc]
  have htest' (s : Branch) : (∃ v ℓ m, term s v ℓ m ≠ 0) →
      ∃ ℓ, (∀ v m, dynamicWeakCoefficient χ t π v ℓ m = term s v ℓ m) ∧
        ∃ v m, term s v ℓ m ≠ 0 := by
    intro _
    obtain ⟨ℓ, hℓ, heq⟩ := htest s
    obtain ⟨y, hy⟩ : ∃ y, (mapDual ℓ s).val y ≠ 0 := by
      by_contra! hn
      apply hℓ
      apply Subtype.ext
      exact LinearMap.ext hn
    obtain ⟨v, hv⟩ := hOrd (Pi.single s y)
    refine ⟨ℓ, heq, v, 1, ?_⟩
    change gamma⁻¹ * (mapDual ℓ s).val (σ s 1 (mapOrd v s)) ≠ 0
    rw [congrFun hv s, Pi.single_eq_same, map_one, Module.End.one_apply]
    exact mul_ne_zero (inv_ne_zero hγ) hy
  have hc' (s : Branch) : c' s = 1 :=
    eq_one_of_decomposition_testVector hcoef hcofinal (fun s => (hσ s).1) hirr
      (g := fun m : dynamicLeviPoints χ => m) ⟨1, rfl⟩ hOrd hOpp hγ c' hsum s (htest' s)
  simpa only [hc', one_mul] using hsum v ℓ m

end Langlands.Jacquet
