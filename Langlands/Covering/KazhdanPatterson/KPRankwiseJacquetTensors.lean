import Langlands.Covering.KazhdanPatterson.KPRelativeJacquetTensorSubquotient
import Langlands.Covering.KazhdanPatterson.KPRootDataSupportMatrix
import Langlands.Covering.KazhdanPatterson.KPLeviAdmissibility
import Langlands.Covering.KazhdanPatterson.KPMultisegmentJacquetWords
import Langlands.Representation.Exponents.CuspidalInductionJacquetConstituentReduction

/-! # Weak factors of a relative Jacquet tensor -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory Aubert.General
open GeneralLinear (BlockShape)
open Geometric (BlockRefinement)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
  (K : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)

local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

variable {r : ℕ} (B : BlockShape r) (S : BlockRefinement B)
  (mᵢ : ∀ i, KPShapeComparison (K := K) (H := H) (c := c) (S i))
  (hS : ∀ i, 0 < (S i).length)
  (π : ∀ i : Fin B.length, KPFamilyRep K H c ε D (B.size i))
  (β : ∀ (i : Fin B.length) (j : Fin (S i).length), KPFamilyRep K H c ε D ((S i).size j))

local notation "C" => B.flatten S

/-- Each block Jacquet module satisfies `IsGenuineMetaplecticTensorProduct`
with its prescribed factors. -/
def HasKPRankwiseJacquetTensors : Prop :=
  ∀ i, ∃ ω : Subgroup.center (𝒢 (B.size i)).Extension →* ℂˣ,
    IsGenuineMetaplecticTensorProduct (S i) n (𝒢 (B.size i)) hn (D (B.size i)) ε
      (fun j => K ((S i).size j)) H c (mᵢ i) hA (fun j => D ((S i).size j)) (hS i)
      (β i) ω ((kpNormalizedJacquet (𝒢 (B.size i)) (D (B.size i)) hn ε (S i)).obj (π i))

set_option maxHeartbeats 4500000 in
/-- For a genuine source tensor on a nonempty shape and nonempty refinements,
assume cochain-one comparisons and weak uniqueness of tensor factors.
If the relative Jacquet module has length one and each block Jacquet module
is a genuine tensor with prescribed irreducible factors, then the relative
Jacquet module has a genuine tensor presentation on the flattening with
the prescribed weak classes. -/
theorem exists_genuineTensor_refinedJacquet_of_rankwise
    (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (m : KPShapeComparison (K := K) (H := H) (c := c) B)
    (m₀ : KPShapeComparison (K := K) (H := H) (c := c) C)
    (hB : 0 < B.length) (hC : 0 < (C).length)
    (hm : ∀ g, m.cochain g = 1) (hmᵢ : ∀ i g, (mᵢ i).cochain g = 1)
    (hm₀ : ∀ g, m₀.cochain g = 1)
    (τ : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε B)
    (ω : Subgroup.center (𝒢 r).Extension →* ℂˣ)
    (hτ : IsGenuineMetaplecticTensorProduct B n (𝒢 r) hn (D r) ε
      (fun i => K (B.size i)) H c m hA (fun i => D (B.size i)) hB π ω τ)
    (hβ : ∀ i j, letI := (D ((S i).size j)).topology; (β i j).obj.IsIrreducible)
    (hblock : HasKPRankwiseJacquetTensors hn K H c D ε hA B S mᵢ hS π β)
    (hlen : letI := (D r).topology
      repLength ((refinedCoveredFineJacquetFunctor B S (𝒢 r) (D r) hn).obj τ.obj).representation =
        1) :
    ∃ (X : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε C)
      (α : ∀ k : Fin (C).length, KPFamilyRep K H c ε D ((C).size k))
      (hα : ∀ k, letI := (D ((C).size k)).topology; (α k).obj.IsIrreducible)
      (ω₀ : Subgroup.center (𝒢 r).Extension →* ℂˣ),
      (letI := (D r).topology;
        Nonempty ((refinedCoveredFineJacquetFunctor B S (𝒢 r) (D r) hn).obj τ.obj ≅ X.obj)) ∧
      IsGenuineMetaplecticTensorProduct C n (𝒢 r) hn (D r) ε
        (fun k => K ((C).size k)) H c m₀ hA (fun k => D ((C).size k)) hC α ω₀ X ∧
      ∀ (i : Fin B.length) (j : Fin (S i).length),
        kpWeakClassOf hn K H c D ε (α (B.flattenBlockEquiv S ⟨i, j⟩)) (hα _) =
          kpWeakClassOf hn K H c D ε (β i j) (hβ i j) := by
  let _ : TopologicalSpace (𝒢 r).Extension := (D r).topology
  let J := (refinedCoveredFineJacquetFunctor B S (𝒢 r) (D r) hn).obj τ.obj
  let X : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε C :=
    ⟨J, genuineSmoothProperty_refinedCoveredFineJacquet (𝒢 r) (D r) hn ε B S τ⟩
  have hX : X.obj.IsIrreducible := repLength_eq_one_iff.mp hlen
  have hXa := leviPreimage_isAdmissible_of_isIrreducible (𝒢 r) (D r) hn C X.obj hX
  have hid : (𝟙 X.obj) ≠ 0 := by
    intro h
    obtain ⟨v, hv⟩ := FiniteIndexRestriction.exists_ne_zero _ hX
    exact hv (congrArg (fun φ : X.obj ⟶ X.obj => SmoothRep.hom φ v) h)
  have hY (i : Fin B.length) : letI := (D (B.size i)).topology
      ((kpNormalizedJacquet (𝒢 (B.size i)) (D (B.size i)) hn ε (S i)).obj
        (π i)).obj.HasFiniteLength := by
    let _ : TopologicalSpace (𝒢 (B.size i)).Extension := (D (B.size i)).topology
    obtain ⟨_, hi⟩ := hblock i
    exact SmoothRep.hasFiniteLength_of_isIrreducible hi.1
  have hadm (i : Fin B.length) : letI := (D (B.size i)).topology
      ∀ Z : SmoothRep.{0, u, u} ℂ (leviPreimage (S i) (𝒢 (B.size i))),
        Z.IsIrreducible → Z.IsAdmissible :=
    leviPreimage_isAdmissible_of_isIrreducible (𝒢 (B.size i)) (D (B.size i)) hn (S i)
  obtain ⟨α, ω₀, Z, ωᵢ, hα, hXmtp, hZ⟩ :=
    exists_isGenuineMetaplecticTensorProduct_of_refinedCoveredJacquet_quotient B S K hn H c ε D
      m hB π τ mᵢ m₀ hS hC hm hmᵢ hm₀ ω hτ hY hadm X hX hXa (𝟙 X.obj) hid
  refine ⟨X, α, hα, ω₀, ⟨Iso.refl _⟩, hXmtp, ?_⟩
  intro i j
  let _ : TopologicalSpace (𝒢 (B.size i)).Extension := (D (B.size i)).topology
  obtain ⟨ω', hβmtp⟩ := hblock i
  obtain ⟨hZsub, hZmtp⟩ := hZ i
  obtain ⟨e⟩ := CuspidalInductionConstituent.nonempty_equiv_of_isSubquotient hβmtp.1 hZmtp.1
    (SmoothRep.isSubquotient_iff_representation.mp hZsub)
  have hZmtp' := IsGenuineMetaplecticTensorProduct.of_iso
    (i := ObjectProperty.isoMk _ (SmoothRep.mkIso e)) (h := hZmtp)
  have hαij := isIrreducible_nestedRankRep B S K H c ε D α hα i
  have hclass := hfac (S i) (hS i) (mᵢ i) (mᵢ i)
    (nestedRankRep B S K H c ε D α i) (β i) hαij (hβ i) (ωᵢ i) ω' _
    hZmtp' hβmtp j
  exact (kpWeakClassOf_congr (B.flatten_size_flattenBlockEquiv S ⟨i, j⟩)
    (nestedRankRep_heq B S K H c ε D α i j).symm (hα _) (hαij j)).trans hclass

end Langlands.KazhdanPatterson
