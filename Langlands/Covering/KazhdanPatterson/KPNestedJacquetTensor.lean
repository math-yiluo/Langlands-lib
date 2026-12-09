import Langlands.Covering.KazhdanPatterson.KPMultisegmentJacquetWords
import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductBlockIso
import Langlands.Covering.KazhdanPatterson.KPJacquetFiniteLength
import Langlands.Covering.KazhdanPatterson.KPSegmentSingletonCommutation

/-! # Jacquet modules of the factors of a metaplectic tensor product

If the refined Jacquet module of a metaplectic tensor product is irreducible and is itself a
metaplectic tensor product, then the Jacquet modules of the factors are metaplectic tensor
products of the corresponding subfamilies. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open GeneralLinear (BlockShape)
open Geometric (BlockRefinement)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe u

/-- In `ℕ∞`, a factor of a product equal to `1` is `1`. -/
theorem enat_eq_one_of_mul_eq_one {a b : ℕ∞} (h : a * b = 1) : a = 1 := by
  have hb : b ≠ 0 := by
    rintro rfl
    rw [mul_zero] at h
    exact zero_ne_one h
  have ha : a ≠ 0 := by
    rintro rfl
    rw [zero_mul] at h
    exact zero_ne_one h
  induction a using ENat.recTopCoe with
  | top =>
    rw [ENat.top_mul hb] at h
    exact absurd h (by simp)
  | coe m =>
    induction b using ENat.recTopCoe with
    | top =>
      rw [ENat.mul_top ha] at h
      exact absurd h (by simp)
    | coe k =>
      have h' : m * k = 1 := by exact_mod_cast h
      exact_mod_cast Nat.eq_one_of_mul_eq_one_right h'

/-- If a finite product of elements of `ℕ∞` is `1`, every factor is `1`. -/
theorem enat_eq_one_of_prod_eq_one {ι : Type*} [Fintype ι] {f : ι → ℕ∞}
    (h : ∏ i, f i = 1) (i : ι) : f i = 1 := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)] at h
  exact enat_eq_one_of_mul_eq_one h

section Family

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "𝒢" => fun s : ℕ => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

set_option maxHeartbeats 4000000 in
/-- **Factors of a metaplectic tensor product with a tensor refined Jacquet module.** Assume that
the weak classes of the factors of a metaplectic tensor product are determined by the
representation (`hfac`), and fix comparison data for all block shapes with trivial cochains
(`hmap`, `hcochain`). Let `τ` be a metaplectic tensor product of irreducible `π i` on the covered
Levi of `B`, and let `S` refine `B`. Assume that the length of the refined Jacquet module of `τ`
along `S` is the product of the
lengths of the Jacquet modules of the `π i` along the `S i` (Kaplan, Lapid and Zou, Proposition
5.1), and that this refined Jacquet module is isomorphic to a metaplectic tensor product `X` of
irreducible `lamC k`. Then for every block `i` the Jacquet module of `π i` along `S i` is a
metaplectic tensor product of the members of `lamC` in the subblocks of `i`. -/
theorem kpNestedJacquet_isGenuineMetaplecticTensorProduct
    (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (hmap : ∀ s, 0 < s → ∀ C : BlockShape s, KPShapeComparison (K := K) (H := H) (c := c) C)
    (hcochain : ∀ s (hs : 0 < s) (C : BlockShape s) g, (hmap s hs C).cochain g = 1)
    {r : ℕ} (hr : 0 < r) (B : BlockShape r) (hB : 0 < B.length) (S : BlockRefinement B)
    (hS : ∀ i, 0 < (S i).length) (hC : 0 < (B.flatten S).length)
    (π : ∀ i : Fin B.length,
      KPGenuineSmoothRep.{u, u} (𝒢 (B.size i)) (D (B.size i)).topology ε)
    (hπ : ∀ i, letI := (D (B.size i)).topology; (π i).obj.IsIrreducible)
    (mB : KPShapeComparison (K := K) (H := H) (c := c) B)
    (ω : Subgroup.center (𝒢 r).Extension →* ℂˣ)
    (τ : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε B)
    (hτ : IsGenuineMetaplecticTensorProduct B n (𝒢 r) hn (D r) ε
      (fun i => K (B.size i)) H c mB hA (fun i => D (B.size i)) hB π ω τ)
    (hL : (letI := (D r).topology;
        repLength ((refinedCoveredFineJacquetFunctor B S (𝒢 r) (D r) hn).obj
          τ.obj).representation) =
        ∏ i : Fin B.length, (letI := (D (B.size i)).topology;
          repLength ((kpNormalizedJacquet (𝒢 (B.size i)) (D (B.size i)) hn ε (S i)).obj
            (π i)).obj.representation))
    (lamC : ∀ k : Fin (B.flatten S).length, KPFamilyRep K H c ε D ((B.flatten S).size k))
    (hlamC : ∀ k, letI := (D ((B.flatten S).size k)).topology; (lamC k).obj.IsIrreducible)
    (mC : KPShapeComparison (K := K) (H := H) (c := c) (B.flatten S))
    (ωC : Subgroup.center (𝒢 r).Extension →* ℂˣ)
    (X : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε (B.flatten S))
    (hX : IsGenuineMetaplecticTensorProduct (B.flatten S) n (𝒢 r) hn (D r) ε
      (fun k => K ((B.flatten S).size k)) H c mC hA (fun k => D ((B.flatten S).size k)) hC
      lamC ωC X)
    (eX : letI := (D r).topology;
      (refinedCoveredFineJacquetFunctor.{u, u} B S (𝒢 r) (D r) hn).obj τ.obj ≅ X.obj)
    (i : Fin B.length) (mᵢ : KPShapeComparison (K := K) (H := H) (c := c) (S i)) :
    ∃ ωᵢ : Subgroup.center (𝒢 (B.size i)).Extension →* ℂˣ,
      IsGenuineMetaplecticTensorProduct (S i) n (𝒢 (B.size i)) hn (D (B.size i)) ε
        (fun j => K ((S i).size j)) H c mᵢ hA (fun j => D ((S i).size j)) (hS i)
        (nestedRankRep B S K H c ε D lamC i) ωᵢ
        ((kpNormalizedJacquet (𝒢 (B.size i)) (D (B.size i)) hn ε (S i)).obj (π i)) := by
  classical
  let : TopologicalSpace (𝒢 r).Extension := (D r).topology
  have hτ' := (isGenuineMetaplecticTensorProduct_iff_of_comparison (e := n) (he := hn)
    (hexp := hA) (hB := hB) (m := mB) (m' := hmap r hr B) (π := π) (ω := ω)
    (τ := τ)).mp hτ
  have hY : ∀ i, letI := (D (B.size i)).topology
      ((kpNormalizedJacquet (𝒢 (B.size i)) (D (B.size i)) hn ε (S i)).obj
        (π i)).obj.HasFiniteLength := fun i =>
    kpNormalizedJacquet_hasFiniteLength_of_isIrreducible (𝒢 (B.size i)) (D (B.size i)) hn ε
      (S i) (π i) (hπ i)
  have hadm : ∀ i, letI := (D (B.size i)).topology
      ∀ Z : SmoothRep.{0, u, u} ℂ (leviPreimage (S i) (𝒢 (B.size i))),
        Z.IsIrreducible → Z.IsAdmissible := fun i =>
    leviPreimage_isAdmissible_of_isIrreducible (𝒢 (B.size i)) (D (B.size i)) hn (S i)
  have hXa : X.obj.IsAdmissible :=
    leviPreimage_isAdmissible_of_isIrreducible (𝒢 r) (D r) hn _ X.obj hX.1
  have : X.obj.representation.IsIrreducible := hX.1
  have hXne : Nontrivial X.obj := CuspidalSupport.nontrivial_of_isIrreducible X.obj.representation
  have hφ : eX.hom ≠ 0 := by
    intro h0
    obtain ⟨v, hv⟩ := exists_ne (0 : X.obj)
    apply hv
    have h1 : SmoothRep.hom (eX.inv ≫ eX.hom) v = v := by rw [Iso.inv_hom_id]; rfl
    rw [h0, Limits.comp_zero] at h1
    exact h1.symm
  obtain ⟨α', ω₀, Z, ωᵢ, hα', hXα', hZ⟩ :=
    exists_isGenuineMetaplecticTensorProduct_of_refinedCoveredJacquet_quotient B S K hn H c ε D
      (hmap r hr B) hB π τ (fun i => hmap _ (B.positive i) (S i)) (hmap r hr _) hS hC
      (hcochain r hr B) (fun i => hcochain _ (B.positive i) (S i)) (hcochain r hr _) ω hτ' hY
      hadm X hX.1 hXa eX.hom hφ
  -- the Jacquet module of `π i` has length one
  have hJirr : ((refinedCoveredFineJacquetFunctor B S (𝒢 r) (D r) hn).obj τ.obj).IsIrreducible :=
    SmoothRep.isIrreducible_of_iso eX.symm hX.1
  have h1 := hL.symm.trans (repLength_eq_one_iff.mpr hJirr)
  let _ : TopologicalSpace (𝒢 (B.size i)).Extension := (D (B.size i)).topology
  have hJi : ((kpNormalizedJacquet (𝒢 (B.size i)) (D (B.size i)) hn ε (S i)).obj
      (π i)).obj.IsIrreducible :=
    repLength_eq_one_iff.mp (enat_eq_one_of_prod_eq_one h1 i)
  obtain ⟨hZsub, hZmtp⟩ := hZ i
  obtain ⟨e⟩ := CuspidalInductionConstituent.nonempty_equiv_of_isSubquotient hJi hZmtp.1
    (SmoothRep.isSubquotient_iff_representation.mp hZsub)
  have hZmtp' := IsGenuineMetaplecticTensorProduct.of_iso
    (i := ObjectProperty.isoMk _ (SmoothRep.mkIso e)) (h := hZmtp)
  -- the factors in block `i` are weakly equivalent to the members of `lamC`
  have hcl := hfac _ hC mC (hmap r hr _) lamC α' hlamC hα' ωC ω₀ X hX hXα'
  have hw : ∀ j : Fin (S i).length, letI := (D ((S i).size j)).topology
      IsKPWeaklyEquivalent (inl (𝒢 ((S i).size j))) (projection (𝒢 ((S i).size j)))
        (D ((S i).size j)).continuous_projection (projection_inl (𝒢 ((S i).size j))) n hn ε
        (nestedRankRep B S K H c ε D α' i j) (nestedRankRep B S K H c ε D lamC i j) := by
    intro j
    have h₁ := kpWeakClassOf_congr (hn := hn) (B.flatten_size_flattenBlockEquiv S ⟨i, j⟩)
      (nestedRankRep_heq B S K H c ε D α' i j).symm (hα' _)
      (isIrreducible_nestedRankRep _ _ K H c ε D α' hα' i j)
    have h₂ := kpWeakClassOf_congr (hn := hn) (B.flatten_size_flattenBlockEquiv S ⟨i, j⟩)
      (nestedRankRep_heq B S K H c ε D lamC i j).symm (hlamC _)
      (isIrreducible_nestedRankRep _ _ K H c ε D lamC hlamC i j)
    exact (kpWeakClassOf_eq_iff (hn := hn)
      (isIrreducible_nestedRankRep _ _ K H c ε D α' hα' i j)
      (isIrreducible_nestedRankRep _ _ K H c ε D lamC hlamC i j)).mp
      (h₁.symm.trans ((hcl _).symm.trans h₂))
  have hfinal := IsGenuineMetaplecticTensorProduct.of_block_weakEquivalences _ _ _ _ _ _ _ _ _ _ _ _ _
    hw hZmtp'
  exact ⟨ωᵢ i, (isGenuineMetaplecticTensorProduct_iff_of_comparison (e := n) (he := hn)
    (hexp := hA) (hB := hS i) (m := hmap _ (B.positive i) (S i)) (m' := mᵢ)
    (π := nestedRankRep B S K H c ε D lamC i) (ω := ωᵢ i) (τ := _)).mp hfinal⟩

end Family

end Langlands.KazhdanPatterson
