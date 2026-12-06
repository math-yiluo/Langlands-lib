import Langlands.Covering.KazhdanPatterson.KPMultisegmentJacquetWords
import Langlands.Covering.KazhdanPatterson.RefinedCoveredTensorQuotient
import Langlands.Covering.KazhdanPatterson.CoverParabolicStagesProof
import Langlands.Covering.KazhdanPatterson.KPLeviSocleDetection
import Langlands.Covering.KazhdanPatterson.KPJacquetFiniteLength
import Langlands.Covering.KazhdanPatterson.CoverCuspidalSplittingProof
import Langlands.Covering.KazhdanPatterson.KPJacquetInductionCount
import Langlands.Representation.Classification.LeftCuspidalDerivative.Comparison
import Langlands.Representation.Exponents.WeylBranchPiecesSubquotient

/-! # Recognition of the cuspidal word of a product of segment representations -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory Aubert.General
open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open Geometric (BlockRefinement blockIndex)
open NormalizedTwoCocycle.Extension (inl projection)
open Langlands.Combinatorics (IsWordInterleaving)

attribute [local instance] trivialCoefficientAction

universe u

section OneCover

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- **A cuspidal quotient passes to a larger representation.** Let `Y ↪ Y'` be representations
of the whole cover, read on the standard covered Levi of all roots, and let `ρ` be an
irreducible cuspidal representation of the standard covered Levi of `I`. If the normalized
Jacquet module of `Y` along `I` has a nonzero morphism to `ρ` and the Jacquet module of `Y'`
has finite length, then the Jacquet module of `Y'` maps onto `ρ`. -/
theorem exists_surjective_kpLeviJacquet_of_injective (I : Finset (Fin (r - 1)))
    {Y Y' : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ Finset.univ)}
    (i : letI := D.topology; Y ⟶ Y')
    (hi : letI := D.topology; Function.Injective (SmoothRep.hom i))
    (ρ : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (hρ : letI := D.topology; ρ.IsIrreducible) (hc : IsKPStandardCuspidal σ D hn I ρ)
    (p : letI := D.topology; (kpLeviJacquet.{u, u} σ D hn (Finset.subset_univ I)).obj Y ⟶ ρ)
    (hp : p ≠ 0)
    (hfin : letI := D.topology
      ((kpLeviJacquet.{u, u} σ D hn (Finset.subset_univ I)).obj Y').HasFiniteLength) :
    letI := D.topology
    ∃ q : (kpLeviJacquet.{u, u} σ D hn (Finset.subset_univ I)).obj Y' ⟶ ρ,
      Function.Surjective (SmoothRep.hom q) := by
  let _ : TopologicalSpace σ.Extension := D.topology
  have hJac := kpLeviJacquet_mapsShortExactIntertwiners σ D hn (Finset.subset_univ I)
    ((kpLeviParabolicGeometry F r n σ D hn).2.1 I Finset.univ (Finset.subset_univ I))
  have hj := ExactSmoothTransport.map_injective _ hJac i hi
  let _ : ρ.representation.IsIrreducible := hρ
  have hp0 : SmoothRep.hom p ≠ 0 := by
    intro h
    apply hp
    apply SmoothRep.hom_ext'
    rw [h]
    rfl
  have hps := (Representation.IsIrreducible.surjective_or_eq_zero (SmoothRep.hom p)).resolve_right
    hp0
  have hsub : SmoothRep.IsSubquotient ρ
      ((kpLeviJacquet.{u, u} σ D hn (Finset.subset_univ I)).obj Y') :=
    SmoothRep.isSubquotient_iff_representation.mpr
      ((Classification.LeftCuspidalDerivative.isSubquotient_of_injective _ hj).trans
        (WeylBranchPieces.IsSubquotient.of_surjective _ hps))
  exact exists_surjective_of_isSubquotient_kpLevi σ D hn I _ ρ hfin hρ hc hsub

end OneCover

/-- Listing a function on the positions of a flattened shape in their order is listing it
block after block. -/
theorem ofFn_comp_flattenBlockEquiv_symm {α : Type*} {r : ℕ} (B : BlockShape r)
    (S : BlockRefinement B) (g : (Σ i : Fin B.length, Fin (S i).length) → α) :
    (List.ofFn fun k => g ((B.flattenBlockEquiv S).symm k)) =
      (List.ofFn fun i => List.ofFn fun j => g ⟨i, j⟩).flatten := by
  classical
  let e := B.flattenBlockEquiv S
  let R : (Σ i : Fin B.length, Fin (S i).length) → (Σ i : Fin B.length, Fin (S i).length) →
      Prop := fun a b => e a < e b
  have hkey : (List.ofFn fun k => e.symm k) =
      (List.ofFn fun i => List.ofFn fun j => (⟨i, j⟩ : Σ i : Fin B.length, Fin (S i).length)).flatten := by
    have h1 : (List.ofFn fun k => e.symm k).Pairwise R := by
      rw [List.pairwise_ofFn]
      intro i j hij
      change e (e.symm i) < e (e.symm j)
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hij
    have h2 : (List.ofFn fun i => List.ofFn fun j =>
        (⟨i, j⟩ : Σ i : Fin B.length, Fin (S i).length)).flatten.Pairwise R := by
      rw [List.pairwise_flatten]
      refine ⟨?_, ?_⟩
      · intro l hl
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
        rw [List.pairwise_ofFn]
        intro j j' hjj'
        exact (B.flattenBlockEquiv_lt_iff S _ _).mpr (Or.inr ⟨rfl, hjj'⟩)
      · rw [List.pairwise_ofFn]
        intro i i' hii' x hx y hy
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
        obtain ⟨j', rfl⟩ := List.mem_ofFn.mp hy
        exact (B.flattenBlockEquiv_lt_iff S _ _).mpr (Or.inl hii')
    have hn1 : (List.ofFn fun k => e.symm k).Nodup := by
      change List.Pairwise (· ≠ ·) _
      refine h1.imp ?_
      intro a b h hab
      subst hab
      exact lt_irrefl _ h
    have hn2 : (List.ofFn fun i => List.ofFn fun j =>
        (⟨i, j⟩ : Σ i : Fin B.length, Fin (S i).length)).flatten.Nodup := by
      change List.Pairwise (· ≠ ·) _
      refine h2.imp ?_
      intro a b h hab
      subst hab
      exact lt_irrefl _ h
    refine List.Perm.eq_of_pairwise (le := R)
      (fun _ _ _ _ hab hba => absurd hba (lt_asymm hab)) h1 h2 ?_
    refine (List.perm_ext_iff_of_nodup hn1 hn2).2 fun x => ?_
    constructor
    · intro _
      rw [List.mem_flatten]
      exact ⟨_, List.mem_ofFn.mpr ⟨x.1, rfl⟩, List.mem_ofFn.mpr ⟨x.2, rfl⟩⟩
    · intro _
      exact List.mem_ofFn.mpr ⟨e x, e.symm_apply_apply x⟩
  have h := congrArg (List.map g) hkey
  rw [List.map_ofFn, List.map_flatten, List.map_ofFn] at h
  simpa only [Function.comp_def, List.map_ofFn] using h

section Family

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "𝒢" => fun s : ℕ => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

namespace KPMultisegmentOrdering

/-- The entry of `d.cuspidalFactors` at the `j`-th subblock of block `i` is the `j`-th member of
the `i`-th segment. -/
theorem cuspidalFamily_heq {r : ℕ} (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r)
    (i : Fin d.length) (j : Fin (d.segments i).val.length) :
    HEq (d.cuspidalFactors (d.shape.flattenBlockEquiv d.cuspidalRefinement ⟨i, j⟩))
      ((d.segments i).val.member j) := by
  have h := (d.shape.flattenBlockEquiv d.cuspidalRefinement).symm_apply_apply ⟨i, j⟩
  have h2 := congr_arg_heq (fun q : (Σ i, Fin (d.cuspidalRefinement i).length) =>
    (d.segments q.1).val.factors q.2) h
  exact_conv h2

/-- The entries of `d.cuspidalFactors` in the subblocks of block `i` are the factors of the `i`-th
segment. -/
theorem nestedRankRep_cuspidalFamily {r : ℕ}
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r) (i : Fin d.length) :
    nestedRankRep d.shape d.cuspidalRefinement K H c ε D d.cuspidalFactors i =
      (d.segments i).val.factors := by
  funext j
  exact eq_of_heq ((nestedRankRep_heq d.shape d.cuspidalRefinement K H c ε D _ i j).trans
    (d.cuspidalFamily_heq i j))

set_option maxHeartbeats 4000000 in
/-- **A product of segment socles embeds in a cuspidal induction.** Assume the pairing and
cocycle identities `hskew`, `hrad`, `hdiag` and shape comparisons `hmap` with trivial cochains.
Let `d` be an ordering of positive rank `r` whose cuspidal shape has at least one block, let `P`
be the product `Z(Δ₁) × ⋯ × Z(Δₖ)` along `d` for the central character `ω`, and let `I` be a root
subset, contained in the root subset of `d.shape`, whose shape is the cuspidal shape of `d`. Then some metaplectic tensor product `X` of the
members of the segments of `d` (`d.cuspidalFactors`) on the cuspidal shape has the following
property: `P`, read on the whole covered group, embeds in the normalized induction from the
standard covered Levi of `I` of the reading of `X`. -/
theorem exists_injective_kpLeviInduction_of_isSocleProduct
    (hskew : ∀ x y : Fˣ, H y x = (H x y)⁻¹)
    (hrad : ∀ x : Fˣ, (∀ y, H x y = 1) ↔ ∃ z, z ^ n = x)
    (hdiag : ∀ k (t v : Fin k → Fˣ),
      (𝒢 k) (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hmap : ∀ s, 0 < s → ∀ C : BlockShape s, KPShapeComparison (K := K) (H := H) (c := c) C)
    (hcochain : ∀ s (hs : 0 < s) (C : BlockShape s) g, (hmap s hs C).cochain g = 1)
    {r : ℕ} (hr : 0 < r) (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r)
    (I : Finset (Fin (r - 1))) (hI : kpRootShape r I = d.shape.flatten d.cuspidalRefinement)
    (hIJ : I ⊆ BlockShape.leviRootSubsetEquiv r d.shape)
    (hC : 0 < (d.shape.flatten d.cuspidalRefinement).length)
    (ω : Subgroup.center (𝒢 r).Extension →* ℂˣ)
    (P : KPGenuineSmoothRep.{u, u} (𝒢 r) (D r).topology ε) (hP : d.IsSocleProduct ω P) :
    ∃ X : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε
        (d.shape.flatten d.cuspidalRefinement),
      IsGenuineMetaplecticTensorProduct (d.shape.flatten d.cuspidalRefinement) n (𝒢 r) hn (D r) ε
        (fun k => K ((d.shape.flatten d.cuspidalRefinement).size k)) H c
        (hmap r hr (d.shape.flatten d.cuspidalRefinement)) hA
        (fun k => D ((d.shape.flatten d.cuspidalRefinement).size k)) hC d.cuspidalFactors ω X ∧
      (letI := (D r).topology
       ∃ g : SmoothRep.pullback (kpWholeLeviEquiv (𝒢 r) (D r)) P.obj ⟶
          (kpLeviInduction.{u, u} (𝒢 r) (D r) hn (Finset.subset_univ I)).obj
            (SmoothRep.pullback (kpShapeLeviEquiv (𝒢 r) (D r) I hI) X.obj),
        Function.Injective (SmoothRep.hom g)) := by
  classical
  let _ : TopologicalSpace (𝒢 r).Extension := (D r).topology
  let _ : IsTopologicalGroup (𝒢 r).Extension := (D r).isTopologicalGroup
  obtain ⟨hpos, πs, hπs, mB, τB, hτB, ⟨eP⟩⟩ | ⟨h0, _⟩ := hP
  swap
  · exfalso
    have : IsEmpty (Fin d.shape.length) := by
      change IsEmpty (Fin d.length)
      rw [h0]
      infer_instance
    have h := d.shape.sum_eq
    rw [Finset.univ_eq_empty, Finset.sum_empty] at h
    exact hr.ne' h.symm
  have hτB' := (isGenuineMetaplecticTensorProduct_iff_of_comparison (e := n) (he := hn)
    (hexp := hA) (hB := hpos) (m := mB) (m' := hmap r hr d.shape) (π := πs) (ω := ω)
    (τ := τB)).mp hτB
  have hS : ∀ i, 0 < (d.cuspidalRefinement i).length := fun i => (d.segments i).val.length_pos
  choose ωs hωs using hπs
  have hπirr : ∀ i, letI := (D (d.shape.size i)).topology; (πs i).obj.IsIrreducible := by
    intro i
    obtain ⟨_, _, _, hsoc⟩ := hωs i
    exact hsoc.1
  have hInner : ∀ i, IsGenuineMetaplecticTensorProduct (d.cuspidalRefinement i) n
      (𝒢 (d.shape.size i)) hn (D (d.shape.size i)) ε
      (fun j => K ((d.cuspidalRefinement i).size j)) H c
      (hmap _ (d.shape.positive i) (d.cuspidalRefinement i)) hA
      (fun j => D ((d.cuspidalRefinement i).size j)) (hS i)
      (nestedRankRep d.shape d.cuspidalRefinement K H c ε D d.cuspidalFactors i) (ωs i)
      (letI := (D (d.shape.size i)).topology
       (kpNormalizedJacquet (𝒢 (d.shape.size i)) (D (d.shape.size i)) hn ε
        (d.cuspidalRefinement i)).obj (πs i)) := by
    intro i
    rw [d.nestedRankRep_cuspidalFamily i]
    exact KPCuspidalSegment.isGenuineMetaplecticTensorProduct_socleJacquet hskew hrad hdiag hmap
      (d.segments i) (ωs i) (πs i) (hωs i) (hmap _ (d.shape.positive i) (d.cuspidalRefinement i))
  obtain ⟨X, f, hX, hf⟩ := exists_refinedCoveredInduction_tensor_embedding d.shape
    d.cuspidalRefinement K hn H c ε D (hmap r hr d.shape)
    (fun i => hmap _ (d.shape.positive i) (d.cuspidalRefinement i)) (hmap r hr _) hpos hS hC πs
    τB d.cuspidalFactors (hcochain r hr d.shape)
    (fun i => hcochain _ (d.shape.positive i) (d.cuspidalRefinement i)) (hcochain r hr _) ω
    hπirr hτB' ωs hInner
  refine ⟨X, hX, ?_⟩
  let J := BlockShape.leviRootSubsetEquiv r d.shape
  have hJ : kpRootShape r J = d.shape := kpRootShape_leviRootSubsetEquiv _ _
  let k := kpWholeLeviEquiv (𝒢 r) (D r)
  let eP' : SmoothRep.pullback k P.obj ≅
      SmoothRep.pullback k ((kpNormalizedInduction (𝒢 r) (D r) hn ε d.shape).obj τB).obj :=
    (SmoothRep.pullbackFunctor k).mapIso ((ObjectProperty.ι _).mapIso eP)
  let iB := kpNormalizedInductionShapeIso (𝒢 r) (D r) hn ε J hJ τB
  let fJ := (SmoothRep.pullbackFunctor (kpShapeLeviEquiv (𝒢 r) (D r) J hJ)).map f
  let RI := refinedCoveredInductionKPLeviIso (𝒢 r) (D r) hn d.shape d.cuspidalRefinement hIJ hI hJ
    X.obj
  have hg1 : Function.Injective (SmoothRep.hom (fJ ≫ RI.hom)) :=
    (SmoothRep.hom_hom_injective RI).comp hf
  have hInd := kpLeviInduction_mapsShortExactIntertwiners (𝒢 r) (D r) hn (Finset.subset_univ J)
    ((kpLeviParabolicGeometry F r n (𝒢 r) (D r) hn).2.2.1 J Finset.univ (Finset.subset_univ J))
  obtain ⟨st⟩ := (kpLeviParabolicStages F r n (𝒢 r) (D r) hn).2 I J Finset.univ hIJ
    (Finset.subset_univ J)
  let X_I := SmoothRep.pullback (kpShapeLeviEquiv (𝒢 r) (D r) I hI) X.obj
  refine ⟨eP'.hom ≫ iB.hom ≫
    (kpLeviInduction.{u, u} (𝒢 r) (D r) hn (Finset.subset_univ J)).map (fJ ≫ RI.hom) ≫
    (st.app X_I).hom, ?_⟩
  exact (SmoothRep.hom_hom_injective (st.app X_I)).comp
    ((ExactSmoothTransport.map_injective _ hInd _ hg1).comp
      ((SmoothRep.hom_hom_injective iB).comp (SmoothRep.hom_hom_injective eP')))

/-- Every member of a cuspidal segment is quasicuspidal. -/
theorem _root_.Langlands.KazhdanPatterson.KPCuspidalSegment.member_isKPQuasicuspidal
    (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) (i : ℕ) :
    letI := (D Δ.val.rank).topology
    IsKPQuasicuspidal (𝒢 Δ.val.rank) (D Δ.val.rank) hn (Δ.val.member i).obj.representation := by
  obtain ⟨Δ₀, ⟨_, hquasi⟩, _⟩ := Δ
  exact KPSegment.member_quasicuspidal (hn := hn) (Δ := Δ₀) (hΔ := hquasi) i

/-- The members of the segments of `d` are irreducible. -/
theorem cuspidalFamily_isIrreducible {r : ℕ} (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r)
    (k : Fin d.cuspidalShape.length) :
    letI := (D (d.cuspidalShape.size k)).topology
    (d.cuspidalFactors k).obj.IsIrreducible :=
  (d.segments (d.cuspidalIndex k).1).val.member_isIrreducible (d.cuspidalIndex k).2
    (d.segments (d.cuspidalIndex k).1).property.1.1

/-- The members of the segments of `d` are quasicuspidal. -/
theorem cuspidalFamily_isKPQuasicuspidal {r : ℕ}
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r)
    (k : Fin d.cuspidalShape.length) :
    letI := (D (d.cuspidalShape.size k)).topology
    IsKPQuasicuspidal (𝒢 (d.cuspidalShape.size k))
      (D (d.cuspidalShape.size k)) hn
      (d.cuspidalFactors k).obj.representation :=
  (d.segments (d.cuspidalIndex k).1).member_isKPQuasicuspidal (d.cuspidalIndex k).2

/-- The cuspidal word of an ordering `d`: the weak classes of the members of its segments,
segment after segment. -/
def cuspidalWord {r : ℕ} (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r) :
    List (KPWeakClass hn K H c D ε) :=
  List.ofFn fun k => kpWeakClassOf hn K H c D ε (d.cuspidalFactors k) (d.cuspidalFamily_isIrreducible k)

end KPMultisegmentOrdering

/-- Members of heterogeneously equal families on equal shapes agree at matching positions. -/
private theorem heq_apply_cast_of_shape_eq {s : ℕ} {C U : BlockShape s} (h : C = U)
    {α : ∀ k : Fin C.length, KPFamilyRep K H c ε D (C.size k)}
    {β : ∀ k : Fin U.length, KPFamilyRep K H c ε D (U.size k)} (hαβ : HEq α β)
    (i : Fin U.length) :
    HEq (α (Fin.cast (congrArg BlockShape.length h).symm i)) (β i) := by
  subst h
  obtain rfl := eq_of_heq hαβ
  rfl

/-- Block sizes agree at matching positions of equal shapes. -/
private theorem size_cast_of_shape_eq {s : ℕ} {C U : BlockShape s} (h : C = U)
    (i : Fin U.length) : C.size (Fin.cast (congrArg BlockShape.length h).symm i) = U.size i := by
  subst h
  rfl

/-- A morphism between two isomorphisms is zero only if the composite is zero. -/
private theorem iso_comp_comp_iso_ne_zero' {G : Type u} [Group G] [TopologicalSpace G]
    {A A' X X' : SmoothRep.{0, u, u} ℂ G} (e : A' ≅ A) (φ : A ⟶ X) (e' : X ≅ X')
    (hφ : φ ≠ 0) : e.hom ≫ φ ≫ e'.hom ≠ 0 := by
  intro h
  apply hφ
  have h' : e.inv ≫ (e.hom ≫ φ ≫ e'.hom) ≫ e'.inv = 0 := by
    rw [h, Limits.zero_comp, Limits.comp_zero]
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc] using h'

namespace KPMultisegmentOrdering

set_option maxHeartbeats 4000000 in
/-- **Recognition of the cuspidal word.** Assume `KPTensorFactorsFor`, the pairing and cocycle
identities `hskew`, `hrad`, `hdiag`, and shape comparisons `hmap` with trivial cochains. Let `d`
and `d'` be orderings of multisegments of rank `N d₀`, with `N > 0`, whose segments all have
cuspidal rank `d₀ > 0`, and let `P` and `P'` be the products of
segment socles along `d` and `d'`. If an irreducible genuine `π` embeds in both `P` and `P'`,
then the cuspidal word of `d` is an interleaving of the segment words of `d'`. -/
theorem cuspidalWord_isWordInterleaving_of_injective
    (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (hskew : ∀ x y : Fˣ, H y x = (H x y)⁻¹)
    (hrad : ∀ x : Fˣ, (∀ y, H x y = 1) ↔ ∃ z, z ^ n = x)
    (hdiag : ∀ k (t v : Fin k → Fˣ),
      (𝒢 k) (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hmap : ∀ s, 0 < s → ∀ C : BlockShape s, KPShapeComparison (K := K) (H := H) (c := c) C)
    (hcochain : ∀ s (hs : 0 < s) (C : BlockShape s) g, (hmap s hs C).cochain g = 1)
    {N d₀ : ℕ} (hd : 0 < d₀) (hN : 0 < N)
    (d d' : KPMultisegmentOrdering.{u, u} hn hA K H c D ε (N * d₀))
    (hrank : ∀ i, (d.segments i).val.rank = d₀) (hrank' : ∀ i, (d'.segments i).val.rank = d₀)
    (ω ω' : Subgroup.center (𝒢 (N * d₀)).Extension →* ℂˣ)
    (P P' : KPGenuineSmoothRep.{u, u} (𝒢 (N * d₀)) (D (N * d₀)).topology ε)
    (hP : d.IsSocleProduct ω P) (hP' : d'.IsSocleProduct ω' P')
    (π : KPGenuineSmoothRep.{u, u} (𝒢 (N * d₀)) (D (N * d₀)).topology ε)
    (hπ : letI := (D (N * d₀)).topology; π.obj.IsIrreducible)
    (j : letI := (D (N * d₀)).topology; π.obj ⟶ P.obj)
    (hj : letI := (D (N * d₀)).topology; Function.Injective (SmoothRep.hom j))
    (j' : letI := (D (N * d₀)).topology; π.obj ⟶ P'.obj)
    (hj' : letI := (D (N * d₀)).topology; Function.Injective (SmoothRep.hom j')) :
    IsWordInterleaving d'.segmentWords d.cuspidalWord := by
  classical
  have hr : 0 < N * d₀ := Nat.mul_pos hN hd
  let _ : TopologicalSpace (𝒢 (N * d₀)).Extension := (D (N * d₀)).topology
  let _ : IsTopologicalGroup (𝒢 (N * d₀)).Extension := (D (N * d₀)).isTopologicalGroup
  have hCU : d.shape.flatten d.cuspidalRefinement = BlockShape.uniform N d₀ hd := by
    apply Classification.SegmentSocleJacquetReduction.eq_uniform_of_size_eq hd
    intro k
    obtain ⟨q, rfl⟩ := (d.shape.flattenBlockEquiv d.cuspidalRefinement).surjective k
    rw [d.shape.flatten_size_flattenBlockEquiv d.cuspidalRefinement q]
    exact hrank q.1
  have hCU' : d'.shape.flatten d'.cuspidalRefinement = BlockShape.uniform N d₀ hd := by
    apply Classification.SegmentSocleJacquetReduction.eq_uniform_of_size_eq hd
    intro k
    obtain ⟨q, rfl⟩ := (d'.shape.flattenBlockEquiv d'.cuspidalRefinement).surjective k
    rw [d'.shape.flatten_size_flattenBlockEquiv d'.cuspidalRefinement q]
    exact hrank' q.1
  let I := BlockShape.leviRootSubsetEquiv (N * d₀) (BlockShape.uniform N d₀ hd)
  have hU : kpRootShape (N * d₀) I = BlockShape.uniform N d₀ hd :=
    kpRootShape_leviRootSubsetEquiv _ _
  have hI : kpRootShape (N * d₀) I = d.shape.flatten d.cuspidalRefinement := hU.trans hCU.symm
  have hI' : kpRootShape (N * d₀) I = d'.shape.flatten d'.cuspidalRefinement :=
    hU.trans hCU'.symm
  have hIJ : I ⊆ BlockShape.leviRootSubsetEquiv (N * d₀) d.shape := by
    have h := leviRootSubsetEquiv_flatten_subset d.shape d.cuspidalRefinement
    rw [hCU] at h
    exact h
  have hIJ' : I ⊆ BlockShape.leviRootSubsetEquiv (N * d₀) d'.shape := by
    have h := leviRootSubsetEquiv_flatten_subset d'.shape d'.cuspidalRefinement
    rw [hCU'] at h
    exact h
  have hC : 0 < (d.shape.flatten d.cuspidalRefinement).length := by
    rw [hCU]
    exact hN
  have hC' : 0 < (d'.shape.flatten d'.cuspidalRefinement).length := by
    rw [hCU']
    exact hN
  obtain ⟨X, hX, g, hg⟩ := exists_injective_kpLeviInduction_of_isSocleProduct hskew hrad hdiag
    hmap hcochain hr d I hI hIJ hC ω P hP
  obtain ⟨X', hX', g', hg'⟩ := exists_injective_kpLeviInduction_of_isSocleProduct hskew hrad
    hdiag hmap hcochain hr d' I hI' hIJ' hC' ω' P' hP'
  let k := kpWholeLeviEquiv (𝒢 (N * d₀)) (D (N * d₀))
  let X_I := SmoothRep.pullback (kpShapeLeviEquiv (𝒢 (N * d₀)) (D (N * d₀)) I hI) X.obj
  let X'_I := SmoothRep.pullback (kpShapeLeviEquiv (𝒢 (N * d₀)) (D (N * d₀)) I hI') X'.obj
  let πk := SmoothRep.pullback k π.obj
  let e1 : πk ⟶ (kpLeviInduction.{u, u} (𝒢 (N * d₀)) (D (N * d₀)) hn (Finset.subset_univ I)).obj
      X_I := (SmoothRep.pullbackFunctor k).map j ≫ g
  have he1 : Function.Injective (SmoothRep.hom e1) := hg.comp hj
  have hπk : πk.IsIrreducible := (isIrreducible_comp_continuousMulEquiv_iff _ _).mpr hπ
  let _ : πk.representation.IsIrreducible := hπk
  let _ : Nontrivial πk := CuspidalSupport.nontrivial_of_isIrreducible πk.representation
  have he10 : e1 ≠ 0 := by
    intro h
    obtain ⟨y, hy⟩ := exists_ne (0 : πk)
    apply hy
    apply he1
    rw [h]
    rfl
  let adj := kpLeviFirstAdjunction (𝒢 (N * d₀)) (D (N * d₀)) hn (Finset.subset_univ I)
  let _ : (kpLeviInduction.{u, u} (𝒢 (N * d₀)) (D (N * d₀)) hn
      (Finset.subset_univ I)).PreservesZeroMorphisms :=
    RepresentedParabolic.preservesZeroMorphisms_of_mapsShortExactIntertwiners _
      (kpLeviInduction_mapsShortExactIntertwiners (𝒢 (N * d₀)) (D (N * d₀)) hn
        (Finset.subset_univ I) ((kpLeviParabolicGeometry F (N * d₀) n (𝒢 (N * d₀))
          (D (N * d₀)) hn).2.2.1 I Finset.univ (Finset.subset_univ I)))
  have h0 : adj.homEquiv πk X_I 0 = 0 := by
    rw [Adjunction.homEquiv_unit, Functor.map_zero, Limits.comp_zero]
  let p := (adj.homEquiv πk X_I).symm e1
  have hp : p ≠ 0 := by
    intro hp0
    apply he10
    have h1 := (adj.homEquiv πk X_I).apply_symm_apply e1
    change adj.homEquiv πk X_I p = e1 at h1
    rw [hp0, h0] at h1
    exact h1.symm
  have hXirr : X_I.IsIrreducible := (isIrreducible_comp_continuousMulEquiv_iff _ _).mpr hX.1
  have hXc : IsKPStandardCuspidal (𝒢 (N * d₀)) (D (N * d₀)) hn I X_I :=
    isKPStandardCuspidal_of_shape _ _ hn I hI X.obj
      (kpMetaplecticTensor_quasicuspidal (hτ := hX) (hFactors := d.cuspidalFamily_isKPQuasicuspidal))
  have hX'irr : X'_I.IsIrreducible := (isIrreducible_comp_continuousMulEquiv_iff _ _).mpr hX'.1
  have hX'c : IsKPStandardCuspidal (𝒢 (N * d₀)) (D (N * d₀)) hn I X'_I :=
    isKPStandardCuspidal_of_shape _ _ hn I hI' X'.obj
      (kpMetaplecticTensor_quasicuspidal (hτ := hX')
        (hFactors := d'.cuspidalFamily_isKPQuasicuspidal))
  have hfin : ((kpLeviJacquet.{u, u} (𝒢 (N * d₀)) (D (N * d₀)) hn (Finset.subset_univ I)).obj
      (SmoothRep.pullback k P'.obj)).HasFiniteLength := by
    have hJac := kpLeviJacquet_mapsShortExactIntertwiners (𝒢 (N * d₀)) (D (N * d₀)) hn
      (Finset.subset_univ I) ((kpLeviParabolicGeometry F (N * d₀) n (𝒢 (N * d₀)) (D (N * d₀))
        hn).2.1 I Finset.univ (Finset.subset_univ I))
    exact Aubert.ZelevinskyHighestDerivative.hasFiniteLength_of_injective
      ((kpLeviJacquet.{u, u} (𝒢 (N * d₀)) (D (N * d₀)) hn (Finset.subset_univ I)).map g')
      (ExactSmoothTransport.map_injective _ hJac g' hg')
      (kpLeviJacquet_kpLeviInduction_hasFiniteLength (𝒢 (N * d₀)) (D (N * d₀)) hn
        (Finset.subset_univ I) (Finset.subset_univ I) X'_I hX'irr hX'c)
  obtain ⟨q, hq⟩ := exists_surjective_kpLeviJacquet_of_injective (𝒢 (N * d₀)) (D (N * d₀)) hn I
    ((SmoothRep.pullbackFunctor k).map j') hj' X_I hXirr hXc p hp hfin
  obtain ⟨β, hβ⟩ : ∃ β : ∀ i : Fin (BlockShape.uniform N d₀ hd).length,
      KPFamilyRep K H c ε D ((BlockShape.uniform N d₀ hd).size i), HEq d.cuspidalFactors β := by
    rw [← hCU]
    exact ⟨_, HEq.rfl⟩
  obtain ⟨τ', hτ', ⟨eX⟩⟩ := exists_tensor_of_rootShape_eq K hn H c ε D hA I
    (d.shape.flatten d.cuspidalRefinement) (BlockShape.uniform N d₀ hd) hI hU hC hN
    d.cuspidalFactors β hβ (hmap _ hr _) (hmap _ hr _) ω X hX
  let jI' := kpNormalizedJacquetShapeIso (𝒢 (N * d₀)) (D (N * d₀)) hn ε I hU P'
  have hq0 : q ≠ 0 := by
    let _ : X_I.representation.IsIrreducible := hXirr
    let _ : Nontrivial X_I := CuspidalSupport.nontrivial_of_isIrreducible X_I.representation
    intro h
    obtain ⟨x, hx⟩ := exists_ne (0 : X_I)
    obtain ⟨v, hv⟩ := hq x
    apply hx
    rw [← hv, h]
    rfl
  obtain ⟨f, hf⟩ := exists_ne_zero_of_kpShapeLeviEquiv_pullback (𝒢 (N * d₀)) (D (N * d₀)) I hU
    _ _ (jI'.hom ≫ q ≫ eX.hom) (iso_comp_comp_iso_ne_zero' jI' q eX hq0)
  have hβirr : ∀ i, letI := (D ((BlockShape.uniform N d₀ hd).size i)).topology
      (β i).obj.IsIrreducible := fun i =>
    kpFamilyRep_property_of_heq K H c ε D
      (fun s x => letI := (D s).topology; x.obj.IsIrreducible)
      (size_cast_of_shape_eq hCU i) (heq_apply_cast_of_shape_eq hCU hβ i)
      (d.cuspidalFamily_isIrreducible _)
  have hβq : ∀ i, letI := (D ((BlockShape.uniform N d₀ hd).size i)).topology
      IsKPQuasicuspidal (𝒢 ((BlockShape.uniform N d₀ hd).size i))
        (D ((BlockShape.uniform N d₀ hd).size i)) hn (β i).obj.representation := fun i =>
    kpFamilyRep_property_of_heq K H c ε D
      (fun s x => letI := (D s).topology
        IsKPQuasicuspidal (𝒢 s) (D s) hn x.obj.representation)
      (size_cast_of_shape_eq hCU i) (heq_apply_cast_of_shape_eq hCU hβ i)
      (d.cuspidalFamily_isKPQuasicuspidal _)
  have h := cuspidalJacquetWord_isWordInterleaving hfac hskew hrad hdiag hmap hcochain hd hN d'
    hrank' ω' P' hP' (hmap _ hr _) ω β hβirr hβq τ' hτ' f hf
  have hword : (List.ofFn fun i => kpWeakClassOf hn K H c D ε (β i) (hβirr i)) =
      d.cuspidalWord := by
    unfold cuspidalWord
    have hlen : d.cuspidalShape.length = (BlockShape.uniform N d₀ hd).length :=
      congrArg BlockShape.length hCU
    rw [List.ofFn_congr hlen]
    congr 1
    funext i
    exact (kpWeakClassOf_congr (size_cast_of_shape_eq hCU i)
      (heq_apply_cast_of_shape_eq hCU hβ i) _ _).symm
  rw [hword] at h
  exact h

/-- The cuspidal word of an ordering is the concatenation of its segment words. -/
theorem cuspidalWord_eq_flatten {r : ℕ} (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r) :
    d.cuspidalWord = d.segmentWords.flatten := by
  have h := ofFn_comp_flattenBlockEquiv_symm d.shape d.cuspidalRefinement
    (fun q => (d.segments q.1).memberWeakClass q.2)
  have h1 : d.cuspidalWord = List.ofFn fun k =>
      (d.segments ((d.shape.flattenBlockEquiv d.cuspidalRefinement).symm k).1).memberWeakClass
        ((d.shape.flattenBlockEquiv d.cuspidalRefinement).symm k).2 := by
    unfold cuspidalWord
    congr 1
  exact (h1.trans h).trans rfl

/-- **Recognition of the concatenated segment word.** Under the hypotheses of
`cuspidalWord_isWordInterleaving_of_injective`, the concatenation of the segment words of `d` is
an interleaving of the segment words of `d'`. -/
theorem segmentWords_flatten_isWordInterleaving_of_injective
    (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (hskew : ∀ x y : Fˣ, H y x = (H x y)⁻¹)
    (hrad : ∀ x : Fˣ, (∀ y, H x y = 1) ↔ ∃ z, z ^ n = x)
    (hdiag : ∀ k (t v : Fin k → Fˣ),
      (𝒢 k) (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hmap : ∀ s, 0 < s → ∀ C : BlockShape s, KPShapeComparison (K := K) (H := H) (c := c) C)
    (hcochain : ∀ s (hs : 0 < s) (C : BlockShape s) g, (hmap s hs C).cochain g = 1)
    {N d₀ : ℕ} (hd : 0 < d₀) (hN : 0 < N)
    (d d' : KPMultisegmentOrdering.{u, u} hn hA K H c D ε (N * d₀))
    (hrank : ∀ i, (d.segments i).val.rank = d₀) (hrank' : ∀ i, (d'.segments i).val.rank = d₀)
    (ω ω' : Subgroup.center (𝒢 (N * d₀)).Extension →* ℂˣ)
    (P P' : KPGenuineSmoothRep.{u, u} (𝒢 (N * d₀)) (D (N * d₀)).topology ε)
    (hP : d.IsSocleProduct ω P) (hP' : d'.IsSocleProduct ω' P')
    (π : KPGenuineSmoothRep.{u, u} (𝒢 (N * d₀)) (D (N * d₀)).topology ε)
    (hπ : letI := (D (N * d₀)).topology; π.obj.IsIrreducible)
    (j : letI := (D (N * d₀)).topology; π.obj ⟶ P.obj)
    (hj : letI := (D (N * d₀)).topology; Function.Injective (SmoothRep.hom j))
    (j' : letI := (D (N * d₀)).topology; π.obj ⟶ P'.obj)
    (hj' : letI := (D (N * d₀)).topology; Function.Injective (SmoothRep.hom j')) :
    IsWordInterleaving d'.segmentWords d.segmentWords.flatten := by
  rw [← d.cuspidalWord_eq_flatten]
  exact cuspidalWord_isWordInterleaving_of_injective hfac hskew hrad hdiag hmap hcochain hd hN d
    d' hrank hrank' ω ω' P P' hP hP' π hπ j hj j' hj'

end KPMultisegmentOrdering

end Family

end Langlands.KazhdanPatterson
