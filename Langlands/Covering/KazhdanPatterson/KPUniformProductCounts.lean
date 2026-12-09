import Langlands.Covering.KazhdanPatterson.KPUniformScalarWords
import Langlands.Covering.KazhdanPatterson.RefinedCoverLeviFunctorIsos

/-! # Counting the uniform Jacquet module of a product by block scalars -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open GeneralLinear (BlockShape permutation)
open Geometric (BlockRefinement)
open NormalizedTwoCocycle.Extension (projection)
open Aubert.General (conjugationFunctor)

attribute [local instance] trivialCoefficientAction

universe u

section Family

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "𝒢" => fun s : ℕ => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

variable {m d : ℕ} (hd : 0 < d)
  (mU : KPShapeComparison (K := K) (H := H) (c := c) (BlockShape.uniform m d hd)) (a : Fˣ)

local notation "BU" => BlockShape.uniform m d hd
local notation "IU" => BlockShape.leviRootSubsetEquiv (m * d) (BlockShape.uniform m d hd)

/-- The isomorphism classes of irreducible representations of the uniform covered Levi on which
every block scalar acts by the prescribed value. -/
def kpScalarWordClass (μ : Fin m → ℂ) :
    letI := (D (m * d)).topology
    SmoothRep.IrreducibleIsoClass.{0, u, u} ℂ (kpStandardLevi (𝒢 (m * d)) IU) → Prop :=
  letI := (D (m * d)).topology
  SmoothRep.ClassCount.classPred (fun X => ∀ i, HasKPScalarAt hd mU a X i (μ i))
    (fun e h i => (h i).of_iso hd mU a e)

include hA in
/-- A block scalar on a representation of the covered Levi of a shape equal to the uniform one is
read on the standard covered Levi of the uniform root set. -/
theorem hasKPScalarAt_pullback_flatten {B : BlockShape (m * d)} (S : BlockRefinement B)
    (hCU : B.flatten S = BU)
    (m₀ : KPShapeComparison (K := K) (H := H) (c := c) (B.flatten S))
    (X : letI := (D (m * d)).topology;
      SmoothRep.{0, u, u} ℂ (leviPreimage (B.flatten S) (𝒢 (m * d))))
    (k : Fin (B.flatten S).length) (i : Fin m) (hki : k.val = i.val) (μ : ℂ)
    (hX : letI := (D (m * d)).topology; ∀ v : X,
      X.representation (coveredLeviBlockScalarPower (B.flatten S) (𝒢 (m * d))
        (fun k => K ((B.flatten S).size k)) H c m₀ n k a) v = μ • v) :
    letI := (D (m * d)).topology
    HasKPScalarAt hd mU a (SmoothRep.pullback (kpShapeLeviEquiv (𝒢 (m * d)) (D (m * d)) IU
      ((kpRootShape_leviRootSubsetEquiv (m * d) (BU)).trans hCU.symm)) X) i μ := by
  let : TopologicalSpace (𝒢 (m * d)).Extension := (D (m * d)).topology
  unfold HasKPScalarAt
  intro v
  have hz : kpShapeLeviEquiv (𝒢 (m * d)) (D (m * d)) IU
      ((kpRootShape_leviRootSubsetEquiv (m * d) (BU)).trans hCU.symm) (kpUniformScalar D hd mU a i) =
      coveredLeviBlockScalarPower (B.flatten S) (𝒢 (m * d))
        (fun k => K ((B.flatten S).size k)) H c m₀ n k a := by
    apply Subtype.ext
    rw [kpShapeLeviEquiv_coe]
    unfold kpUniformScalar
    rw [kpShapeLeviEquiv_symm_coe]
    exact coveredLeviBlockScalarPower_val_eq_of_eq K H c hA (BU) (B.flatten S) hCU.symm mU m₀ i k
      hki.symm a
  change X.representation (kpShapeLeviEquiv (𝒢 (m * d)) (D (m * d)) IU
      ((kpRootShape_leviRootSubsetEquiv (m * d) (BU)).trans hCU.symm) (kpUniformScalar D hd mU a i)) v
    = μ • v
  rw [hz]
  exact hX v

/-- The scalar action of the lifted `n`-th power of `a` transfers along a heterogeneous equality of
representations of the family over equal ranks. -/
theorem coverScalarPower_action_of_heq {s t : ℕ} (h : s = t) {x : KPFamilyRep K H c ε D s}
    {y : KPFamilyRep K H c ε D t} (hxy : HEq x y) (z : ℂ)
    (hy : letI := (D t).topology; ∀ v : y.obj,
      y.obj.representation (coverScalarPower (𝒢 t) n a) v = z • v) :
    letI := (D s).topology; ∀ v : x.obj,
      x.obj.representation (coverScalarPower (𝒢 s) n a) v = z • v := by
  subst h
  obtain rfl := eq_of_heq hxy
  exact hy

set_option maxHeartbeats 8000000 in
open Classical in
/-- **The uniform Jacquet module of a product, by block words.** Let `P` be the normalized
induction of a metaplectic tensor product `τ` of factors `π i` along a block shape `B` that refines
to the uniform shape, such that the normalized Jacquet module of each factor along its refinement is
a metaplectic tensor product of fine factors on which the lifted scalar `n`-th power of `a` acts by
`zf`, and such that the refined Jacquet module of `τ` is irreducible. Assume also (`hvan`) that the
Jacquet module of `τ` along every standard Levi of the covered Levi of `B` not containing the uniform
Levi vanishes, and (`hfin`) that the uniform Jacquet module of `P` has finite length. Then there are
irreducible representations `W p` of the uniform covered Levi, indexed by the block permutations `p`:
`W p` is the block-permutation word of the refined Jacquet module of `τ` along `p`, and block `i` of
`W p` carries the scalar `zf (p i)`. For every class predicate `Q`, the number of composition factors of
the uniform Jacquet module of `P` whose class satisfies `Q` is at most the number of permutations
`p`, with `p⁻¹` preserving the order of the blocks inside each block of `B`, such that the class of
`W p` satisfies `Q`. -/
theorem kpProduct_uniformJacquet_words
    {B : BlockShape (m * d)} (hB : 0 < B.length) (S : BlockRefinement B)
    (hS : ∀ i, 0 < (S i).length) (hCU : B.flatten S = BU)
    (mB : KPShapeComparison (K := K) (H := H) (c := c) B)
    (mᵢ : ∀ i, NormalizedTwoCocycle.MapData (blockLeviCocycle (S i) (fun j => K ((S i).size j)) H c)
      (𝒢 (B.size i)) (MonoidHom.id _) ((S i).leviEmbedding F))
    (m₀ : KPShapeComparison (K := K) (H := H) (c := c) (B.flatten S))
    (π : ∀ i : Fin B.length, KPFamilyRep K H c ε D (B.size i))
    (ω : Subgroup.center (𝒢 (m * d)).Extension →* ℂˣ)
    (τ : KPGenuineLeviSmoothRep.{u, u} (𝒢 (m * d)) (D (m * d)).topology ε B)
    (hτ : IsGenuineMetaplecticTensorProduct B n (𝒢 (m * d)) hn (D (m * d)) ε
      (fun i => K (B.size i)) H c mB hA (fun i => D (B.size i)) hB π ω τ)
    (α : ∀ k : Fin (B.flatten S).length, KPFamilyRep K H c ε D ((B.flatten S).size k))
    (ωᵢ : ∀ i, Subgroup.center (𝒢 (B.size i)).Extension →* ℂˣ)
    (hInner : ∀ i, IsGenuineMetaplecticTensorProduct (S i) n (𝒢 (B.size i)) hn (D (B.size i)) ε
      (fun j => K ((S i).size j)) H c (mᵢ i) hA (fun j => D ((S i).size j)) (hS i)
      (nestedRankRep B S K H c ε D α i) (ωᵢ i)
      ((kpNormalizedJacquet (𝒢 (B.size i)) (D (B.size i)) hn ε (S i)).obj (π i)))
    (zf : Fin (B.flatten S).length → ℂ)
    (hzf : ∀ k, letI := (D ((B.flatten S).size k)).topology; ∀ v : (α k).obj,
      (α k).obj.representation (coverScalarPower (𝒢 ((B.flatten S).size k)) n a) v = zf k • v)
    (hYirr : letI := (D (m * d)).topology;
      ((refinedCoveredFineJacquetFunctor B S (𝒢 (m * d)) (D (m * d)) hn).obj τ.obj).IsIrreducible)
    (hvan : ∀ (R : Finset (Fin (m * d - 1))) (hRJ : R ⊆ BlockShape.leviRootSubsetEquiv (m * d) B),
      letI := (D (m * d)).topology;
      Nontrivial ((kpLeviJacquet (𝒢 (m * d)) (D (m * d)) hn hRJ).obj
        (SmoothRep.pullback (kpShapeLeviEquiv (𝒢 (m * d)) (D (m * d)) _
          (kpRootShape_leviRootSubsetEquiv (m * d) B)) τ.obj)) → IU ⊆ R)
    (P : KPGenuineSmoothRep.{u, u} (𝒢 (m * d)) (D (m * d)).topology ε)
    (eP : (kpNormalizedInduction (𝒢 (m * d)) (D (m * d)) hn ε B).obj τ ≅ P)
    (hfin : letI := (D (m * d)).topology; letI := (D (m * d)).isTopologicalGroup
      ((kpLeviJacquet (𝒢 (m * d)) (D (m * d)) hn (Finset.subset_univ IU)).obj
        (SmoothRep.pullback (kpWholeLeviEquiv (𝒢 (m * d)) (D (m * d))) P.obj)).HasFiniteLength)
    :
    letI := (D (m * d)).topology
    letI := (D (m * d)).isTopologicalGroup
    ∃ (W : Equiv.Perm (Fin m) → SmoothRep.{0, u, u} ℂ (kpStandardLevi (𝒢 (m * d)) IU))
      (hW : ∀ p, (W p).IsIrreducible),
      (∀ p i, HasKPScalarAt hd mU a (W p) i (zf (Fin.cast (by rw [hCU]; rfl) (p i)))) ∧
      (∀ (hIJ : IU ⊆ BlockShape.leviRootSubsetEquiv (m * d) B) p,
        W p = kpUniformWord hd (𝒢 (m * d)) (D (m * d))
          ((kpLeviJacquet (𝒢 (m * d)) (D (m * d)) hn hIJ).obj
            (SmoothRep.pullback (kpShapeLeviEquiv (𝒢 (m * d)) (D (m * d)) _
              (kpRootShape_leviRootSubsetEquiv (m * d) B)) τ.obj)) p) ∧
      ∀ Q : SmoothRep.IrreducibleIsoClass.{0, u, u} ℂ (kpStandardLevi (𝒢 (m * d)) IU) → Prop,
        SmoothRep.ClassCount.count Q ⟨_, hfin⟩ ≤
          ((Finset.univ.filter (fun p : Equiv.Perm (Fin m) =>
            IsKPUniformBlockShuffle hd (BlockShape.leviRootSubsetEquiv (m * d) B) p.symm ∧
              Q (SmoothRep.irreducibleIsoClass (W p) (hW p)))).card : ℤ) := by
  let : TopologicalSpace (𝒢 (m * d)).Extension := (D (m * d)).topology
  let : IsTopologicalGroup (𝒢 (m * d)).Extension := (D (m * d)).isTopologicalGroup
  let JB := BlockShape.leviRootSubsetEquiv (m * d) B
  have hJ : kpRootShape (m * d) JB = B := kpRootShape_leviRootSubsetEquiv _ _
  have hIJ : IU ⊆ JB := by
    have h := leviRootSubsetEquiv_flatten_subset B S
    rw [hCU] at h
    exact h
  have hC₀ : kpRootShape (m * d) IU = B.flatten S :=
    (kpRootShape_leviRootSubsetEquiv (m * d) (BU)).trans hCU.symm
  let A := SmoothRep.pullback (kpShapeLeviEquiv (𝒢 (m * d)) (D (m * d)) JB hJ) τ.obj
  let k := kpWholeLeviEquiv (𝒢 (m * d)) (D (m * d))
  let iB := kpNormalizedInductionShapeIso (𝒢 (m * d)) (D (m * d)) hn ε JB hJ τ
  let eP' : SmoothRep.pullback k P.obj ≅
      SmoothRep.pullback k ((kpNormalizedInduction (𝒢 (m * d)) (D (m * d)) hn ε B).obj τ).obj :=
    (SmoothRep.pullbackFunctor k).mapIso ((ObjectProperty.ι _).mapIso eP.symm)
  let E := (kpLeviJacquet (𝒢 (m * d)) (D (m * d)) hn (Finset.subset_univ IU)).mapIso (eP' ≪≫ iB)
  have hfin' : ((kpLeviJacquet (𝒢 (m * d)) (D (m * d)) hn (Finset.subset_univ IU)).obj
      ((kpLeviInduction (𝒢 (m * d)) (D (m * d)) hn (Finset.subset_univ JB)).obj A)).HasFiniteLength :=
    hfin.of_injective (f := Representation.IntertwiningMap.equivLinearMapAsModule _ _
      (SmoothRep.hom E.inv)) (SmoothRep.equivOfIso E.symm).injective
  let R := refinedCoveredFineJacquetKPLeviIso (𝒢 (m * d)) (D (m * d)) hn B S hIJ hC₀ hJ τ.obj
  let Y := (kpLeviJacquet (𝒢 (m * d)) (D (m * d)) hn hIJ).obj A
  have hY : Y.IsIrreducible :=
    SmoothRep.isIrreducible_of_iso R ((isIrreducible_comp_continuousMulEquiv_iff _ _).mpr hYirr)
  have hYsc : ∀ j : Fin m, HasKPScalarAt hd mU a Y j (zf (Fin.cast (by rw [hCU]; rfl) j)) := by
    intro j
    obtain ⟨⟨i₀, j₀⟩, hij⟩ : ∃ x, B.flattenBlockEquiv S x =
        (Fin.cast (by rw [hCU]; rfl) j : Fin (B.flatten S).length) :=
      ⟨_, Equiv.apply_symm_apply _ _⟩
    have hscal := refinedCoveredFineJacquet_innerScalar_apply B S K hn H c ε D hA mB mᵢ m₀ hB hS
      π τ α ω hτ i₀ (ωᵢ i₀) (hInner i₀) j₀ a (zf (B.flattenBlockEquiv S ⟨i₀, j₀⟩))
      (coverScalarPower_action_of_heq (K := K) (H := H) (c := c) (D := D) (ε := ε) a
        (B.flatten_size_flattenBlockEquiv S ⟨i₀, j₀⟩).symm
        (heq_nestedRankRep K H c ε D B S α i₀ j₀) _ (hzf _))
    rw [hij] at hscal
    have h1 := hasKPScalarAt_pullback_flatten (hA := hA) hd mU a S hCU m₀ _
      (Fin.cast (by rw [hCU]; rfl) j) j rfl _ hscal
    exact h1.of_iso hd mU a R
  refine ⟨fun p => kpUniformWord hd (𝒢 (m * d)) (D (m * d)) Y p,
    fun p => kpUniformWord_isIrreducible hd _ _ Y hY p,
    fun p i => (hYsc (p i)).kpUniformWord (hA := hA) hd mU a p, fun _ _ => rfl, fun Q => ?_⟩
  rw [SmoothRep.ClassCount.count_eq_of_iso _ ⟨_, hfin⟩ ⟨_, hfin'⟩ E]
  exact kpUniformJacquet_coarseInduction_count_le hd (𝒢 (m * d)) (D (m * d)) hn hIJ A
    hvan hY hfin' Q

set_option maxHeartbeats 8000000 in
open Classical in
/-- **Counting the uniform Jacquet module of a product.** Let `P` be the normalized induction of a
metaplectic tensor product `τ` of factors `π i` along a block shape `B` that refines to the uniform
shape, such that the normalized Jacquet module of each factor along its refinement is a metaplectic
tensor product of fine factors on which the lifted scalar `n`-th power of `a` acts by `zf`, and such
that the refined Jacquet module of `τ` is irreducible. Assume also (`hvan`) that the Jacquet module
of `τ` along every standard Levi of the covered Levi of `B` not containing the uniform Levi
vanishes, and (`hfin`) that the uniform Jacquet module of `P` has finite length. Then the number of
composition factors of the uniform Jacquet module of `P` with block scalars `μ` is at most the number of block
permutations `p`, with `p⁻¹` preserving the order of the blocks inside each block of `B`, such that
`zf ∘ p = μ`. -/
theorem kpProduct_uniformJacquet_count_le
    {B : BlockShape (m * d)} (hB : 0 < B.length) (S : BlockRefinement B)
    (hS : ∀ i, 0 < (S i).length) (hCU : B.flatten S = BU)
    (mB : KPShapeComparison (K := K) (H := H) (c := c) B)
    (mᵢ : ∀ i, NormalizedTwoCocycle.MapData (blockLeviCocycle (S i) (fun j => K ((S i).size j)) H c)
      (𝒢 (B.size i)) (MonoidHom.id _) ((S i).leviEmbedding F))
    (m₀ : KPShapeComparison (K := K) (H := H) (c := c) (B.flatten S))
    (π : ∀ i : Fin B.length, KPFamilyRep K H c ε D (B.size i))
    (ω : Subgroup.center (𝒢 (m * d)).Extension →* ℂˣ)
    (τ : KPGenuineLeviSmoothRep.{u, u} (𝒢 (m * d)) (D (m * d)).topology ε B)
    (hτ : IsGenuineMetaplecticTensorProduct B n (𝒢 (m * d)) hn (D (m * d)) ε
      (fun i => K (B.size i)) H c mB hA (fun i => D (B.size i)) hB π ω τ)
    (α : ∀ k : Fin (B.flatten S).length, KPFamilyRep K H c ε D ((B.flatten S).size k))
    (ωᵢ : ∀ i, Subgroup.center (𝒢 (B.size i)).Extension →* ℂˣ)
    (hInner : ∀ i, IsGenuineMetaplecticTensorProduct (S i) n (𝒢 (B.size i)) hn (D (B.size i)) ε
      (fun j => K ((S i).size j)) H c (mᵢ i) hA (fun j => D ((S i).size j)) (hS i)
      (nestedRankRep B S K H c ε D α i) (ωᵢ i)
      ((kpNormalizedJacquet (𝒢 (B.size i)) (D (B.size i)) hn ε (S i)).obj (π i)))
    (zf : Fin (B.flatten S).length → ℂ)
    (hzf : ∀ k, letI := (D ((B.flatten S).size k)).topology; ∀ v : (α k).obj,
      (α k).obj.representation (coverScalarPower (𝒢 ((B.flatten S).size k)) n a) v = zf k • v)
    (hYirr : letI := (D (m * d)).topology;
      ((refinedCoveredFineJacquetFunctor B S (𝒢 (m * d)) (D (m * d)) hn).obj τ.obj).IsIrreducible)
    (hvan : ∀ (R : Finset (Fin (m * d - 1))) (hRJ : R ⊆ BlockShape.leviRootSubsetEquiv (m * d) B),
      letI := (D (m * d)).topology;
      Nontrivial ((kpLeviJacquet (𝒢 (m * d)) (D (m * d)) hn hRJ).obj
        (SmoothRep.pullback (kpShapeLeviEquiv (𝒢 (m * d)) (D (m * d)) _
          (kpRootShape_leviRootSubsetEquiv (m * d) B)) τ.obj)) → IU ⊆ R)
    (P : KPGenuineSmoothRep.{u, u} (𝒢 (m * d)) (D (m * d)).topology ε)
    (eP : (kpNormalizedInduction (𝒢 (m * d)) (D (m * d)) hn ε B).obj τ ≅ P)
    (hfin : letI := (D (m * d)).topology; letI := (D (m * d)).isTopologicalGroup
      ((kpLeviJacquet (𝒢 (m * d)) (D (m * d)) hn (Finset.subset_univ IU)).obj
        (SmoothRep.pullback (kpWholeLeviEquiv (𝒢 (m * d)) (D (m * d))) P.obj)).HasFiniteLength)
    (μ : Fin m → ℂ) :
    letI := (D (m * d)).topology
    letI := (D (m * d)).isTopologicalGroup
    SmoothRep.ClassCount.count (kpScalarWordClass (D := D) hd mU a μ) ⟨_, hfin⟩ ≤
      ((Finset.univ.filter (fun p : Equiv.Perm (Fin m) =>
        IsKPUniformBlockShuffle hd (BlockShape.leviRootSubsetEquiv (m * d) B) p.symm ∧
          ∀ i, zf (Fin.cast (by rw [hCU]; rfl) (p i)) = μ i)).card : ℤ) := by
  let : TopologicalSpace (𝒢 (m * d)).Extension := (D (m * d)).topology
  let : IsTopologicalGroup (𝒢 (m * d)).Extension := (D (m * d)).isTopologicalGroup
  let JB := BlockShape.leviRootSubsetEquiv (m * d) B
  have hJ : kpRootShape (m * d) JB = B := kpRootShape_leviRootSubsetEquiv _ _
  have hIJ : IU ⊆ JB := by
    have h := leviRootSubsetEquiv_flatten_subset B S
    rw [hCU] at h
    exact h
  have hC₀ : kpRootShape (m * d) IU = B.flatten S :=
    (kpRootShape_leviRootSubsetEquiv (m * d) (BU)).trans hCU.symm
  let A := SmoothRep.pullback (kpShapeLeviEquiv (𝒢 (m * d)) (D (m * d)) JB hJ) τ.obj
  let k := kpWholeLeviEquiv (𝒢 (m * d)) (D (m * d))
  let iB := kpNormalizedInductionShapeIso (𝒢 (m * d)) (D (m * d)) hn ε JB hJ τ
  let eP' : SmoothRep.pullback k P.obj ≅
      SmoothRep.pullback k ((kpNormalizedInduction (𝒢 (m * d)) (D (m * d)) hn ε B).obj τ).obj :=
    (SmoothRep.pullbackFunctor k).mapIso ((ObjectProperty.ι _).mapIso eP.symm)
  let E := (kpLeviJacquet (𝒢 (m * d)) (D (m * d)) hn (Finset.subset_univ IU)).mapIso (eP' ≪≫ iB)
  have hfin' : ((kpLeviJacquet (𝒢 (m * d)) (D (m * d)) hn (Finset.subset_univ IU)).obj
      ((kpLeviInduction (𝒢 (m * d)) (D (m * d)) hn (Finset.subset_univ JB)).obj A)).HasFiniteLength :=
    hfin.of_injective (f := Representation.IntertwiningMap.equivLinearMapAsModule _ _
      (SmoothRep.hom E.inv)) (SmoothRep.equivOfIso E.symm).injective
  rw [SmoothRep.ClassCount.count_eq_of_iso _ ⟨_, hfin⟩ ⟨_, hfin'⟩ E]
  let R := refinedCoveredFineJacquetKPLeviIso (𝒢 (m * d)) (D (m * d)) hn B S hIJ hC₀ hJ τ.obj
  let Y := (kpLeviJacquet (𝒢 (m * d)) (D (m * d)) hn hIJ).obj A
  have hY : Y.IsIrreducible :=
    SmoothRep.isIrreducible_of_iso R ((isIrreducible_comp_continuousMulEquiv_iff _ _).mpr hYirr)
  have hYsc : ∀ j : Fin m, HasKPScalarAt hd mU a Y j (zf (Fin.cast (by rw [hCU]; rfl) j)) := by
    intro j
    obtain ⟨⟨i₀, j₀⟩, hij⟩ : ∃ x, B.flattenBlockEquiv S x =
        (Fin.cast (by rw [hCU]; rfl) j : Fin (B.flatten S).length) :=
      ⟨_, Equiv.apply_symm_apply _ _⟩
    have hscal := refinedCoveredFineJacquet_innerScalar_apply B S K hn H c ε D hA mB mᵢ m₀ hB hS
      π τ α ω hτ i₀ (ωᵢ i₀) (hInner i₀) j₀ a (zf (B.flattenBlockEquiv S ⟨i₀, j₀⟩))
      (coverScalarPower_action_of_heq (K := K) (H := H) (c := c) (D := D) (ε := ε) a
        (B.flatten_size_flattenBlockEquiv S ⟨i₀, j₀⟩).symm
        (heq_nestedRankRep K H c ε D B S α i₀ j₀) _ (hzf _))
    rw [hij] at hscal
    have h1 := hasKPScalarAt_pullback_flatten (hA := hA) hd mU a S hCU m₀ _
      (Fin.cast (by rw [hCU]; rfl) j) j rfl _ hscal
    exact h1.of_iso hd mU a R
  have hbound := kpUniformJacquet_coarseInduction_count_le hd (𝒢 (m * d)) (D (m * d)) hn hIJ A
    hvan hY hfin' (kpScalarWordClass (D := D) hd mU a μ)
  refine hbound.trans ?_
  norm_cast
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  obtain ⟨hsh, hQ⟩ := hp
  refine ⟨hsh, fun i => ?_⟩
  have hQ' : ∀ i, HasKPScalarAt hd mU a (kpUniformWord hd (𝒢 (m * d)) (D (m * d)) Y p) i (μ i) :=
    hQ
  have hw := (hYsc (p i)).kpUniformWord (hA := hA) hd mU a p
  have : Nontrivial (kpUniformWord hd (𝒢 (m * d)) (D (m * d)) Y p) := by
    by_contra hnt
    exact not_subsingleton_of_isIrreducible (kpUniformWord_isIrreducible hd _ _ Y hY p)
      (not_nontrivial_iff_subsingleton.mp hnt)
  exact HasKPScalarAt.eq_of_nontrivial hd mU a hw (hQ' i)

set_option maxHeartbeats 8000000 in
open Classical in
/-- **A lower bound for the uniform Jacquet module of a subrepresentation of a product.** In the
setting of `kpProduct_uniformJacquet_count_le`, an irreducible subrepresentation `T` of the product
`P` has, in its uniform Jacquet module, a composition factor with block scalars `zf`: the refined
Jacquet module of the inducing tensor is a quotient of it. -/
theorem kpProduct_uniformJacquet_one_le_count_of_injective
    {B : BlockShape (m * d)} (hB : 0 < B.length) (S : BlockRefinement B)
    (hS : ∀ i, 0 < (S i).length) (hCU : B.flatten S = BU)
    (mB : KPShapeComparison (K := K) (H := H) (c := c) B)
    (mᵢ : ∀ i, NormalizedTwoCocycle.MapData (blockLeviCocycle (S i) (fun j => K ((S i).size j)) H c)
      (𝒢 (B.size i)) (MonoidHom.id _) ((S i).leviEmbedding F))
    (m₀ : KPShapeComparison (K := K) (H := H) (c := c) (B.flatten S))
    (π : ∀ i : Fin B.length, KPFamilyRep K H c ε D (B.size i))
    (ω : Subgroup.center (𝒢 (m * d)).Extension →* ℂˣ)
    (τ : KPGenuineLeviSmoothRep.{u, u} (𝒢 (m * d)) (D (m * d)).topology ε B)
    (hτ : IsGenuineMetaplecticTensorProduct B n (𝒢 (m * d)) hn (D (m * d)) ε
      (fun i => K (B.size i)) H c mB hA (fun i => D (B.size i)) hB π ω τ)
    (α : ∀ k : Fin (B.flatten S).length, KPFamilyRep K H c ε D ((B.flatten S).size k))
    (ωᵢ : ∀ i, Subgroup.center (𝒢 (B.size i)).Extension →* ℂˣ)
    (hInner : ∀ i, IsGenuineMetaplecticTensorProduct (S i) n (𝒢 (B.size i)) hn (D (B.size i)) ε
      (fun j => K ((S i).size j)) H c (mᵢ i) hA (fun j => D ((S i).size j)) (hS i)
      (nestedRankRep B S K H c ε D α i) (ωᵢ i)
      ((kpNormalizedJacquet (𝒢 (B.size i)) (D (B.size i)) hn ε (S i)).obj (π i)))
    (zf : Fin (B.flatten S).length → ℂ)
    (hzf : ∀ k, letI := (D ((B.flatten S).size k)).topology; ∀ v : (α k).obj,
      (α k).obj.representation (coverScalarPower (𝒢 ((B.flatten S).size k)) n a) v = zf k • v)
    (hYirr : letI := (D (m * d)).topology;
      ((refinedCoveredFineJacquetFunctor B S (𝒢 (m * d)) (D (m * d)) hn).obj τ.obj).IsIrreducible)
    (P : KPGenuineSmoothRep.{u, u} (𝒢 (m * d)) (D (m * d)).topology ε)
    (eP : (kpNormalizedInduction (𝒢 (m * d)) (D (m * d)) hn ε B).obj τ ≅ P)
    (T : KPGenuineSmoothRep.{u, u} (𝒢 (m * d)) (D (m * d)).topology ε)
    (hT : letI := (D (m * d)).topology; T.obj.IsIrreducible)
    (j : letI := (D (m * d)).topology; T.obj ⟶ P.obj)
    (hj : letI := (D (m * d)).topology; Function.Injective (SmoothRep.hom j))
    (hfin : letI := (D (m * d)).topology; letI := (D (m * d)).isTopologicalGroup
      ((kpLeviJacquet (𝒢 (m * d)) (D (m * d)) hn (Finset.subset_univ IU)).obj
        (SmoothRep.pullback (kpWholeLeviEquiv (𝒢 (m * d)) (D (m * d))) T.obj)).HasFiniteLength) :
    letI := (D (m * d)).topology
    letI := (D (m * d)).isTopologicalGroup
    1 ≤ SmoothRep.ClassCount.count (kpScalarWordClass (D := D) hd mU a
      (fun i => zf (Fin.cast (by rw [hCU]; rfl) i))) ⟨_, hfin⟩ := by
  let : TopologicalSpace (𝒢 (m * d)).Extension := (D (m * d)).topology
  let : IsTopologicalGroup (𝒢 (m * d)).Extension := (D (m * d)).isTopologicalGroup
  let JB := BlockShape.leviRootSubsetEquiv (m * d) B
  have hJ : kpRootShape (m * d) JB = B := kpRootShape_leviRootSubsetEquiv _ _
  have hIJ : IU ⊆ JB := by
    have h := leviRootSubsetEquiv_flatten_subset B S
    rw [hCU] at h
    exact h
  have hC₀ : kpRootShape (m * d) IU = B.flatten S :=
    (kpRootShape_leviRootSubsetEquiv (m * d) (BU)).trans hCU.symm
  let A := SmoothRep.pullback (kpShapeLeviEquiv (𝒢 (m * d)) (D (m * d)) JB hJ) τ.obj
  have hA' : A.IsIrreducible := (isIrreducible_comp_continuousMulEquiv_iff _ _).mpr hτ.1
  let k := kpWholeLeviEquiv (𝒢 (m * d)) (D (m * d))
  let iB := kpNormalizedInductionShapeIso (𝒢 (m * d)) (D (m * d)) hn ε JB hJ τ
  let eP' : SmoothRep.pullback k P.obj ≅
      SmoothRep.pullback k ((kpNormalizedInduction (𝒢 (m * d)) (D (m * d)) hn ε B).obj τ).obj :=
    (SmoothRep.pullbackFunctor k).mapIso ((ObjectProperty.ι _).mapIso eP.symm)
  let T' := SmoothRep.pullback k T.obj
  have hT' : T'.IsIrreducible := (isIrreducible_comp_continuousMulEquiv_iff _ _).mpr hT
  let jj : T' ⟶ (kpLeviInduction (𝒢 (m * d)) (D (m * d)) hn (Finset.subset_univ JB)).obj A :=
    (SmoothRep.pullbackFunctor k).map j ≫ (eP' ≪≫ iB).hom
  have hjj : Function.Injective (SmoothRep.hom jj) := by
    intro x y hxy
    apply hj
    exact (SmoothRep.equivOfIso (eP' ≪≫ iB)).injective hxy
  obtain ⟨q, hq⟩ := kpLeviJacquet_hasInducingQuotient (𝒢 (m * d)) (D (m * d)) hn
    (Finset.subset_univ JB) A hA' T' hT' jj hjj
  -- the refined Jacquet module of `τ`
  let R := refinedCoveredFineJacquetKPLeviIso (𝒢 (m * d)) (D (m * d)) hn B S hIJ hC₀ hJ τ.obj
  let Y := (kpLeviJacquet (𝒢 (m * d)) (D (m * d)) hn hIJ).obj A
  have hY : Y.IsIrreducible :=
    SmoothRep.isIrreducible_of_iso R ((isIrreducible_comp_continuousMulEquiv_iff _ _).mpr hYirr)
  have hYsc : ∀ j : Fin m, HasKPScalarAt hd mU a Y j (zf (Fin.cast (by rw [hCU]; rfl) j)) := by
    intro j
    obtain ⟨⟨i₀, j₀⟩, hij⟩ : ∃ x, B.flattenBlockEquiv S x =
        (Fin.cast (by rw [hCU]; rfl) j : Fin (B.flatten S).length) :=
      ⟨_, Equiv.apply_symm_apply _ _⟩
    have hscal := refinedCoveredFineJacquet_innerScalar_apply B S K hn H c ε D hA mB mᵢ m₀ hB hS
      π τ α ω hτ i₀ (ωᵢ i₀) (hInner i₀) j₀ a (zf (B.flattenBlockEquiv S ⟨i₀, j₀⟩))
      (coverScalarPower_action_of_heq (K := K) (H := H) (c := c) (D := D) (ε := ε) a
        (B.flatten_size_flattenBlockEquiv S ⟨i₀, j₀⟩).symm
        (heq_nestedRankRep K H c ε D B S α i₀ j₀) _ (hzf _))
    rw [hij] at hscal
    have h1 := hasKPScalarAt_pullback_flatten (hA := hA) hd mU a S hCU m₀ _
      (Fin.cast (by rw [hCU]; rfl) j) j rfl _ hscal
    exact h1.of_iso hd mU a R
  -- `Y` is a quotient of the uniform Jacquet module of `T`
  obtain ⟨st⟩ := (kpLeviParabolicStages F (m * d) n (𝒢 (m * d)) (D (m * d)) hn).1 IU JB
    Finset.univ hIJ (Finset.subset_univ JB)
  have hs := Derivative.LevelCalculus.map_surjective_of_exact
    (kpLeviJacquet_isExact (𝒢 (m * d)) (D (m * d)) hn hIJ) q hq
  let q' : (kpLeviJacquet (𝒢 (m * d)) (D (m * d)) hn (Finset.subset_univ IU)).obj T' ⟶ Y :=
    (st.app T').inv ≫ (kpLeviJacquet (𝒢 (m * d)) (D (m * d)) hn hIJ).map q
  have hq' : Function.Surjective (SmoothRep.hom q') := by
    intro y
    obtain ⟨x, rfl⟩ := hs y
    obtain ⟨x', rfl⟩ := (SmoothRep.equivOfIso (st.app T').symm).surjective x
    exact ⟨x', rfl⟩
  apply SmoothRep.ClassCount.one_le_count_of_isSubquotient _ ⟨_, hfin⟩ Y hY
  · exact SmoothRep.isSubquotient_iff_exists.mpr ⟨_, 𝟙 _, q', Function.injective_id, hq'⟩
  · exact hYsc

end Family

end Langlands.KazhdanPatterson
