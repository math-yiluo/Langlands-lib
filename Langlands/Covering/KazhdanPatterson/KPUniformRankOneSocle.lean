import Langlands.Covering.KazhdanPatterson.KPUniformRankOneJacquet
import Langlands.Covering.KazhdanPatterson.KPUniformWeylCosets
import Langlands.Covering.KazhdanPatterson.KPUniformSelfJacquetFiltration
import Langlands.Covering.KazhdanPatterson.KPLeviBlockScalarConjugation
import Langlands.Covering.KazhdanPatterson.KPSegmentBlockScalar
import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductCuspidality
import Langlands.Covering.KazhdanPatterson.CoverParabolicStagesProof
import Langlands.Covering.KazhdanPatterson.KPLeviCuspidalGeometricLemmaProof
import Langlands.Covering.KazhdanPatterson.KPOneBlockMetaplecticTensor
import Langlands.Representation.Aubert.General.LengthTwoExtraction
import Langlands.Representation.Exponents.ExactFunctorJordanHolderTransport
import Langlands.Representation.Aubert.General.SupportCategoryInductionJacquetReduction

/-! # The irreducible subrepresentation of a reducible two-block uniform product -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory Aubert.General
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

universe u

/-- The identification of covered Levis attached to matching root and block data preserves the
underlying elements of the cover. -/
theorem kpShapeLeviEquiv_val {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {r n : ℕ}
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (I : Finset (Fin (r - 1))) {B : BlockShape r}
    (hB : kpRootShape r I = B) (x : kpStandardLevi σ I) :
    letI : TopologicalSpace σ.Extension := D.topology
    ((kpShapeLeviEquiv σ D I hB x : leviPreimage B σ) : σ.Extension) = x := by
  let : TopologicalSpace σ.Extension := D.topology
  subst hB
  rfl

private theorem uniform_size_of_eq' {r d : ℕ} (C B : BlockShape r) (hC : C = B)
    (hB : ∀ i, B.size i = d) (i : Fin C.length) : C.size i = d := by
  subst hC
  exact hB i

/-- A functor preserving zero morphisms sends a zero smooth representation to a zero one. -/
private theorem nontrivial_of_functor_obj {G H : Type u} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H]
    (Φ : SmoothRep.{0, u, u} ℂ G ⥤ SmoothRep.{0, u, u} ℂ H) [Φ.PreservesZeroMorphisms]
    (X : SmoothRep.{0, u, u} ℂ G) [Nontrivial (Φ.obj X)] : Nontrivial X := by
  by_contra hX
  rw [not_nontrivial_iff_subsingleton] at hX
  have h1 : 𝟙 X = 0 := by
    apply SmoothRep.hom_ext'
    ext v
    exact Subsingleton.elim _ _
  have h2 : 𝟙 (Φ.obj X) = 0 := by
    rw [← Φ.map_id, h1, Φ.map_zero]
  obtain ⟨a, b, hab⟩ := exists_pair_ne (Φ.obj X)
  apply hab
  have ha : SmoothRep.hom (𝟙 (Φ.obj X)) a = SmoothRep.hom (0 : Φ.obj X ⟶ Φ.obj X) a := by
    rw [h2]
  have hb : SmoothRep.hom (𝟙 (Φ.obj X)) b = SmoothRep.hom (0 : Φ.obj X ⟶ Φ.obj X) b := by
    rw [h2]
  exact ha.trans hb.symm

section BlockScalars

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m d n : ℕ} (hd : 0 < d)
  (σ : CentralTwoCocycle (GeneralLinear (m * d) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

set_option quotPrecheck false

local notation "B" => BlockShape.uniform m d hd
local notation "I" => BlockShape.leviRootSubsetEquiv (m * d) B
local notation "e₁" => kpShapeLeviEquiv σ D I (kpRootShape_leviRootSubsetEquiv (m * d) B)

/-- A representation of the uniform covered Levi on which the lifted block scalars act by pairwise
distinct scalars is not equivalent, read on the standard Levi, to its conjugate by the canonical
lift of a nontrivial block permutation. -/
theorem isEmpty_equiv_conj_of_blockScalars
    (κ : ∀ i : Fin (B).length, CentralTwoCocycle (GeneralLinear ((B).size i) F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (mB : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
      (MonoidHom.id _) ((B).leviEmbedding F))
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (a : Fˣ)
    (τ : letI := D.topology; SmoothRep.{0, u, u} ℂ (leviPreimage B σ))
    (hτ : letI := D.topology; τ.IsIrreducible)
    (z : Fin m → ℂ) (hz : Function.Injective z)
    (hzτ : letI := D.topology; ∀ (i : Fin m) (v : τ),
      τ.representation (coveredLeviBlockScalarPower B σ κ H c mB n i a) v = z i • v)
    (w : Equiv.Perm (Fin m)) (hw : w ≠ 1) :
    letI := D.topology
    IsEmpty ((SmoothRep.pullback (e₁) τ).representation.Equiv
      ((conjugationFunctor (kpUniformPermutationLift hd σ w)
        (kpUniformPermutationLift_normalizes_standard hd σ w)).obj
          (SmoothRep.pullback (e₁) τ)).representation) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  refine ⟨fun φ => ?_⟩
  let g := kpUniformPermutationLift hd σ w
  let hg := kpUniformPermutationLift_normalizes hd σ w
  let ψ : τ.representation.Equiv ((conjugationFunctor g hg).obj τ).representation :=
    Representation.Equiv.mk φ.toLinearEquiv fun x => by
      have h := φ.isIntertwining' ((e₁).symm x)
      have hx : (e₁) ((e₁).symm x) = x := (e₁).apply_symm_apply x
      have hy : (e₁) (conjugationEquiv g (kpUniformPermutationLift_normalizes_standard hd σ w)
          ((e₁).symm x)) = conjugationEquiv g hg x := by
        apply Subtype.ext
        rw [kpShapeLeviEquiv_val]
        change g⁻¹ * (((e₁).symm x : kpStandardLevi σ I) : σ.Extension) * g = g⁻¹ * (x : σ.Extension) * g
        rw [kpShapeLeviEquiv_symm_val]
      change φ.toLinearEquiv.toLinearMap ∘ₗ τ.representation ((e₁) ((e₁).symm x)) =
        τ.representation ((e₁) (conjugationEquiv g
          (kpUniformPermutationLift_normalizes_standard hd σ w) ((e₁).symm x))) ∘ₗ
          φ.toLinearEquiv.toLinearMap at h
      rw [hx, hy] at h
      exact h
  have hmem := mem_leviPreimage_of_blockScalarPower_eigenvalues B σ κ H c mB n hA a τ hτ z hz hzτ
    g (projection_kpUniformPermutationLift hd σ w) hg ⟨SmoothRep.mkIso ψ⟩
  exact hw ((kpUniformPermutationLift_mem_iff hd σ w).mp hmem)

end BlockScalars

section TwoBlocks

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {d n : ℕ} (hd : 0 < d)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)) (hn : (n : F) ≠ 0)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)

set_option quotPrecheck false

local notation "σ₂" => (K (2 * d)).pointwiseMul (determinantTwist H c)
local notation "B₂" => BlockShape.uniform 2 d hd
local notation "I₂" => BlockShape.leviRootSubsetEquiv (2 * d) (BlockShape.uniform 2 d hd)

/-- Cuspidality of a metaplectic tensor product of quasicuspidal factors, read on the standard
covered Levi of a matching root subset. -/
private theorem isKPStandardCuspidal_pullback_of_tensor {r : ℕ}
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (Dσ : LocalSplitData (projection σ)) (I : Finset (Fin (r - 1))) (B' : BlockShape r)
    (hB' : kpRootShape r I = B') (hB : 0 < B'.length)
    (κ : ∀ i : Fin B'.length, CentralTwoCocycle (GeneralLinear (B'.size i) F) (rootsOfUnity n F))
    (mB : NormalizedTwoCocycle.MapData (blockLeviCocycle B' κ H c) σ
      (MonoidHom.id (rootsOfUnity n F)) (B'.leviEmbedding F))
    (Dᵢ : ∀ i, LocalSplitData (projection (twistedBlockCocycle B' κ H c i)))
    (π : ∀ i : Fin B'.length, letI := (Dᵢ i).topology;
      GenuineSmoothRep.{u, u, u} (inl (twistedBlockCocycle B' κ H c i)) ε)
    (hπ : ∀ i, letI := (Dᵢ i).topology;
      IsKPQuasicuspidal (twistedBlockCocycle B' κ H c i) (Dᵢ i) hn (π i).obj.representation)
    (ω : Subgroup.center σ.Extension →* ℂˣ)
    (τ : KPGenuineLeviSmoothRep.{u, u} σ Dσ.topology ε B')
    (hτ : IsGenuineMetaplecticTensorProduct B' n σ hn Dσ ε κ H c mB hA Dᵢ hB π ω τ) :
    IsKPStandardCuspidal σ Dσ hn I (letI := Dσ.topology;
      SmoothRep.pullback (kpShapeLeviEquiv σ Dσ I hB') τ.obj) := by
  subst hB'
  exact isKPStandardCuspidal_of_isGenuineMetaplecticTensorProduct σ Dσ hn ε I hB κ H c mB hA Dᵢ π
    hπ ω τ hτ

set_option maxHeartbeats 4000000 in
include hA in
/-- **The irreducible subrepresentation of a reducible two-block product.** Let `ρ₀, ρ₁` be
quasicuspidal genuine representations of the cover of rank `d` on which a power of a lifted scalar
acts by distinct scalars, and let `τ` be their metaplectic tensor product (in particular `τ` is
irreducible) on the
uniform covered Levi with two blocks. If the normalized induction of `τ` is reducible, there is
an irreducible genuine representation `δ` with an injective intertwiner into that induction, whose
normalized Jacquet module along the two blocks is again a metaplectic tensor product of `ρ₀, ρ₁`
for the same comparison and central character. -/
theorem exists_irreducible_jacquet_tensor_of_not_irreducible
    (mB : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (BlockShape.uniform 2 d hd)
        (fun i => K ((BlockShape.uniform 2 d hd).size i)) H c)
      ((K (2 * d)).pointwiseMul (determinantTwist H c)) (MonoidHom.id _)
      ((BlockShape.uniform 2 d hd).leviEmbedding F))
    (ρ : ∀ i : Fin (BlockShape.uniform 2 d hd).length,
      KPFamilyRep K H c ε D ((BlockShape.uniform 2 d hd).size i))
    (hq : ∀ i, letI := (D ((BlockShape.uniform 2 d hd).size i)).topology;
      IsKPQuasicuspidal ((K ((BlockShape.uniform 2 d hd).size i)).pointwiseMul
        (determinantTwist H c)) (D ((BlockShape.uniform 2 d hd).size i)) hn
        (ρ i).obj.representation)
    (a : Fˣ) (z : Fin 2 → ℂ) (hz : Function.Injective z)
    (hzρ : ∀ i : Fin (BlockShape.uniform 2 d hd).length,
      letI := (D ((BlockShape.uniform 2 d hd).size i)).topology; ∀ v : (ρ i).obj,
      (ρ i).obj.representation (coverScalarPower ((K ((BlockShape.uniform 2 d hd).size i)).pointwiseMul
        (determinantTwist H c)) n a) v = z i • v)
    (ω : Subgroup.center ((K (2 * d)).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
    (τ : letI := (D (2 * d)).topology;
      GenuineSmoothRep.{u, u, u} (leviPreimageCoefficientInclusion (BlockShape.uniform 2 d hd)
        ((K (2 * d)).pointwiseMul (determinantTwist H c))) ε)
    (hτ : IsGenuineMetaplecticTensorProduct (BlockShape.uniform 2 d hd) n
      ((K (2 * d)).pointwiseMul (determinantTwist H c)) hn (D (2 * d)) ε
      (fun i => K ((BlockShape.uniform 2 d hd).size i)) H c mB hA
      (fun i => D ((BlockShape.uniform 2 d hd).size i)) Nat.zero_lt_two ρ ω τ)
    (hred : ¬ (letI := (D (2 * d)).topology;
      ((kpNormalizedInduction ((K (2 * d)).pointwiseMul (determinantTwist H c)) (D (2 * d)) hn ε
        (BlockShape.uniform 2 d hd)).obj τ).obj.IsIrreducible)) :
    ∃ δ : KPFamilyRep K H c ε D (2 * d), (letI := (D (2 * d)).topology; δ.obj.IsIrreducible) ∧
      IsGenuineMetaplecticTensorProduct (BlockShape.uniform 2 d hd) n
        ((K (2 * d)).pointwiseMul (determinantTwist H c)) hn (D (2 * d)) ε
        (fun i => K ((BlockShape.uniform 2 d hd).size i)) H c mB hA
        (fun i => D ((BlockShape.uniform 2 d hd).size i)) Nat.zero_lt_two ρ ω
        ((kpNormalizedJacquet ((K (2 * d)).pointwiseMul (determinantTwist H c)) (D (2 * d)) hn ε
          (BlockShape.uniform 2 d hd)).obj δ) ∧
      (letI := (D (2 * d)).topology;
        ∃ f : δ.obj ⟶ ((kpNormalizedInduction ((K (2 * d)).pointwiseMul (determinantTwist H c))
          (D (2 * d)) hn ε (BlockShape.uniform 2 d hd)).obj τ).obj,
          Function.Injective (SmoothRep.hom f)) := by
  let : TopologicalSpace (σ₂).Extension := (D (2 * d)).topology
  let : IsTopologicalGroup (σ₂).Extension := (D (2 * d)).isTopologicalGroup
  have hU := kpRootShape_leviRootSubsetEquiv (2 * d) (B₂)
  let E1 := kpShapeLeviEquiv (σ₂) (D (2 * d)) (I₂) hU
  let A := SmoothRep.pullback E1 τ.obj
  let P := (kpNormalizedInduction (σ₂) (D (2 * d)) hn ε (B₂)).obj τ
  let hI : I₂ ⊆ Finset.univ := Finset.subset_univ _
  let V := (kpLeviInduction.{u, u} (σ₂) (D (2 * d)) hn hI).obj A
  let hV : SmoothRep.pullback (kpWholeLeviEquiv (σ₂) (D (2 * d))) P.obj ≅ V :=
    kpNormalizedInductionShapeIso (σ₂) (D (2 * d)) hn ε (I₂) hU τ
  have hAirr : A.IsIrreducible := (smoothPullback_isIrreducible_iff E1 τ.obj).mpr hτ.1
  have hAc : IsKPStandardCuspidal (σ₂) (D (2 * d)) hn (I₂) A :=
    isKPStandardCuspidal_pullback_of_tensor hn H c ε hA (σ₂) (D (2 * d)) (I₂) (B₂) hU
      Nat.zero_lt_two _ mB _ ρ hq ω τ hτ
  have hk : 0 + 1 < 2 := by norm_num
  let sw := BlockShape.adjacentSwap (B₂) 0 hk
  have hsw : sw ≠ 1 := by
    intro h
    have h1 : sw ⟨0, by norm_num⟩ = ⟨0, by norm_num⟩ := by rw [h]; rfl
    change Equiv.swap (⟨0, by norm_num⟩ : Fin 2) ⟨0 + 1, hk⟩ ⟨0, by norm_num⟩ =
      ⟨0, by norm_num⟩ at h1
    rw [Equiv.swap_apply_left] at h1
    exact absurd (congrArg Fin.val h1) (by norm_num)
  let w := kpUniformPermutationLift hd (σ₂) sw
  let hconj := kpUniformPermutationLift_normalizes_standard hd (σ₂) sw
  let A' := (conjugationFunctor w hconj).obj A
  have hA'irr : A'.IsIrreducible := (isIrreducible_conjugationFunctor_obj_iff w hconj A).2 hAirr
  have hJ : ∀ g : (σ₂).Extension, g ∈ kpStandardLevi (σ₂)
      (BlockShape.leviRootSubsetEquiv (2 * d) (BlockShape.adjacentMerge (B₂) 0 hk)) := by
    intro g
    change projection (σ₂) g ∈ (kpRootShape (2 * d)
      (BlockShape.leviRootSubsetEquiv (2 * d) (BlockShape.adjacentMerge (B₂) 0 hk))).leviSubgroup F
    rw [kpRootShape_leviRootSubsetEquiv]
    exact (BlockShape.adjacentMerge (B₂) 0 hk).singleBlock_leviEmbedding_surjective rfl F _
  have hwK : w ∈ kpStandardLevi (σ₂) Finset.univ := by
    rw [kpStandardLevi_univ]
    exact Subgroup.mem_top _
  have hwI : w ∉ kpStandardLevi (σ₂) (I₂) := by
    rw [kpStandardLevi, kpRootShape_leviRootSubsetEquiv]
    exact fun h => hsw ((kpUniformPermutationLift_mem_iff hd (σ₂) sw).mp h)
  have hwW : KPWeylAssociate (σ₂) (I₂) (I₂) w := ⟨_, projection_kpUniformPermutationLift hd (σ₂) sw⟩
  obtain ⟨s, e, he0, he1⟩ := kpLeviSelfJacquet_two_factor_filtration (σ₂) (D (2 * d)) hn
    kpLeviCuspidalGeometricLemma (I₂) Finset.univ hI A hAc w hwK hwI hwW hconj
    (fun g _ hgW hg => kpUniform_adjacentMerge_two_cosets hd (σ₂) hk g (hJ g) hgW hg)
  have hzτ : ∀ (i : Fin 2) (v : τ.obj), τ.obj.representation
      (coveredLeviBlockScalarPower (B₂) (σ₂) (fun i => K ((B₂).size i)) H c mB n i a) v =
        z i • v := fun i =>
    hτ.blockScalarPower_action (B₂) n (σ₂) hn (D (2 * d)) ε (fun i => K ((B₂).size i)) H c mB hA
      (fun i => D ((B₂).size i)) Nat.zero_lt_two i a (z i) (hzρ i)
  have hne := isEmpty_equiv_conj_of_blockScalars hd (σ₂) (D (2 * d))
    (fun i => K ((B₂).size i)) H c mB hA a τ.obj hτ.1 z hz hzτ sw hsw
  have hsize : ∀ i, (kpRootShape (2 * d) (I₂)).size i = d :=
    uniform_size_of_eq' _ (B₂) hU (fun _ => rfl)
  -- the induction is nonzero
  have hnt : Nontrivial V := by
    have hpieces (i : Fin 2) : Nonempty ((s.gradedRepresentation i).ρ.Equiv A.representation) ∨
        Nonempty ((s.gradedRepresentation i).ρ.Equiv A'.representation) := by
      obtain ⟨i, rfl⟩ := e.surjective i
      fin_cases i
      · exact Or.inl he0
      · exact Or.inr he1
    have hsimple : s.HasSimpleFactors := fun i => by
      rcases hpieces i with h | h
      · obtain ⟨φ⟩ := h
        exact CuspidalSupport.JacquetLength.isIrreducible_of_equiv φ.symm hAirr
      · obtain ⟨φ⟩ := h
        exact CuspidalSupport.JacquetLength.isIrreducible_of_equiv φ.symm hA'irr
    have hslen : repLength ((kpLeviJacquet.{u, u} (σ₂) (D (2 * d)) hn hI).obj V).representation =
        2 := repLength_eq_of_hasSimpleFactors s hsimple
    have hRnt : Nontrivial ((kpLeviJacquet.{u, u} (σ₂) (D (2 * d)) hn hI).obj V) :=
      repLength_pos_iff.mp (by rw [hslen]; norm_num)
    let : (kpLeviJacquet.{u, u} (σ₂) (D (2 * d)) hn hI).PreservesZeroMorphisms :=
      RepresentedParabolic.preservesZeroMorphisms_of_mapsShortExactIntertwiners _
        (kpLeviJacquet_mapsShortExactIntertwiners (σ₂) (D (2 * d)) hn hI
          ((kpLeviParabolicGeometry F (2 * d) n (σ₂) (D (2 * d)) hn).2.1 (I₂) Finset.univ hI))
    exact nontrivial_of_functor_obj (kpLeviJacquet.{u, u} (σ₂) (D (2 * d)) hn hI) V
  have hVred : ¬ V.IsIrreducible := by
    intro h
    apply hred
    rw [← smoothPullback_isIrreducible_iff (kpWholeLeviEquiv (σ₂) (D (2 * d)))]
    exact SmoothRep.isIrreducible_of_iso hV.symm h
  obtain ⟨S, hS0, hS1⟩ := SmoothRep.exists_proper_subrepresentation_of_not_irreducible V hVred
  obtain ⟨hSirr, -, ⟨ψ⟩, -⟩ := kpUniformRankOneJacquet_of_filtration (σ₂) (D (2 * d)) hn
    kpLeviCuspidalGeometricLemma kpLeviParabolicStages (I₂) Finset.univ hI hd hsize A A'
    hAirr hA'irr hAc hne s ⟨e, he0, he1⟩ S hS0 hS1
  let W := V.subrepresentation S
  let wh := kpWholeLeviEquiv (σ₂) (D (2 * d))
  let δ₀ : SmoothRep.{0, u, u} ℂ (σ₂).Extension := SmoothRep.pullback wh.symm W
  have hV_gen : ∀ (b : rootsOfUnity n F) (v : V),
      V.representation (wh.symm (inl (σ₂) b)) v = (ε.val b : ℂ) • v := by
    intro b v
    have hv : SmoothRep.hom hV.hom (SmoothRep.hom hV.inv v) = v := by
      change SmoothRep.hom (hV.inv ≫ hV.hom) v = v
      rw [hV.inv_hom_id]
      rfl
    rw [← hv, ← Representation.IntertwiningMap.isIntertwining _ _ (SmoothRep.hom hV.hom)]
    change SmoothRep.hom hV.hom (P.obj.representation (wh (wh.symm (inl (σ₂) b))) _) = _
    rw [ContinuousMulEquiv.apply_symm_apply]
    have hP : P.obj.representation (inl (σ₂) b) (SmoothRep.hom hV.inv v : P.obj) =
        (ε.val b : ℂ) • (SmoothRep.hom hV.inv v : P.obj) := P.property b _
    exact (congrArg (SmoothRep.hom hV.hom) hP).trans (map_smul _ _ _)
  have hδ₀ : (genuineSmoothProperty (inl (σ₂)) ε) δ₀ := by
    intro b v
    apply Subtype.ext
    exact hV_gen b v.val
  let δ : KPFamilyRep K H c ε D (2 * d) := ⟨δ₀, hδ₀⟩
  have hinc : ∃ f : δ.obj ⟶ P.obj, Function.Injective (SmoothRep.hom f) := by
    let ι : W ⟶ V := V.subtype S
    have hι : Function.Injective (SmoothRep.hom ι) :=
      (SmoothRep.subrepresentation_quotient_shortExact V S).1
    refine ⟨(SmoothRep.pullbackFunctor wh.symm).map (ι ≫ hV.inv) ≫
      (SmoothRep.pullbackSymmIso wh P.obj).hom, ?_⟩
    intro u v huv
    apply hι
    apply Langlands.Aubert.General.hom_hom_injective_of_iso hV.symm
    exact Langlands.Aubert.General.hom_hom_injective_of_iso (SmoothRep.pullbackSymmIso wh P.obj) huv
  refine ⟨δ, (smoothPullback_isIrreducible_iff wh.symm W).mpr hSirr, ?_, hinc⟩
  -- the Jacquet module of `δ` is `τ`
  let J := (kpNormalizedJacquet (σ₂) (D (2 * d)) hn ε (B₂)).obj δ
  let h1 := kpNormalizedJacquetShapeIso (σ₂) (D (2 * d)) hn ε (I₂) hU δ
  let h2 : SmoothRep.pullback wh δ₀ ≅ W := SmoothRep.pullbackSymmIso wh.symm W
  let h3 : (kpLeviJacquet.{u, u} (σ₂) (D (2 * d)) hn hI).obj W ≅ A := SmoothRep.mkIso ψ
  let iso : J.obj ≅ τ.obj :=
    (SmoothRep.pullbackSymmIso E1 J.obj).symm ≪≫
      (SmoothRep.pullbackFunctor E1.symm).mapIso
        (h1 ≪≫ (kpLeviJacquet.{u, u} (σ₂) (D (2 * d)) hn hI).mapIso h2 ≪≫ h3) ≪≫
      SmoothRep.pullbackSymmIso E1 τ.obj
  exact IsGenuineMetaplecticTensorProduct.of_iso (B₂) n (σ₂) hn (D (2 * d)) ε
    (fun i => K ((B₂).size i)) H c mB hA (fun i => D ((B₂).size i)) Nat.zero_lt_two
    (ObjectProperty.isoMk _ iso).symm hτ

end TwoBlocks

end Langlands.KazhdanPatterson
