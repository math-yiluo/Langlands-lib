import Langlands.Covering.KazhdanPatterson.KPRefinedInductionWeakSupport
import Langlands.Covering.KazhdanPatterson.KPConjugateFactorClasses
import Langlands.Covering.KazhdanPatterson.KPCoveredLeviTensorDecomposition
import Langlands.Covering.KazhdanPatterson.KPJacquetFiniteLength
import Langlands.Covering.KazhdanPatterson.KPSupportMatrixCombinatorics
import Langlands.Covering.KazhdanPatterson.RefinedCoverLeviFunctorIsos
import Langlands.Covering.KazhdanPatterson.KPLeviSocleDetection
import Langlands.Covering.KazhdanPatterson.KPLeviAdmissibility
import Langlands.Covering.KazhdanPatterson.KPSegment
import Langlands.Representation.Classification.LeftCuspidalDerivative.FirstBlock
import Langlands.Representation.Aubert.RefinementCuts
import Langlands.Representation.CuspidalSupport.AssociationLawsProof
import Langlands.Representation.CuspidalSupport.AssociationReduction

/-! # Cutting a weak cuspidal support of an irreducible genuine representation

Let `π` be an irreducible genuine representation of the cover of `GL_s(F)` embedded in the
normalized induction of an irreducible quasicuspidal metaplectic tensor product
`Z = (γ₁ ⊗ ⋯ ⊗ γₖ)_ω` on the covered Levi of a block shape `T`. If no block of `T` straddles the
coordinate `b`, the normalized Jacquet module of `π` along the composition `(b, s - b)` has an
irreducible subquotient `(σ₁ ⊗ σ₂)_ω'` whose factors have the classes of the `γ` in the first `b`
coordinates, respectively in the remaining coordinates, as weak cuspidal supports. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open Geometric (blockIndex)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

section PairShape

variable {s b t : ℕ} (hb : 0 < b) (ht : 0 < t) (h : b + t = s)

/-- The coordinates of the first block of the shape `(b, t)` are the first `b` coordinates. -/
theorem ofPair_index_zero_val (a : Fin ((BlockShape.ofPair b t hb ht h).size ⟨0, Nat.zero_lt_two⟩)) :
    (((BlockShape.ofPair b t hb ht h).index ⟨0, Nat.zero_lt_two⟩ a : Fin s) : ℕ) = a := by
  simp only [BlockShape.index, Function.Embedding.coeFn_mk, BlockShape.indexEquiv,
    Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply]
  simp

/-- A coordinate lies in the first block of the shape `(b, t)` exactly when it is less than `b`. -/
theorem blockIndex_ofPair_eq_zero_iff (x : Fin s) :
    blockIndex (BlockShape.ofPair b t hb ht h) x = ⟨0, Nat.zero_lt_two⟩ ↔ (x : ℕ) < b := by
  constructor
  · intro hx
    obtain ⟨a, rfl⟩ := Geometric.exists_index_of_blockIndex_eq _ hx
    rw [ofPair_index_zero_val]
    exact a.isLt
  · intro hx
    have hx' : x = (BlockShape.ofPair b t hb ht h).index ⟨0, Nat.zero_lt_two⟩ ⟨x, hx⟩ :=
      Fin.ext (by rw [ofPair_index_zero_val])
    rw [hx', Geometric.blockIndex_index]

/-- A coordinate lies in the second block of the shape `(b, t)` exactly when it is at least `b`. -/
theorem blockIndex_ofPair_eq_one_iff (x : Fin s) :
    blockIndex (BlockShape.ofPair b t hb ht h) x = ⟨1, Nat.one_lt_two⟩ ↔ b ≤ (x : ℕ) := by
  have h2 : (blockIndex (BlockShape.ofPair b t hb ht h) x : ℕ) < 2 :=
    (blockIndex (BlockShape.ofPair b t hb ht h) x).isLt
  have h0 := blockIndex_ofPair_eq_zero_iff hb ht h x
  constructor
  · intro h1
    by_contra hlt
    have := h0.mpr (lt_of_not_ge hlt)
    rw [h1] at this
    have h10 := congrArg Fin.val this
    simp at h10
  · intro hle
    apply Fin.ext
    have hne : (blockIndex (BlockShape.ofPair b t hb ht h) x : ℕ) ≠ 0 := fun h' =>
      absurd (h0.mp (Fin.ext h')) (not_lt.mpr hle)
    change (blockIndex (BlockShape.ofPair b t hb ht h) x : ℕ) = 1
    omega

/-- Two coordinates lie in a common block of `(b, t)` exactly when they lie on the same side
of `b`. -/
theorem blockIndex_ofPair_eq_iff (x y : Fin s) :
    blockIndex (BlockShape.ofPair b t hb ht h) x = blockIndex (BlockShape.ofPair b t hb ht h) y ↔
      ((x : ℕ) < b ↔ (y : ℕ) < b) := by
  have key : ∀ z : Fin s, blockIndex (BlockShape.ofPair b t hb ht h) z =
      if (z : ℕ) < b then ⟨0, Nat.zero_lt_two⟩ else ⟨1, Nat.one_lt_two⟩ := by
    intro z
    split_ifs with hz
    · exact (blockIndex_ofPair_eq_zero_iff hb ht h z).mpr hz
    · exact (blockIndex_ofPair_eq_one_iff hb ht h z).mpr (le_of_not_gt hz)
  rw [key x, key y]
  split_ifs with hx hy hy <;> simp [hx, hy]

/-- A block shape none of whose blocks straddles `b` refines the shape `(b, t)`. -/
theorem exists_refinement_ofPair (T : BlockShape s)
    (hcut : ∀ x y : Fin s, blockIndex T x = blockIndex T y → ((x : ℕ) < b ↔ (y : ℕ) < b)) :
    ∃ S' : Geometric.BlockRefinement (BlockShape.ofPair b t hb ht h),
      (BlockShape.ofPair b t hb ht h).flatten S' = T :=
  Aubert.exists_refinement_of_cuts_subset _ T
    ((Geometric.blockWeyl_le_iff_cuts_subset _ T).mp fun w hw a =>
      (blockIndex_ofPair_eq_iff hb ht h (w a) a).mpr (hcut (w a) a (hw a)))

end PairShape

section Admissible

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

include hn in
/-- Irreducible smooth representations of the covered Levi of a block shape are admissible. -/
theorem leviPreimage_isAdmissible_of_isIrreducible (C : BlockShape r) :
    letI := D.topology
    ∀ A : SmoothRep.{0, u, u} ℂ (leviPreimage C σ), A.IsIrreducible → A.IsAdmissible := by
  obtain ⟨I, rfl⟩ : ∃ I, kpRootShape r I = C := ⟨_, kpRootShape_leviRootSubsetEquiv r C⟩
  exact kpStandardLevi_isAdmissible_of_isIrreducible σ D hn kpLeviCuspidalTheory I

end Admissible

section Family

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
  (K : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- The cover `(K s).pointwiseMul (determinantTwist H c)` of `GL_s(F)`. -/
local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

/-- Heterogeneously equal members of the cover family have the same weak equivalence class. -/
theorem kpWeakClassOf_eq_of_heq {s t : ℕ} (hst : s = t) {x : KPFamilyRep K H c ε D s}
    {y : KPFamilyRep K H c ε D t} (hxy : HEq x y)
    (hx : letI := (D s).topology; x.obj.IsIrreducible)
    (hy : letI := (D t).topology; y.obj.IsIrreducible) :
    kpWeakClassOf hn K H c D ε x hx = kpWeakClassOf hn K H c D ε y hy := by
  subst hst
  obtain rfl := eq_of_heq hxy
  rfl

/-- Two presentations of one representation as a metaplectic tensor product on the same block
shape have factors of the same weak equivalence classes. -/
theorem kpWeakClassOf_eq_of_isGenuineMetaplecticTensorProduct
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) {s : ℕ} (T : BlockShape s)
    (m m' : NormalizedTwoCocycle.MapData (blockLeviCocycle T (fun k => K (T.size k)) H c)
      (𝒢 s) (MonoidHom.id _) (T.leviEmbedding F))
    (hT : 0 < T.length)
    (α β : ∀ k : Fin T.length, KPFamilyRep K H c ε D (T.size k))
    (hα : ∀ k, letI := (D (T.size k)).topology; (α k).obj.IsIrreducible)
    (hβ : ∀ k, letI := (D (T.size k)).topology; (β k).obj.IsIrreducible)
    (ω ω' : Subgroup.center (𝒢 s).Extension →* ℂˣ)
    (Z : KPGenuineLeviSmoothRep.{u, u} (𝒢 s) (D s).topology ε T)
    (hZ : IsGenuineMetaplecticTensorProduct T n (𝒢 s) hn (D s) ε (fun k => K (T.size k)) H c m
      hA (fun k => D (T.size k)) hT α ω Z)
    (hZ' : IsGenuineMetaplecticTensorProduct T n (𝒢 s) hn (D s) ε (fun k => K (T.size k)) H c m'
      hA (fun k => D (T.size k)) hT β ω' Z)
    (k : Fin T.length) :
    kpWeakClassOf hn K H c D ε (α k) (hα k) = kpWeakClassOf hn K H c D ε (β k) (hβ k) := by
  let : TopologicalSpace (𝒢 s).Extension := (D s).topology
  have h := kpWeakClassOf_eq_of_conjugate hn K H c D ε hA T T m m' hT hT
    (CuspidalSupport.conjugatesLevi_one (F := F) T)
    ((1 : leviPreimage T (𝒢 s)) : (𝒢 s).Extension) (by simp)
    (Aubert.General.conjugationMembership_inner (1 : leviPreimage T (𝒢 s))) α β hα hβ ω ω' Z Z
    hZ hZ' (Aubert.General.conjugationFunctorInnerIso 1 Z.obj) k
  have hk : CuspidalSupport.blockMap T T 1 k = k := by
    simp [CuspidalSupport.blockMap]
  rw [hk] at h
  exact h

/-- Transport of an irreducible representation of a covered standard Levi, which is a subquotient
of a Jacquet module and a subrepresentation of a relative induction, to the covered Levi of the
matching block shape. -/
theorem exists_genuineLevi_of_rootSubquotient {s : ℕ} (B₂ : BlockShape s)
    (S' : Geometric.BlockRefinement B₂) {I' J : Finset (Fin (s - 1))} (hJI' : J ⊆ I')
    (hI' : kpRootShape s I' = B₂) (hJ : kpRootShape s J = B₂.flatten S')
    (π : KPGenuineSmoothRep.{u, u} (𝒢 s) (D s).topology ε)
    (Z : letI := (D s).topology; SmoothRep.{0, u, u} ℂ (leviPreimage (B₂.flatten S') (𝒢 s)))
    (σ' : letI := (D s).topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi (𝒢 s) I'))
    (hσ' : letI := (D s).topology; σ'.IsIrreducible)
    (hsq : letI := (D s).topology
      σ'.IsSubquotient ((kpLeviJacquet.{u, u} (𝒢 s) (D s) hn (Finset.subset_univ I')).obj
        (SmoothRep.pullback (kpWholeLeviEquiv (𝒢 s) (D s)) π.obj)))
    (hsub : letI := (D s).topology
      SmoothRep.IsSubrepresentation σ' ((kpLeviInduction.{u, u} (𝒢 s) (D s) hn hJI').obj
        (SmoothRep.pullback (kpShapeLeviEquiv (𝒢 s) (D s) J hJ) Z))) :
    letI := (D s).topology
    ∃ σb : KPGenuineLeviSmoothRep.{u, u} (𝒢 s) (D s).topology ε B₂,
      σb.obj.IsIrreducible ∧
        σb.obj.IsSubquotient ((kpNormalizedJacquet (𝒢 s) (D s) hn ε B₂).obj π).obj ∧
        SmoothRep.IsSubrepresentation σb.obj
          ((refinedCoveredInductionFunctor.{u, u} B₂ S' (𝒢 s) (D s) hn).obj Z) := by
  let : TopologicalSpace (𝒢 s).Extension := (D s).topology
  subst hI'
  let rB := (kpNormalizedJacquet (𝒢 s) (D s) hn ε (kpRootShape s I')).obj π
  let eJ := kpNormalizedJacquetShapeIso (𝒢 s) (D s) hn ε I' rfl π
  have hsqB : σ'.IsSubquotient rB.obj :=
    (hsq.of_iso_right eJ.symm).of_iso_right (CuspidalSupport.smoothRepPullbackReflIso rB.obj)
  let σb : KPGenuineLeviSmoothRep.{u, u} (𝒢 s) (D s).topology ε (kpRootShape s I') :=
    ⟨σ', GenuineSmoothRep.property_of_subquotient _ ε hsqB rB.property⟩
  refine ⟨σb, hσ', hsqB, ?_⟩
  obtain ⟨f, hf⟩ := hsub
  let eR := refinedCoveredInductionKPLeviIso (𝒢 s) (D s) hn (kpRootShape s I') S' hJI' hJ rfl Z
  let eRefl := CuspidalSupport.smoothRepPullbackReflIso
    ((refinedCoveredInductionFunctor.{u, u} (kpRootShape s I') S' (𝒢 s) (D s) hn).obj Z)
  exact ⟨f ≫ eR.inv ≫ eRefl.hom, (SmoothRep.hom_hom_injective eRefl).comp
    ((SmoothRep.hom_hom_injective eR.symm).comp hf)⟩

set_option maxHeartbeats 4000000 in
/-- **Cutting a weak cuspidal support.** Let `π` be an irreducible genuine representation of the
cover of `GL_s(F)` that embeds in the normalized induction of an irreducible quasicuspidal genuine
representation `Z = (γ₁ ⊗ ⋯ ⊗ γₖ)_ω` of the covered Levi of `T`, and let `b + t = s` with
`b, t > 0` such that no block of `T` contains coordinates on both sides of `b`. Then the
normalized Jacquet module of `π` along `(b, t)` has a subquotient `(σ₁ ⊗ σ₂)_ω'` with `σ₁`, `σ₂`
irreducible, such that the classes of the `γ` on the blocks of `T` starting before `b` form a weak
cuspidal support of `σ₁` and the remaining classes one of `σ₂`. Map data with cochain `1` are
assumed to exist for all block shapes. -/
theorem exists_cut_subquotient_of_kpNormalizedInduction
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hmd : ∀ (s : ℕ) (C : BlockShape s), 0 < s → ∃ m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle C (fun k => K (C.size k)) H c) (𝒢 s) (MonoidHom.id _)
      (C.leviEmbedding F), ∀ g, m.cochain g = 1)
    {s : ℕ} (T : BlockShape s) (hT : 0 < T.length)
    (mT : NormalizedTwoCocycle.MapData (blockLeviCocycle T (fun k => K (T.size k)) H c)
      (𝒢 s) (MonoidHom.id _) (T.leviEmbedding F))
    (ωT : Subgroup.center (𝒢 s).Extension →* ℂˣ)
    (γ : ∀ k : Fin T.length, KPGenuineSmoothRep.{u, u} (𝒢 (T.size k)) (D (T.size k)).topology ε)
    (hγ : ∀ k, letI := (D (T.size k)).topology; (γ k).obj.IsIrreducible)
    (Z : KPGenuineLeviSmoothRep.{u, u} (𝒢 s) (D s).topology ε T)
    (hZ : IsGenuineMetaplecticTensorProduct T n (𝒢 s) hn (D s) ε (fun k => K (T.size k)) H c mT
      hA (fun k => D (T.size k)) hT γ ωT Z)
    (hZc : letI := (D s).topology
      IsKPLeviQuasicuspidal (𝒢 s) (D s) hn T Z.obj.representation)
    (π : KPGenuineSmoothRep.{u, u} (𝒢 s) (D s).topology ε)
    (hπ : letI := (D s).topology; π.obj.IsIrreducible)
    (hπZ : letI := (D s).topology
      π.obj.IsSubrepresentation ((kpNormalizedInduction (𝒢 s) (D s) hn ε T).obj Z).obj)
    (b t : ℕ) (hb : 0 < b) (ht : 0 < t) (h : b + t = s)
    (hcut : ∀ x y : Fin s, blockIndex T x = blockIndex T y → ((x : ℕ) < b ↔ (y : ℕ) < b)) :
    ∃ (σ : KPGenuineLeviSmoothRep.{u, u} (𝒢 s) (D s).topology ε (BlockShape.ofPair b t hb ht h))
      (σ₁ : KPGenuineSmoothRep.{u, u} (𝒢 b) (D b).topology ε)
      (σ₂ : KPGenuineSmoothRep.{u, u} (𝒢 t) (D t).topology ε)
      (m : NormalizedTwoCocycle.MapData
        (blockLeviCocycle (BlockShape.ofPair b t hb ht h)
          (fun l => K ((BlockShape.ofPair b t hb ht h).size l)) H c)
        (𝒢 s) (MonoidHom.id (rootsOfUnity n F)) ((BlockShape.ofPair b t hb ht h).leviEmbedding F))
      (ω : Subgroup.center (𝒢 s).Extension →* ℂˣ),
      (letI := (D b).topology; σ₁.obj.IsIrreducible) ∧
        (letI := (D t).topology; σ₂.obj.IsIrreducible) ∧
        (letI := (D s).topology;
          σ.obj.IsSubquotient
            ((kpNormalizedJacquet (𝒢 s) (D s) hn ε (BlockShape.ofPair b t hb ht h)).obj π).obj) ∧
        IsGenuineMetaplecticTensorProduct (BlockShape.ofPair b t hb ht h) n (𝒢 s) hn (D s) ε
          (fun l => K ((BlockShape.ofPair b t hb ht h).size l)) H c m hA
          (fun l => D ((BlockShape.ofPair b t hb ht h).size l)) Nat.zero_lt_two
          (blockPairFamily (T := fun k => KPGenuineSmoothRep.{u, u} (𝒢 k) (D k).topology ε)
            hb ht h σ₁ σ₂) ω σ ∧
        IsKPWeakCuspidalSupport hn hA K H c D ε σ₁
          (∑ k ∈ Finset.univ.filter
            (fun k : Fin T.length => ((T.index k ⟨0, T.positive k⟩ : Fin s) : ℕ) < b),
            {kpWeakClassOf hn K H c D ε (γ k) (hγ k)}) ∧
        IsKPWeakCuspidalSupport hn hA K H c D ε σ₂
          (∑ k ∈ Finset.univ.filter
            (fun k : Fin T.length => b ≤ ((T.index k ⟨0, T.positive k⟩ : Fin s) : ℕ)),
            {kpWeakClassOf hn K H c D ε (γ k) (hγ k)}) := by
  classical
  obtain ⟨S', hS'⟩ := exists_refinement_ofPair hb ht h T hcut
  subst hS'
  let : TopologicalSpace (𝒢 s).Extension := (D s).topology
  let : IsTopologicalGroup (𝒢 s).Extension := (D s).isTopologicalGroup
  -- Root subsets of the two shapes.
  let I' := BlockShape.leviRootSubsetEquiv s (BlockShape.ofPair b t hb ht h)
  let J := BlockShape.leviRootSubsetEquiv s ((BlockShape.ofPair b t hb ht h).flatten S')
  have hJI' : J ⊆ I' := leviRootSubsetEquiv_flatten_subset (BlockShape.ofPair b t hb ht h) S'
  have hI' : kpRootShape s I' = BlockShape.ofPair b t hb ht h :=
    kpRootShape_leviRootSubsetEquiv s _
  have hJ : kpRootShape s J = (BlockShape.ofPair b t hb ht h).flatten S' :=
    kpRootShape_leviRootSubsetEquiv s _
  let πU := SmoothRep.pullback (kpWholeLeviEquiv (𝒢 s) (D s)) π.obj
  let ZJ := SmoothRep.pullback (kpShapeLeviEquiv (𝒢 s) (D s) J hJ) Z.obj
  -- `π` embeds in `i^U_{I'} (i^{I'}_J Z)`.
  obtain ⟨ι₀, hι₀⟩ := hπZ
  let eInd := kpNormalizedInductionShapeIso (𝒢 s) (D s) hn ε J hJ Z
  let f₁ : πU ⟶ (kpLeviInduction.{u, u} (𝒢 s) (D s) hn (Finset.subset_univ J)).obj ZJ :=
    (SmoothRep.pullbackFunctor (kpWholeLeviEquiv (𝒢 s) (D s))).map ι₀ ≫ eInd.hom
  have hf₁ : Function.Injective (SmoothRep.hom f₁) :=
    (SmoothRep.hom_hom_injective eInd).comp hι₀
  obtain ⟨est⟩ := (kpLeviParabolicStages F s n (𝒢 s) (D s) hn).2 J I' Finset.univ hJI'
    (Finset.subset_univ I')
  let Y := (kpLeviInduction.{u, u} (𝒢 s) (D s) hn hJI').obj ZJ
  let f₂ : πU ⟶ (kpLeviInduction.{u, u} (𝒢 s) (D s) hn (Finset.subset_univ I')).obj Y :=
    f₁ ≫ (est.app ZJ).inv
  have hf₂ : Function.Injective (SmoothRep.hom f₂) :=
    (SmoothRep.hom_hom_injective (est.app ZJ).symm).comp hf₁
  -- Frobenius reciprocity gives a nonzero map `r^U_{I'} π → Y`.
  have hπU : πU.IsIrreducible := (smoothPullback_isIrreducible_iff _ π.obj).mpr hπ
  let : πU.representation.IsIrreducible := hπU
  let : Nontrivial πU := CuspidalSupport.nontrivial_of_isIrreducible πU.representation
  let Ind := kpLeviInduction.{u, u} (𝒢 s) (D s) hn (Finset.subset_univ I')
  have hInd := kpLeviInduction_mapsShortExactIntertwiners (𝒢 s) (D s) hn (Finset.subset_univ I')
    ((kpLeviParabolicGeometry F s n (𝒢 s) (D s) hn).2.2.1 I' Finset.univ (Finset.subset_univ I'))
  let : Ind.PreservesZeroMorphisms :=
    Aubert.General.RepresentedParabolic.preservesZeroMorphisms_of_mapsShortExactIntertwiners Ind
      hInd
  have hf₂0 : f₂ ≠ 0 := by
    intro h0
    exact LinearMap.ne_zero_of_injective hf₂
      (congrArg (fun f => (SmoothRep.hom f).toLinearMap) h0)
  let adj := kpLeviFirstAdjunction (𝒢 s) (D s) hn (Finset.subset_univ I')
  let q := (adj.homEquiv πU Y).symm f₂
  have hq : SmoothRep.hom q ≠ 0 := by
    intro hq0
    have hq' : q = 0 := congrArg (fun f => SmoothRep.ofHom f) hq0
    have h1 := (adj.homEquiv πU Y).apply_symm_apply f₂
    change (adj.homEquiv πU Y) q = f₂ at h1
    rw [hq', Adjunction.homEquiv_unit] at h1
    exact hf₂0 (by simpa only [Functor.map_zero, Limits.comp_zero] using h1.symm)
  have hfin := kpLeviJacquet_hasFiniteLength_of_isIrreducible (𝒢 s) (D s) hn
    (Finset.subset_univ I') πU hπU
  obtain ⟨σ', hσ', hsq, hsub⟩ :=
    Classification.LeftCuspidalDerivative.exists_irreducible_of_hom_ne_zero hfin q hq
  obtain ⟨σb, hσb, hσbsq, hσbsub⟩ := exists_genuineLevi_of_rootSubquotient hn K H c D ε
    (BlockShape.ofPair b t hb ht h) S' hJI' hI' hJ π Z.obj σ' hσ' hsq hsub
  -- `σb` is a metaplectic tensor product of two factors.
  have : NeZero n := ⟨fun h0 => hn (by rw [h0, Nat.cast_zero])⟩
  obtain ⟨m₂, hm₂⟩ := hmd s (BlockShape.ofPair b t hb ht h) (by omega)
  have hadm₂ : σb.obj.IsAdmissible :=
    leviPreimage_isAdmissible_of_isIrreducible (𝒢 s) (D s) hn _ σb.obj hσb
  obtain ⟨π', ω, hπ', hσbMTP⟩ := exists_isGenuineMetaplecticTensorProduct_of_isAdmissible
    (BlockShape.ofPair b t hb ht h) n (𝒢 s) hn (D s) ε
    (fun l => K ((BlockShape.ofPair b t hb ht h).size l)) H c m₂ hA
    (fun l => D ((BlockShape.ofPair b t hb ht h).size l)) Nat.zero_lt_two σb hσb hadm₂
  -- Weak cuspidal supports of the two factors.
  choose mᵢ hmᵢ using fun i => hmd _ (S' i) ((BlockShape.ofPair b t hb ht h).positive i)
  obtain ⟨m₀, hm₀⟩ := hmd s ((BlockShape.ofPair b t hb ht h).flatten S') (by omega)
  have hS : ∀ i, 0 < (S' i).length := fun i =>
    CuspidalSupport.length_pos_of_pos (S' i) ((BlockShape.ofPair b t hb ht h).positive i)
  obtain ⟨ι, hι⟩ := hσbsub
  let : σb.obj.representation.IsIrreducible := hσb
  let : Nontrivial σb.obj := CuspidalSupport.nontrivial_of_isIrreducible σb.obj.representation
  have hι0 : ι ≠ 0 := by
    intro h0
    exact LinearMap.ne_zero_of_injective hι
      (congrArg (fun f => (SmoothRep.hom f).toLinearMap) h0)
  have hZirr : Z.obj.IsIrreducible := hZ.1
  obtain ⟨α, hα, ω₀, hZα, hwcs⟩ := isKPWeakCuspidalSupport_of_refinedCoveredInduction
    (BlockShape.ofPair b t hb ht h) S' K hn H c ε D m₂ Nat.zero_lt_two π' σb mᵢ m₀ hS hT hm₂ hmᵢ
    hm₀ ω hσbMTP hπ'
    (fun i => kpNormalizedJacquet_hasFiniteLength_of_isIrreducible _ (D _) hn ε (S' i) (π' i)
      (hπ' i))
    (fun i => leviPreimage_isAdmissible_of_isIrreducible _ (D _) hn (S' i))
    Z hZirr (leviPreimage_isAdmissible_of_isIrreducible (𝒢 s) (D s) hn _ Z.obj hZirr) hZc ι hι0
  -- The classes of `α` are those of `γ`.
  have hfac := kpWeakClassOf_eq_of_isGenuineMetaplecticTensorProduct hn K H c D ε hA _ mT m₀ hT
    γ α hγ hα ωT ω₀ Z hZ hZα
  have hlabel : ∀ (i : Fin (BlockShape.ofPair b t hb ht h).length) (k : Fin ((BlockShape.ofPair b t hb ht h).flatten S').length),
      flattenCoarseLabel (BlockShape.ofPair b t hb ht h) S' k = i ↔
        blockIndex (BlockShape.ofPair b t hb ht h)
          (((BlockShape.ofPair b t hb ht h).flatten S').index k
            ⟨0, ((BlockShape.ofPair b t hb ht h).flatten S').positive k⟩) = i := by
    intro i k
    rw [blockIndex_eq_flattenCoarseLabel (BlockShape.ofPair b t hb ht h) S',
      Geometric.blockIndex_index]
  have hmult : ∀ i : Fin (BlockShape.ofPair b t hb ht h).length,
      Multiset.map (fun j => kpWeakClassOf hn K H c D ε
          (nestedRankRep (BlockShape.ofPair b t hb ht h) S' K H c ε D α i j)
          (isIrreducible_nestedRankRep (BlockShape.ofPair b t hb ht h) S' K H c ε D α hα i j))
          Finset.univ.val =
        ∑ k ∈ Finset.univ.filter (fun k =>
          flattenCoarseLabel (BlockShape.ofPair b t hb ht h) S' k = i),
          {kpWeakClassOf hn K H c D ε (γ k) (hγ k)} := by
    intro i
    rw [sum_filter_flattenCoarseLabel_eq_map]
    refine Multiset.map_congr rfl fun j _ => ?_
    rw [hfac]
    exact kpWeakClassOf_eq_of_heq hn K H c D ε
      ((BlockShape.ofPair b t hb ht h).flatten_size_flattenBlockEquiv S' ⟨i, j⟩).symm
      (nestedRankRep_heq (BlockShape.ofPair b t hb ht h) S' K H c ε D α i j) _ _
  have hfam : π' = blockPairFamily (T := fun k => KPGenuineSmoothRep.{u, u} (𝒢 k) (D k).topology ε)
      hb ht h (π' ⟨0, Nat.zero_lt_two⟩) (π' ⟨1, Nat.one_lt_two⟩) := by
    funext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨k + 2, hk⟩ => exact absurd hk (by change ¬ (k + 2 < 2); omega)
  refine ⟨σb, π' ⟨0, Nat.zero_lt_two⟩, π' ⟨1, Nat.one_lt_two⟩, m₂, ω, hπ' _, hπ' _, hσbsq,
    ?_, ?_, ?_⟩
  · rw [← hfam]
    exact hσbMTP
  · have hw := hwcs ⟨0, Nat.zero_lt_two⟩
    rw [hmult] at hw
    have hfilt : Finset.univ.filter
        (fun k : Fin ((BlockShape.ofPair b t hb ht h).flatten S').length =>
          ((((BlockShape.ofPair b t hb ht h).flatten S').index k
            ⟨0, ((BlockShape.ofPair b t hb ht h).flatten S').positive k⟩ : Fin s) : ℕ) < b) =
        Finset.univ.filter (fun k =>
          flattenCoarseLabel (BlockShape.ofPair b t hb ht h) S' k = ⟨0, Nat.zero_lt_two⟩) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hlabel, blockIndex_ofPair_eq_zero_iff]
    rw [hfilt]
    exact hw
  · have hw := hwcs ⟨1, Nat.one_lt_two⟩
    rw [hmult] at hw
    have hfilt : Finset.univ.filter
        (fun k : Fin ((BlockShape.ofPair b t hb ht h).flatten S').length =>
          b ≤ ((((BlockShape.ofPair b t hb ht h).flatten S').index k
            ⟨0, ((BlockShape.ofPair b t hb ht h).flatten S').positive k⟩ : Fin s) : ℕ)) =
        Finset.univ.filter (fun k =>
          flattenCoarseLabel (BlockShape.ofPair b t hb ht h) S' k = ⟨1, Nat.one_lt_two⟩) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hlabel, blockIndex_ofPair_eq_one_iff]
    rw [hfilt]
    exact hw

end Family

end Langlands.KazhdanPatterson
