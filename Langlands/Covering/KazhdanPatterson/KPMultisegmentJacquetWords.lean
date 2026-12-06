import Langlands.Covering.KazhdanPatterson.KPUniformProfileShuffle
import Langlands.Covering.KazhdanPatterson.KPUniformWords
import Langlands.Covering.KazhdanPatterson.KPMultisegmentProduct
import Langlands.Covering.KazhdanPatterson.KPMultisegmentCuspidalRefinement
import Langlands.Covering.KazhdanPatterson.KPRefinedInductionWeakSupport
import Langlands.Covering.KazhdanPatterson.KPWeakCuspidalSupportUniform
import Langlands.Covering.KazhdanPatterson.KPAdjacentReducibility
import Langlands.Covering.KazhdanPatterson.RefinedCoverLeviFunctorIsos
import Langlands.Covering.KazhdanPatterson.CoverParabolicFunctorComparison
import Langlands.Covering.KazhdanPatterson.KPSegmentSocleFullWord
import Langlands.Covering.KazhdanPatterson.KPSegmentInductionDuality
import Langlands.Covering.KazhdanPatterson.KPSupportMatrixCut
import Langlands.Covering.KazhdanPatterson.KPMetaplecticTensorCuspidality
import Langlands.Covering.KazhdanPatterson.KPStandardLeviCuspidality
import Langlands.Covering.KazhdanPatterson.KPLeviAdmissibility
import Langlands.Covering.KazhdanPatterson.CoverCuspidalTheoryProof
import Langlands.Representation.Exponents.CuspidalInductionJacquetConstituentReduction
import Langlands.Representation.Tensor.SmoothSubquotients
import Langlands.Representation.Smooth.IrreducibleRealization
import Langlands.Combinatorics.ShuffleInterleaving
import Langlands.Tactic.KernelApplication
import Langlands.Covering.KazhdanPatterson.KPWeakClassScalarValues

/-! # Cuspidal Jacquet words of a product of segment representations -/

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

/-- Conjugation commutes with reading a representation of the covered Levi of a block shape on
the standard covered Levi of a root subset with that shape. -/
def kpShapeLeviConjugationIso (I : Finset (Fin (r - 1))) {B : BlockShape r}
    (hB : kpRootShape r I = B) (g : σ.Extension)
    (h : ∀ x : σ.Extension, x ∈ leviPreimage B σ ↔ g⁻¹ * x * g ∈ leviPreimage B σ)
    (h' : ∀ x : σ.Extension, x ∈ kpStandardLevi σ I ↔ g⁻¹ * x * g ∈ kpStandardLevi σ I)
    (A : letI := D.topology; SmoothRep.{0, u, u} ℂ (leviPreimage B σ)) :
    letI := D.topology
    letI := D.isTopologicalGroup
    SmoothRep.pullback (kpShapeLeviEquiv σ D I hB) ((conjugationFunctor g h).obj A) ≅
      (conjugationFunctor g h').obj (SmoothRep.pullback (kpShapeLeviEquiv σ D I hB) A) := by
  letI : TopologicalSpace σ.Extension := D.topology
  letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  subst hB
  exact CuspidalSupport.smoothRepPullbackReflIso _ ≪≫
    (conjugationFunctor g h').mapIso (CuspidalSupport.smoothRepPullbackReflIso A).symm

/-- A morphism between two isomorphisms is zero only if the composite is zero. -/
private theorem iso_comp_comp_iso_ne_zero {G : Type u} [Group G] [TopologicalSpace G]
    {A A' X X' : SmoothRep.{0, u, u} ℂ G} (e : A' ≅ A) (φ : A ⟶ X) (e' : X ≅ X')
    (hφ : φ ≠ 0) : e.hom ≫ φ ≫ e'.hom ≠ 0 := by
  intro h
  apply hφ
  have h' : e.inv ≫ (e.hom ≫ φ ≫ e'.hom) ≫ e'.inv = 0 := by
    rw [h, Limits.zero_comp, Limits.comp_zero]
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc] using h'

/-- A nonzero morphism between the readings of two representations on the standard covered
Levi of a root subset comes from a nonzero morphism between the representations. -/
theorem exists_ne_zero_of_kpShapeLeviEquiv_pullback (I : Finset (Fin (r - 1)))
    {B : BlockShape r} (hB : kpRootShape r I = B)
    (A X : letI := D.topology; SmoothRep.{0, u, u} ℂ (leviPreimage B σ))
    (φ : letI := D.topology
      SmoothRep.pullback (kpShapeLeviEquiv σ D I hB) A ⟶
        SmoothRep.pullback (kpShapeLeviEquiv σ D I hB) X)
    (hφ : φ ≠ 0) :
    letI := D.topology
    ∃ φ₀ : A ⟶ X, φ₀ ≠ 0 := by
  let _ : TopologicalSpace σ.Extension := D.topology
  subst hB
  exact ⟨(CuspidalSupport.smoothRepPullbackReflIso A).inv ≫ φ ≫
    (CuspidalSupport.smoothRepPullbackReflIso X).hom,
    iso_comp_comp_iso_ne_zero (CuspidalSupport.smoothRepPullbackReflIso A).symm φ
      (CuspidalSupport.smoothRepPullbackReflIso X) hφ⟩

/-- Pulling back a morphism along an isomorphism of groups preserves nonvanishing. -/
theorem pullbackFunctor_map_ne_zero {G G' : Type u} [Group G] [TopologicalSpace G]
    [Group G'] [TopologicalSpace G'] (e : G' ≃ₜ* G) {A X : SmoothRep.{0, u, u} ℂ G}
    (f : A ⟶ X) (hf : f ≠ 0) : (SmoothRep.pullbackFunctor e).map f ≠ 0 := by
  intro h
  apply hf
  apply SmoothRep.hom_ext'
  ext v
  have h' := congrArg
    (fun φ : SmoothRep.pullback e A ⟶ SmoothRep.pullback e X => SmoothRep.hom φ v) h
  exact h'

end OneCover

section Family

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

/-- Weak classes agree along an equality of ranks and a heterogeneous equality of
representations. -/
theorem kpWeakClassOf_congr {s t : ℕ} (h : s = t) {x : KPFamilyRep K H c ε D s}
    {y : KPFamilyRep K H c ε D t} (hxy : HEq x y)
    (hx : letI := (D s).topology; x.obj.IsIrreducible)
    (hy : letI := (D t).topology; y.obj.IsIrreducible) :
    kpWeakClassOf hn K H c D ε x hx = kpWeakClassOf hn K H c D ε y hy :=
  kpWeakClassOf_eq_of_heq hn K H c D ε h hxy hx hy

local notation "𝒢" => fun s : ℕ => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

/-- Comparison data between the block cocycle of a shape and the cover in the family. -/
abbrev KPShapeComparison {s : ℕ} (B : BlockShape s) :=
  NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c) (𝒢 s)
    (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F)

set_option maxHeartbeats 4000000 in
/-- **A cuspidal Jacquet quotient of an induced representation.** Let `P` be the normalized
induction of `τB` from the covered Levi of a shape `B`, let `S` refine `B` to the uniform shape
`(d₀, …, d₀)`, and let `τ` be a metaplectic tensor product of quasicuspidal `π i` (the
predicate `IsGenuineMetaplecticTensorProduct` includes irreducibility of `τ`). A nonzero morphism from the uniform normalized Jacquet module of `P` to `τ` yields a block
permutation `e` that keeps the order of the uniform blocks inside each block of `B`, and a
nonzero morphism from the refined Jacquet module of `τB` to a metaplectic tensor product of
the `π (e i)` on the refined shape. -/
theorem exists_blockShuffle_refinedJacquet_ne_zero {N d₀ : ℕ} (hd : 0 < d₀) (hN : 0 < N)
    (B : BlockShape (N * d₀)) (S : BlockRefinement B)
    (hCU : B.flatten S = BlockShape.uniform N d₀ hd)
    (τB : KPGenuineLeviSmoothRep.{u, u} (𝒢 (N * d₀)) (D (N * d₀)).topology ε B)
    (hτB : letI := (D (N * d₀)).topology; τB.obj.IsIrreducible)
    (P : KPGenuineSmoothRep.{u, u} (𝒢 (N * d₀)) (D (N * d₀)).topology ε)
    (eP : P ≅ (kpNormalizedInduction (𝒢 (N * d₀)) (D (N * d₀)) hn ε B).obj τB)
    (m : KPShapeComparison (K := K) (H := H) (c := c) (BlockShape.uniform N d₀ hd))
    (ω : Subgroup.center (𝒢 (N * d₀)).Extension →* ℂˣ)
    (π : ∀ i : Fin (BlockShape.uniform N d₀ hd).length,
      KPGenuineSmoothRep.{u, u} (𝒢 ((BlockShape.uniform N d₀ hd).size i))
        (D ((BlockShape.uniform N d₀ hd).size i)).topology ε)
    (hπq : ∀ i, letI := (D ((BlockShape.uniform N d₀ hd).size i)).topology
      IsKPQuasicuspidal (𝒢 ((BlockShape.uniform N d₀ hd).size i))
        (D ((BlockShape.uniform N d₀ hd).size i)) hn (π i).obj.representation)
    (τ : KPGenuineLeviSmoothRep.{u, u} (𝒢 (N * d₀)) (D (N * d₀)).topology ε
      (BlockShape.uniform N d₀ hd))
    (hτ : IsGenuineMetaplecticTensorProduct (BlockShape.uniform N d₀ hd) n (𝒢 (N * d₀)) hn
      (D (N * d₀)) ε (fun i => K ((BlockShape.uniform N d₀ hd).size i)) H c m hA
      (fun i => D ((BlockShape.uniform N d₀ hd).size i)) hN π ω τ)
    (f : letI := (D (N * d₀)).topology
      ((kpNormalizedJacquet (𝒢 (N * d₀)) (D (N * d₀)) hn ε (BlockShape.uniform N d₀ hd)).obj
        P).obj ⟶ τ.obj)
    (hf : f ≠ 0) :
    ∃ e : Equiv.Perm (Fin N),
      IsKPUniformBlockShuffle hd (BlockShape.leviRootSubsetEquiv (N * d₀) B) e ∧
      ∀ (α : ∀ k : Fin (B.flatten S).length, KPFamilyRep K H c ε D ((B.flatten S).size k)),
        HEq α (fun i : Fin (BlockShape.uniform N d₀ hd).length => π (e i)) →
        ∀ (mC : KPShapeComparison (K := K) (H := H) (c := c) (B.flatten S))
          (hCpos : 0 < (B.flatten S).length),
        ∃ X : KPGenuineLeviSmoothRep.{u, u} (𝒢 (N * d₀)) (D (N * d₀)).topology ε (B.flatten S),
          IsGenuineMetaplecticTensorProduct (B.flatten S) n (𝒢 (N * d₀)) hn (D (N * d₀)) ε
            (fun k => K ((B.flatten S).size k)) H c mC hA (fun k => D ((B.flatten S).size k))
            hCpos α ω X ∧
          (letI := (D (N * d₀)).topology
           ∃ φ : (refinedCoveredFineJacquetFunctor.{u, u} B S (𝒢 (N * d₀)) (D (N * d₀)) hn).obj
              τB.obj ⟶ X.obj, φ ≠ 0) := by
  let : TopologicalSpace (𝒢 (N * d₀)).Extension := (D (N * d₀)).topology
  let : IsTopologicalGroup (𝒢 (N * d₀)).Extension := (D (N * d₀)).isTopologicalGroup
  let I := BlockShape.leviRootSubsetEquiv (N * d₀) (BlockShape.uniform N d₀ hd)
  have hU : kpRootShape (N * d₀) I = BlockShape.uniform N d₀ hd :=
    kpRootShape_leviRootSubsetEquiv _ _
  let J := BlockShape.leviRootSubsetEquiv (N * d₀) B
  have hJ : kpRootShape (N * d₀) J = B := kpRootShape_leviRootSubsetEquiv _ _
  have hC₀ : kpRootShape (N * d₀) I = B.flatten S := hU.trans hCU.symm
  have hIJ : I ⊆ J := by
    have h := leviRootSubsetEquiv_flatten_subset B S
    rw [hCU] at h
    exact h
  let τ' := SmoothRep.pullback (kpShapeLeviEquiv (𝒢 (N * d₀)) (D (N * d₀)) I hU) τ.obj
  have hirr : τ'.IsIrreducible := (isIrreducible_comp_continuousMulEquiv_iff _ _).mpr hτ.1
  have hc : IsKPStandardCuspidal (𝒢 (N * d₀)) (D (N * d₀)) hn I τ' :=
    isKPStandardCuspidal_of_shape _ _ hn I hU τ.obj (kpMetaplecticTensor_quasicuspidal (hτ := hτ) (hFactors := hπq))
  let A := SmoothRep.pullback (kpShapeLeviEquiv (𝒢 (N * d₀)) (D (N * d₀)) J hJ) τB.obj
  have hAirr : A.IsIrreducible := (isIrreducible_comp_continuousMulEquiv_iff _ _).mpr hτB
  have hAadm : A.IsAdmissible :=
    kpStandardLevi_isAdmissible_of_isIrreducible _ _ hn kpLeviCuspidalTheory J A hAirr
  -- the profile `1` of the induction of `A`
  let k := kpWholeLeviEquiv (𝒢 (N * d₀)) (D (N * d₀))
  let iB := kpNormalizedInductionShapeIso (𝒢 (N * d₀)) (D (N * d₀)) hn ε J hJ τB
  let eP' : SmoothRep.pullback k P.obj ≅
      SmoothRep.pullback k ((kpNormalizedInduction (𝒢 (N * d₀)) (D (N * d₀)) hn ε B).obj τB).obj :=
    (SmoothRep.pullbackFunctor k).mapIso ((ObjectProperty.ι _).mapIso eP)
  let jP := kpNormalizedJacquetShapeIso (𝒢 (N * d₀)) (D (N * d₀)) hn ε I hU P
  let E₁ := ((kpLeviJacquet.{u, u} (𝒢 (N * d₀)) (D (N * d₀)) hn
    (Finset.subset_univ I)).mapIso (eP' ≪≫ iB)).symm ≪≫ jP.symm
  let E₂ := (kpUniformWordOneIso hd (𝒢 (N * d₀)) (D (N * d₀)) τ').symm
  let φ₁ := (SmoothRep.pullbackFunctor (kpShapeLeviEquiv (𝒢 (N * d₀)) (D (N * d₀)) I hU)).map f
  have hprof : HasKPUniformProfile hd (𝒢 (N * d₀)) (D (N * d₀)) hn τ'
      ((kpLeviInduction.{u, u} (𝒢 (N * d₀)) (D (N * d₀)) hn (Finset.subset_univ J)).obj A) 1 :=
    ⟨E₁.hom ≫ φ₁ ≫ E₂.hom, iso_comp_comp_iso_ne_zero E₁ φ₁ E₂ (pullbackFunctor_map_ne_zero _ f hf)⟩
  obtain ⟨e, hshuf, hgex⟩ := HasKPUniformProfile.exists_blockShuffle τ' hirr hc hIJ A hAadm hprof
  rw [one_mul] at hgex
  obtain ⟨g, hg⟩ := hgex
  -- the conjugate of `τ` by the lift of `e` is the tensor product of the `π (e i)`
  let t := kpUniformPermutationLift hd (𝒢 (N * d₀)) e
  have htn := kpUniformPermutationLift_normalizes hd (𝒢 (N * d₀)) e
  let τc := kpGenuineLeviConjugate (BlockShape.uniform N d₀ hd) (𝒢 (N * d₀)) (D (N * d₀)) ε t
    htn τ
  have hτc := IsGenuineMetaplecticTensorProduct.uniform_permutation (hd := hd)
    (σ := 𝒢 (N * d₀)) (D := D (N * d₀)) (hn := hn) (ε := ε) (K := K d₀) (H := H) (c := c)
    (m := m) (hexp := hA) (hk := hN) (D₀ := D d₀) π ω τ hτ e t
    (projection_kpUniformPermutationLift hd _ e) htn
  let Ec := kpShapeLeviConjugationIso (𝒢 (N * d₀)) (D (N * d₀)) I hU t htn
    (kpUniformPermutationLift_normalizes_standard hd (𝒢 (N * d₀)) e) τ.obj
  refine ⟨e, hshuf, ?_⟩
  intro α hα mC hCpos
  obtain ⟨X, hX, ⟨eX⟩⟩ := exists_tensor_of_rootShape_eq K hn H c ε D hA I
    (BlockShape.uniform N d₀ hd) (B.flatten S) hU hC₀ hN hCpos _ α hα.symm m mC ω τc hτc
  let R := refinedCoveredFineJacquetKPLeviIso (𝒢 (N * d₀)) (D (N * d₀)) hn B S hIJ hC₀ hJ τB.obj
  let E₃ := Ec.symm ≪≫ eX
  refine ⟨X, hX, ?_⟩
  exact exists_ne_zero_of_kpShapeLeviEquiv_pullback (𝒢 (N * d₀)) (D (N * d₀)) I hC₀ _ _
    (R.hom ≫ g ≫ E₃.hom) (iso_comp_comp_iso_ne_zero R g E₃ hg)

/-- Members of heterogeneously equal families on equal shapes agree at matching positions. -/
private theorem heq_apply_of_shape_eq {s : ℕ} {C U : BlockShape s} (h : C = U)
    {α : ∀ k : Fin C.length, KPFamilyRep K H c ε D (C.size k)}
    {β : ∀ k : Fin U.length, KPFamilyRep K H c ε D (U.size k)} (hαβ : HEq α β)
    (k : Fin C.length) : HEq (α k) (β (Fin.cast (congrArg BlockShape.length h) k)) := by
  subst h
  obtain rfl := eq_of_heq hαβ
  rfl

/-- The first coordinate of a block does not change along an equality of shapes. -/
private theorem index_zero_of_shape_eq {s : ℕ} {C U : BlockShape s} (h : C = U)
    (k : Fin C.length) :
    U.index (Fin.cast (congrArg BlockShape.length h) k) ⟨0, U.positive _⟩ =
      C.index k ⟨0, C.positive k⟩ := by
  subst h
  rfl

namespace KPCuspidalSegment

/-- The word `[ρ ν_ρ ^ a], …, [ρ ν_ρ ^ b]` of weak classes of the members of a cuspidal
segment, in increasing order. -/
def weakWord (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) :
    List (KPWeakClass hn K H c D ε) :=
  List.ofFn fun i : Fin Δ.val.length => Δ.memberWeakClass i

set_option maxHeartbeats 4000000 in
/-- The full-word formula (Kaplan–Lapid–Zou, Proposition 7.2) for the socle of a cuspidal
segment: the normalized Jacquet module of `Z(Δ)_ω` along the cuspidal shape of `Δ` is the
metaplectic tensor product of the members of `Δ`, for every comparison `m'`. -/
theorem isGenuineMetaplecticTensorProduct_socleJacquet
    (hskew : ∀ x y : Fˣ, H y x = (H x y)⁻¹)
    (hrad : ∀ x : Fˣ, (∀ y, H x y = 1) ↔ ∃ z, z ^ n = x)
    (hdiag : ∀ k (t v : Fin k → Fˣ),
      (𝒢 k) (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hmap : ∀ s, 0 < s → ∀ C : BlockShape s, KPShapeComparison (K := K) (H := H) (c := c) C)
    (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    (ω : Subgroup.center (𝒢 Δ.val.degree).Extension →* ℂˣ)
    (Z : KPGenuineSmoothRep.{u, u} (𝒢 Δ.val.degree) (D Δ.val.degree).topology ε)
    (hZ : IsKPSegmentSocle hn hA K H c D ε Δ.val ω Z)
    (m' : KPShapeComparison (K := K) (H := H) (c := c) Δ.val.shape) :
    IsGenuineMetaplecticTensorProduct Δ.val.shape n (𝒢 Δ.val.degree) hn (D Δ.val.degree) ε
      (fun i => K (Δ.val.shape.size i)) H c m' hA (fun i => D (Δ.val.shape.size i))
      Δ.val.length_pos Δ.val.factors ω
      (letI := (D Δ.val.degree).topology
       (kpNormalizedJacquet (𝒢 Δ.val.degree) (D Δ.val.degree) hn ε Δ.val.shape).obj Z) := by
  have : NeZero n := ⟨fun h => hn (by rw [h, Nat.cast_zero])⟩
  obtain ⟨Δ₀, ⟨hbase, hquasi⟩, hexpo⟩ := Δ
  exact KPSegment.socle_fullWord hn hA K H c D ε Δ₀ hskew hrad hdiag hmap hbase hquasi _ hexpo
    (Or.inl rfl) ω Z hZ m'

end KPCuspidalSegment

namespace KPMultisegmentOrdering

/-- The words of the segments of an ordering, in the order of the ordering. -/
def segmentWords {r : ℕ} (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r) :
    List (List (KPWeakClass hn K H c D ε)) :=
  List.ofFn fun i => (d.segments i).weakWord

set_option maxHeartbeats 4000000 in
/-- **Cuspidal words of the refined Jacquet module of a product of segment socles.** Let `τB` be
a metaplectic tensor product of socles `Z(Δᵢ)` on the shape of an ordering `d`, and let `X` be a
metaplectic tensor product of irreducible `α k` on the cuspidal shape of `d`. If the refined
Jacquet module of `τB` along the cuspidal refinement has a nonzero morphism to `X`, then the
member of `α` at the position of the `j`-th subblock of the block `i` is weakly equivalent to
the `j`-th member of `Δᵢ`. -/
theorem weakClass_eq_memberWeakClass_of_refinedJacquet
    (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (hskew : ∀ x y : Fˣ, H y x = (H x y)⁻¹)
    (hrad : ∀ x : Fˣ, (∀ y, H x y = 1) ↔ ∃ z, z ^ n = x)
    (hdiag : ∀ k (t v : Fin k → Fˣ),
      (𝒢 k) (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hmap : ∀ s, 0 < s → ∀ C : BlockShape s, KPShapeComparison (K := K) (H := H) (c := c) C)
    (hcochain : ∀ s (hs : 0 < s) (C : BlockShape s) g, (hmap s hs C).cochain g = 1)
    {r : ℕ} (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r) (hpos : 0 < d.length)
    (πs : ∀ i : Fin d.length,
      KPGenuineSmoothRep.{u, u} (𝒢 (d.shape.size i)) (D (d.shape.size i)).topology ε)
    (hπs : ∀ i, ∃ ωᵢ, IsKPSegmentSocle hn hA K H c D ε (d.segments i).val ωᵢ (πs i))
    (mB : KPShapeComparison (K := K) (H := H) (c := c) d.shape)
    (ω : Subgroup.center (𝒢 r).Extension →* ℂˣ)
    (τB : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε d.shape)
    (hτB : IsGenuineMetaplecticTensorProduct d.shape n (𝒢 r) hn (D r) ε
      (fun i => K (d.shape.size i)) H c mB hA (fun i => D (d.shape.size i)) hpos πs ω τB)
    (α : ∀ k : Fin (d.shape.flatten d.cuspidalRefinement).length,
      KPFamilyRep K H c ε D ((d.shape.flatten d.cuspidalRefinement).size k))
    (hα : ∀ k, letI := (D ((d.shape.flatten d.cuspidalRefinement).size k)).topology
      (α k).obj.IsIrreducible)
    (mC : KPShapeComparison (K := K) (H := H) (c := c) (d.shape.flatten d.cuspidalRefinement))
    (hCpos : 0 < (d.shape.flatten d.cuspidalRefinement).length)
    (ωX : Subgroup.center (𝒢 r).Extension →* ℂˣ)
    (X : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε
      (d.shape.flatten d.cuspidalRefinement))
    (hX : IsGenuineMetaplecticTensorProduct (d.shape.flatten d.cuspidalRefinement) n (𝒢 r) hn
      (D r) ε (fun k => K ((d.shape.flatten d.cuspidalRefinement).size k)) H c mC hA
      (fun k => D ((d.shape.flatten d.cuspidalRefinement).size k)) hCpos α ωX X)
    (φ : letI := (D r).topology
      (refinedCoveredFineJacquetFunctor.{u, u} d.shape d.cuspidalRefinement (𝒢 r) (D r) hn).obj
        τB.obj ⟶ X.obj)
    (hφ : φ ≠ 0) (i : Fin d.length) (j : Fin (d.segments i).val.length) :
    kpWeakClassOf hn K H c D ε (α (d.shape.flattenBlockEquiv d.cuspidalRefinement ⟨i, j⟩))
      (hα _) = (d.segments i).memberWeakClass j := by
  classical
  let : TopologicalSpace (𝒢 r).Extension := (D r).topology
  have hr : 0 < r := by
    rw [← d.shape.sum_eq]
    exact Finset.sum_pos (fun i _ => d.shape.positive i) ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
  have hS : ∀ i, 0 < (d.cuspidalRefinement i).length := fun i => (d.segments i).val.length_pos
  have hτB' := (isGenuineMetaplecticTensorProduct_iff_of_comparison (e := n) (he := hn)
    (hexp := hA) (hB := hpos) (m := mB) (m' := hmap r hr d.shape) (π := πs) (ω := ω)
    (τ := τB)).mp hτB
  have hY : ∀ i, letI := (D (d.shape.size i)).topology
      ((kpNormalizedJacquet (𝒢 (d.shape.size i)) (D (d.shape.size i)) hn ε
        (d.cuspidalRefinement i)).obj (πs i)).obj.HasFiniteLength := by
    intro i
    let _ : TopologicalSpace (𝒢 (d.shape.size i)).Extension := (D (d.shape.size i)).topology
    obtain ⟨ωᵢ, hωᵢ⟩ := hπs i
    exact SmoothRep.hasFiniteLength_of_isIrreducible
      (KPCuspidalSegment.isGenuineMetaplecticTensorProduct_socleJacquet hskew hrad hdiag hmap
        (d.segments i) ωᵢ (πs i) hωᵢ (hmap _ (d.shape.positive i) (d.cuspidalRefinement i))).1
  have hadm : ∀ i, letI := (D (d.shape.size i)).topology
      ∀ Z : SmoothRep.{0, u, u} ℂ (leviPreimage (d.cuspidalRefinement i) (𝒢 (d.shape.size i))),
        Z.IsIrreducible → Z.IsAdmissible := fun i =>
    leviPreimage_isAdmissible_of_isIrreducible (𝒢 (d.shape.size i)) (D (d.shape.size i)) hn
      (d.cuspidalRefinement i)
  have hXa : X.obj.IsAdmissible :=
    leviPreimage_isAdmissible_of_isIrreducible (𝒢 r) (D r) hn _ X.obj hX.1
  obtain ⟨α', ω₀, Z, ωᵢ, hα', hXα', hZ⟩ :=
    exists_isGenuineMetaplecticTensorProduct_of_refinedCoveredJacquet_quotient d.shape
      d.cuspidalRefinement K hn H c ε D (hmap r hr d.shape) hpos πs τB
      (fun i => hmap _ (d.shape.positive i) (d.cuspidalRefinement i)) (hmap r hr _) hS hCpos
      (hcochain r hr d.shape) (fun i => hcochain _ (d.shape.positive i) (d.cuspidalRefinement i))
      (hcochain r hr _) ω hτB' hY hadm X hX.1 hXa φ hφ
  -- the block `i`: the Jacquet module of `Z(Δᵢ)` is irreducible, so it is `Z i`
  let _ : TopologicalSpace (𝒢 (d.shape.size i)).Extension := (D (d.shape.size i)).topology
  let _ : TopologicalSpace (𝒢 (d.segments i).val.degree).Extension :=
    (D (d.segments i).val.degree).topology
  obtain ⟨ωi, hωi⟩ := hπs i
  have hYmtp := KPCuspidalSegment.isGenuineMetaplecticTensorProduct_socleJacquet hskew hrad hdiag
    hmap (d.segments i) ωi (πs i) hωi (hmap _ (d.shape.positive i) (d.cuspidalRefinement i))
  obtain ⟨hZsub, hZmtp⟩ := hZ i
  obtain ⟨e⟩ := CuspidalInductionConstituent.nonempty_equiv_of_isSubquotient hYmtp.1 hZmtp.1
    (SmoothRep.isSubquotient_iff_representation.mp hZsub)
  have hZmtp' := IsGenuineMetaplecticTensorProduct.of_iso
    (i := ObjectProperty.isoMk _ (SmoothRep.mkIso e)) (h := hZmtp)
  have hcls := hfac (d.cuspidalRefinement i) (hS i) _ _
    (nestedRankRep d.shape d.cuspidalRefinement K H c ε D α' i) (d.segments i).val.factors
    (fun j => isIrreducible_nestedRankRep _ _ K H c ε D α' hα' i j)
    (fun j => (d.segments i).val.member_isIrreducible j (d.segments i).property.1.1)
    (ωᵢ i) ωi _ hZmtp' hYmtp j
  -- the two families on the cuspidal shape
  have hX' := hfac _ hCpos mC (hmap r hr _) α α' hα hα' ωX ω₀ X hX hXα'
    (d.shape.flattenBlockEquiv d.cuspidalRefinement ⟨i, j⟩)
  exact hX'.trans ((kpWeakClassOf_congr
    (d.shape.flatten_size_flattenBlockEquiv d.cuspidalRefinement ⟨i, j⟩)
    (nestedRankRep_heq d.shape d.cuspidalRefinement K H c ε D α' i j).symm (hα' _)
    (isIrreducible_nestedRankRep _ _ K H c ε D α' hα' i j)).trans hcls)

set_option maxHeartbeats 4000000 in
/-- **Cuspidal Jacquet words of a product of segment socles are interleavings.** Let `d` be an
ordering of a multisegment whose segments all have cuspidal rank `d₀`, and let `P` be the
product `Z(Δ₁) × ⋯ × Z(Δₖ)` along `d` for the central character `ω`. If the normalized Jacquet
module of `P` along the uniform shape `(d₀, …, d₀)` has a nonzero morphism to a metaplectic
tensor product of irreducible quasicuspidal `π 0, …, π (N - 1)`, then the word of weak classes
`[π 0], …, [π (N - 1)]` interleaves the segment words `[ρ ν_ρ ^ a], …, [ρ ν_ρ ^ b]` in the order
of `d` (Mínguez–Sécherre, 2013, §5.5, for the covers). -/
theorem cuspidalJacquetWord_isWordInterleaving
    (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (hskew : ∀ x y : Fˣ, H y x = (H x y)⁻¹)
    (hrad : ∀ x : Fˣ, (∀ y, H x y = 1) ↔ ∃ z, z ^ n = x)
    (hdiag : ∀ k (t v : Fin k → Fˣ),
      (𝒢 k) (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hmap : ∀ s, 0 < s → ∀ C : BlockShape s, KPShapeComparison (K := K) (H := H) (c := c) C)
    (hcochain : ∀ s (hs : 0 < s) (C : BlockShape s) g, (hmap s hs C).cochain g = 1)
    {N d₀ : ℕ} (hd : 0 < d₀) (hN : 0 < N)
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε (N * d₀))
    (hrank : ∀ i, (d.segments i).val.rank = d₀)
    (ω : Subgroup.center (𝒢 (N * d₀)).Extension →* ℂˣ)
    (P : KPGenuineSmoothRep.{u, u} (𝒢 (N * d₀)) (D (N * d₀)).topology ε)
    (hP : d.IsSocleProduct ω P)
    (m : KPShapeComparison (K := K) (H := H) (c := c) (BlockShape.uniform N d₀ hd))
    (ω' : Subgroup.center (𝒢 (N * d₀)).Extension →* ℂˣ)
    (π : ∀ i : Fin (BlockShape.uniform N d₀ hd).length,
      KPGenuineSmoothRep.{u, u} (𝒢 ((BlockShape.uniform N d₀ hd).size i))
        (D ((BlockShape.uniform N d₀ hd).size i)).topology ε)
    (hπ : ∀ i, letI := (D ((BlockShape.uniform N d₀ hd).size i)).topology
      (π i).obj.IsIrreducible)
    (hπq : ∀ i, letI := (D ((BlockShape.uniform N d₀ hd).size i)).topology
      IsKPQuasicuspidal (𝒢 ((BlockShape.uniform N d₀ hd).size i))
        (D ((BlockShape.uniform N d₀ hd).size i)) hn (π i).obj.representation)
    (τ : KPGenuineLeviSmoothRep.{u, u} (𝒢 (N * d₀)) (D (N * d₀)).topology ε
      (BlockShape.uniform N d₀ hd))
    (hτ : IsGenuineMetaplecticTensorProduct (BlockShape.uniform N d₀ hd) n (𝒢 (N * d₀)) hn
      (D (N * d₀)) ε (fun i => K ((BlockShape.uniform N d₀ hd).size i)) H c m hA
      (fun i => D ((BlockShape.uniform N d₀ hd).size i)) hN π ω' τ)
    (f : letI := (D (N * d₀)).topology
      ((kpNormalizedJacquet (𝒢 (N * d₀)) (D (N * d₀)) hn ε (BlockShape.uniform N d₀ hd)).obj
        P).obj ⟶ τ.obj)
    (hf : f ≠ 0) :
    IsWordInterleaving d.segmentWords
      (List.ofFn fun i => kpWeakClassOf hn K H c D ε (π i) (hπ i)) := by
  classical
  have hr : 0 < N * d₀ := Nat.mul_pos hN hd
  obtain ⟨hpos, πs, hπs, mB, τB, hτB, ⟨eP⟩⟩ | ⟨h0, -⟩ := hP
  swap
  · exfalso
    have : IsEmpty (Fin d.shape.length) := by
      change IsEmpty (Fin d.length)
      rw [h0]
      infer_instance
    have h := d.shape.sum_eq
    rw [Finset.univ_eq_empty, Finset.sum_empty] at h
    exact hr.ne' h.symm
  have hsizeC : ∀ k, (d.shape.flatten d.cuspidalRefinement).size k = d₀ := by
    intro k
    obtain ⟨q, rfl⟩ := (d.shape.flattenBlockEquiv d.cuspidalRefinement).surjective k
    rw [d.shape.flatten_size_flattenBlockEquiv d.cuspidalRefinement q]
    exact hrank q.1
  have hCU : d.shape.flatten d.cuspidalRefinement = BlockShape.uniform N d₀ hd :=
    Classification.SegmentSocleJacquetReduction.eq_uniform_of_size_eq hd _ hsizeC
  obtain ⟨e, hshuf, hX⟩ := exists_blockShuffle_refinedJacquet_ne_zero hd hN d.shape
    d.cuspidalRefinement hCU τB hτB.1 P eP m ω' π hπq τ hτ f hf
  obtain ⟨α, hα⟩ : ∃ α : ∀ k : Fin (d.shape.flatten d.cuspidalRefinement).length,
      KPFamilyRep K H c ε D ((d.shape.flatten d.cuspidalRefinement).size k),
      HEq α (fun i : Fin (BlockShape.uniform N d₀ hd).length => π (e i)) := by
    rw [hCU]
    exact ⟨_, HEq.rfl⟩
  have hαk := heq_apply_of_shape_eq hCU hα
  have hαirr : ∀ k, letI := (D ((d.shape.flatten d.cuspidalRefinement).size k)).topology
      (α k).obj.IsIrreducible := fun k =>
    kpFamilyRep_property_of_heq K H c ε D
      (fun s x => letI := (D s).topology; x.obj.IsIrreducible) (hsizeC k).symm (hαk k).symm
      (hπ _)
  have hCpos : 0 < (d.shape.flatten d.cuspidalRefinement).length := by
    rw [hCU]
    exact hN
  obtain ⟨X, hXmtp, φ, hφ⟩ := hX α hα (hmap _ hr _) hCpos
  have hcl := weakClass_eq_memberWeakClass_of_refinedJacquet hfac hskew hrad hdiag hmap hcochain
    d hpos πs hπs mB ω τB hτB α hαirr (hmap _ hr _) hCpos ω' X hXmtp φ hφ
  let L : Fin d.length → ℕ := fun i => (d.segments i).val.length
  have hlen : (d.shape.flatten d.cuspidalRefinement).length = N := congrArg BlockShape.length hCU
  let φ' : (Σ i, Fin (L i)) ≃ Fin N :=
    (d.shape.flattenBlockEquiv d.cuspidalRefinement).trans (finCongr hlen)
  let letter : (Σ i, Fin (L i)) → KPWeakClass hn K H c D ε :=
    fun x => (d.segments x.1).memberWeakClass x.2
  have hJ : kpRootShape (N * d₀) (BlockShape.leviRootSubsetEquiv (N * d₀) d.shape) = d.shape :=
    kpRootShape_leviRootSubsetEquiv _ _
  have hidx : ∀ q : Σ i, Fin (L i),
      blockIndex d.shape ((BlockShape.uniform N d₀ hd).index (φ' q) ⟨0, hd⟩) = q.1 := by
    intro q
    have h1 := index_zero_of_shape_eq hCU (d.shape.flattenBlockEquiv d.cuspidalRefinement q)
    change blockIndex d.shape ((BlockShape.uniform N d₀ hd).index
      (Fin.cast hlen (d.shape.flattenBlockEquiv d.cuspidalRefinement q)) ⟨0, hd⟩) = q.1
    rw [h1, d.shape.flatten_index, Geometric.blockIndex_index]
    exact congrArg Sigma.fst
      ((d.shape.flattenBlockEquiv d.cuspidalRefinement).symm_apply_apply q)
  have hw : ∀ i, StrictMono fun j : Fin (L i) => e (φ' ⟨i, j⟩) := by
    intro i j j' hjj'
    apply hshuf
    · change Fin.cast hlen (d.shape.flattenBlockEquiv d.cuspidalRefinement ⟨i, j⟩) <
        Fin.cast hlen (d.shape.flattenBlockEquiv d.cuspidalRefinement ⟨i, j'⟩)
      rw [Fin.lt_def, Fin.val_cast, Fin.val_cast, ← Fin.lt_def]
      exact (d.shape.flattenBlockEquiv_lt_iff d.cuspidalRefinement _ _).mpr (Or.inr ⟨rfl, hjj'⟩)
    · rw [hJ, hidx, hidx]
  have h := IsWordInterleaving.of_shuffle (fun i => (d.segments i).val.length_pos) φ' e hw letter
  have hword : Langlands.Combinatorics.shuffleWord φ' e letter =
      List.ofFn fun p => kpWeakClassOf hn K H c D ε (π p) (hπ p) := by
    unfold Langlands.Combinatorics.shuffleWord
    congr 1
    funext p
    generalize hq : φ'.symm (e.symm p) = q
    have hφq : φ' q = e.symm p := by rw [← hq, Equiv.apply_symm_apply]
    have hep : e (Fin.cast (congrArg BlockShape.length hCU)
        (d.shape.flattenBlockEquiv d.cuspidalRefinement q)) = p := by
      change e (φ' q) = p
      rw [hφq, Equiv.apply_symm_apply]
    have hxy := (hαk (d.shape.flattenBlockEquiv d.cuspidalRefinement q)).trans
      (congr_arg_heq π hep)
    exact (hcl q.1 q.2).symm.trans (kpWeakClassOf_congr (hsizeC _) hxy _ _)
  rw [hword] at h
  exact h

end KPMultisegmentOrdering

end Family

end Langlands.KazhdanPatterson
