import Langlands.Covering.KazhdanPatterson.KPTwoCuspidalProduct
import Langlands.Covering.KazhdanPatterson.GenuineParabolicFunctors
import Langlands.Representation.Aubert.CutTransitionMaps
import Langlands.Representation.Aubert.CutEulerExpansion
import Langlands.Representation.Geometric.BlockShapeCutCounts
import Langlands.Representation.Geometric.BlockShapeCutIndex
import Langlands.Representation.Classification.SegmentHeadJacquetStatement
import Langlands.Representation.FiniteImageSplitting

/-! # Quasicuspidality through the maximal Jacquet modules -/

namespace Langlands

namespace GeneralLinear.BlockShape

variable {r : ℕ}

/-- A block shape with two blocks is the shape `(l, r - l)` of its first block size. -/
theorem exists_eq_ofPair_of_length_eq_two (B : BlockShape r) (h : B.length = 2) :
    ∃ (l : ℕ) (hl : 0 < l) (hlr : l < r),
      B = ofPair l (r - l) hl (Nat.sub_pos_of_lt hlr) (Nat.add_sub_cancel' hlr.le) := by
  obtain ⟨len, size, pos, sum⟩ := B
  subst h
  have hsum : size 0 + size 1 = r := by simpa [Fin.sum_univ_two] using sum
  have h0 := pos 0
  have h1 := pos 1
  refine ⟨size 0, h0, by omega, ?_⟩
  simp only [ofPair, mk.injEq, heq_eq_eq, true_and]
  funext i
  fin_cases i
  · rfl
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    omega

/-- A block shape with at least two blocks has a two-block coarsening `(l, r - l)` whose upper
unipotent radical lies in its own. -/
theorem exists_ofPair_unipotentSubgroup_le (R : Type*) [CommRing R] (C : BlockShape r)
    (hC : 2 ≤ C.length) :
    ∃ (l : ℕ) (hl : 0 < l) (hlr : l < r),
      (ofPair l (r - l) hl (Nat.sub_pos_of_lt hlr) (Nat.add_sub_cancel' hlr.le)).unipotentSubgroup R ≤
        C.unipotentSubgroup R := by
  have hr : 0 < r := lt_of_lt_of_le (by omega) (le_trans hC C.length_le)
  let c := C.cutCoordinate ⟨0, by omega⟩
  let B := (cutEquiv r).symm {c}
  have hBc : B.cuts = {c} := cuts_cutEquiv_symm {c}
  have hBlen : B.length = 2 := by
    rw [Aubert.ActualCutComplex.length_eq_cuts_card_add_one B hr, hBc, Finset.card_singleton]
  obtain ⟨l, hl, hlr, hB⟩ := exists_eq_ofPair_of_length_eq_two B hBlen
  refine ⟨l, hl, hlr, ?_⟩
  rw [← hB]
  apply Aubert.unipotentSubgroup_le_of_cuts_subset
  rw [hBc, Finset.singleton_subset_iff]
  exact C.cutCoordinate_mem _

end GeneralLinear.BlockShape

namespace KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection projection_surjective)

attribute [local instance] trivialCoefficientAction

section Radical

variable {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F] [T2Space F] {r : ℕ}
  {E : Type*} [Group E] {q : E →* GeneralLinear r F}
  (D : LocalSplitData q) (e : ℕ) (he : (e : F) ≠ 0) (hq : Function.Surjective q)
  (hc : q.ker ≤ Subgroup.center E) (hk : ∀ z ∈ q.ker, z ^ e = 1)

/-- The canonically split radicals of the cover are monotone in the linear radicals. -/
theorem blockCoverParabolicTriple_U_mono {B C : BlockShape r}
    (h : B.unipotentSubgroup F ≤ C.unipotentSubgroup F) :
    letI := D.topology
    (blockCoverParabolicTriple B D e he hq hc hk).U ≤
      (blockCoverParabolicTriple C D e he hq hc hk).U := by
  let sC := (blockUnipotentSplitting C e he q hq hc hk).default
  have hs : (⟨sC.val.comp (Subgroup.inclusion h), fun a => sC.property _⟩ :
      {s : B.unipotentSubgroup F →* E // ∀ a, q (s a) = a.val}) =
        (blockUnipotentSplitting B e he q hq hc hk).default :=
    (blockUnipotentSplitting B e he q hq hc hk).uniq _
  change ((blockUnipotentSplitting B e he q hq hc hk).default.val).range ≤ sC.val.range
  rw [← hs]
  rintro x ⟨a, rfl⟩
  exact ⟨Subgroup.inclusion h a, rfl⟩

end Radical

section Quasicuspidal

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- The lifted radicals of the standard parabolics of the cover are monotone in the linear
radicals. -/
theorem kpParabolicTriple_U_mono {B C : BlockShape r}
    (h : B.unipotentSubgroup F ≤ C.unipotentSubgroup F) :
    letI := D.topology
    (kpParabolicTriple σ D hn B).U ≤ (kpParabolicTriple σ D hn C).U := by
  have : T2Space F := LocalFieldTopology.t2Space F
  exact blockCoverParabolicTriple_U_mono D n hn (projection_surjective σ)
    σ.ker_projection_le_center (σ.ker_projection_pow n (fun a => Subtype.ext a.property)) h

/-- The normalized Jacquet module along `B` vanishes exactly when the coinvariants of the lifted
radical of `B` vanish. -/
theorem subsingleton_kpNormalizedJacquet_iff (B : BlockShape r)
    (A : KPGenuineSmoothRep σ D.topology ε) :
    letI := D.topology
    Subsingleton ((kpNormalizedJacquet σ D hn ε B).obj A).obj ↔
      Subsingleton (Jacquet.Coinvariants A.obj.representation (kpParabolicTriple σ D hn B).U) := by
  let _ : TopologicalSpace σ.Extension := D.topology
  let C := kpParabolicTriple σ D hn B
  let q := (Jacquet.Localization.trivialEquiv A.obj.representation C.U C.M
    C.normalizes).toLinearEquiv
  constructor
  · intro h
    have hL : Subsingleton (Jacquet.Localization.Coinvariants A.obj.representation C.U 1) := h
    exact q.symm.injective.subsingleton
  · intro h
    have hL : Subsingleton (Jacquet.Localization.Coinvariants A.obj.representation C.U 1) :=
      q.injective.subsingleton
    exact hL

/-- The proper normalized Jacquet modules of a quasicuspidal representation vanish. -/
theorem subsingleton_kpNormalizedJacquet_of_isKPQuasicuspidal (A : KPGenuineSmoothRep σ D.topology ε)
    (hA : letI := D.topology; IsKPQuasicuspidal σ D hn A.obj.representation)
    (B : BlockShape r) (hB : B.parabolic F ≠ ⊤) :
    letI := D.topology
    Subsingleton ((kpNormalizedJacquet σ D hn ε B).obj A).obj :=
  (subsingleton_kpNormalizedJacquet_iff σ D hn ε B A).mpr (hA B hB)

/-- A representation whose normalized Jacquet modules along all two-block shapes `(l, r - l)`
vanish is quasicuspidal. -/
theorem isKPQuasicuspidal_of_subsingleton_ofPair (A : KPGenuineSmoothRep σ D.topology ε)
    (h : ∀ (l : ℕ) (hl : 0 < l) (hlr : l < r),
      letI := D.topology
      Subsingleton ((kpNormalizedJacquet σ D hn ε
        (BlockShape.ofPair l (r - l) hl (Nat.sub_pos_of_lt hlr)
          (Nat.add_sub_cancel' hlr.le))).obj A).obj) :
    letI := D.topology
    IsKPQuasicuspidal σ D hn A.obj.representation := by
  let _ : TopologicalSpace σ.Extension := D.topology
  intro C hC
  have h2 : 2 ≤ C.length := by
    by_contra hlt
    apply hC
    refine eq_top_iff.mpr fun g _ => (C.mem_parabolic_iff F g).mpr fun i j _ _ hji => ?_
    exfalso
    have hi := i.isLt
    have hj := j.isLt
    have : (j : ℕ) < i := hji
    omega
  obtain ⟨l, hl, hlr, hle⟩ := BlockShape.exists_ofPair_unipotentSubgroup_le F C h2
  have hU := kpParabolicTriple_U_mono σ D hn hle
  have hB := (subsingleton_kpNormalizedJacquet_iff σ D hn ε _ A).mp (h l hl hlr)
  rw [Jacquet.Coinvariants, Representation.Coinvariants, Submodule.Quotient.subsingleton_iff]
    at hB ⊢
  exact eq_top_iff.mpr (hB ▸ FiniteImageSplitting.coinvariantsKer_mono hU)

end Quasicuspidal

end KazhdanPatterson

end Langlands
