import Langlands.Covering.KazhdanPatterson.KPJacquetInductionCount
import Langlands.Covering.KazhdanPatterson.KPLeviCuspidalGeometricLemmaProof
import Langlands.Covering.KazhdanPatterson.KPUniformProfileShuffle
import Langlands.Covering.KazhdanPatterson.KPUniformJacquetDetection
import Langlands.Representation.Geometric.WeylMinimalRepresentativeProof
import Langlands.Representation.Smooth.ClassPredicateCount
import Langlands.Representation.Exponents.MaximalLeviBlockTwists
import Langlands.Representation.Filtration.ExactSmoothSubquotients
import Langlands.Covering.KazhdanPatterson.CoverParabolicStagesProof
import Langlands.Covering.KazhdanPatterson.KPSocleAdjacentOrder
import Langlands.Covering.KazhdanPatterson.KPLeviSocleDetection
import Langlands.Covering.KazhdanPatterson.KPJacquetFiniteLength

/-! # The uniform Jacquet module of an induction from a coarser covered Levi -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open GeneralLinear (BlockShape permutation)
open Geometric (blockIndex IsMinimalRepresentative)
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open Aubert.General (conjugationFunctor)

attribute [local instance] trivialCoefficientAction

universe u

section Normalizes

variable {F : Type u} [Field F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))

/-- A lift of a permutation matrix that conjugates a covered standard Levi into itself
normalizes it: some power of the lift is central. -/
theorem normalizes_of_conj_mem {I : Finset (Fin (r - 1))} {g : σ.Extension}
    {w : Equiv.Perm (Fin r)} (hg : projection σ g = permutation r F w)
    (hconj : ∀ x ∈ kpStandardLevi σ I, g * x * g⁻¹ ∈ kpStandardLevi σ I) :
    ∀ x : σ.Extension, x ∈ kpStandardLevi σ I ↔ g⁻¹ * x * g ∈ kpStandardLevi σ I := by
  have hpow : ∀ j : ℕ, ∀ x ∈ kpStandardLevi σ I, g ^ j * x * (g ^ j)⁻¹ ∈ kpStandardLevi σ I := by
    intro j
    induction j with
    | zero => intro x hx; simpa using hx
    | succ j ih =>
      intro x hx
      have h := hconj _ (ih x hx)
      simpa [pow_succ', mul_assoc] using h
  set k := orderOf w with hk
  have hkpos : 0 < k := orderOf_pos w
  have hcen : g ^ k ∈ Subgroup.center σ.Extension := by
    apply σ.ker_projection_le_center
    rw [MonoidHom.mem_ker, map_pow, hg, ← map_pow, hk, pow_orderOf_eq_one, map_one]
  intro x
  constructor
  · intro hx
    have h := hpow (k - 1) x hx
    have hk1 : g ^ (k - 1) = g⁻¹ * g ^ k := by
      rw [eq_inv_mul_iff_mul_eq, ← pow_succ', Nat.sub_add_cancel hkpos]
    have hc : g ^ k * x * (g ^ k)⁻¹ = x := by
      rw [(Subgroup.mem_center_iff.mp hcen x).symm, mul_inv_cancel_right]
    have : g ^ (k - 1) * x * (g ^ (k - 1))⁻¹ = g⁻¹ * x * g := by
      rw [hk1, mul_inv_rev, inv_inv]
      calc g⁻¹ * g ^ k * x * ((g ^ k)⁻¹ * g) = g⁻¹ * (g ^ k * x * (g ^ k)⁻¹) * g := by group
        _ = g⁻¹ * x * g := by rw [hc]
    rw [← this]
    exact h
  · intro hx
    have h := hconj _ hx
    simpa [mul_assoc] using h

end Normalizes

section Pieces

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- Induction between covered standard Levis preserves a zero carrier. -/
theorem kpLeviInduction_subsingleton {I K : Finset (Fin (r - 1))} (hIK : I ⊆ K)
    (X : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (hX : Subsingleton X) :
    letI := D.topology
    Subsingleton ((kpLeviInduction σ D hn hIK).obj X) := by
  let : TopologicalSpace σ.Extension := D.topology
  refine ⟨fun f g => ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  funext x
  exact hX.elim _ _

end Pieces
section Uniform

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m d n : ℕ} (hd : 0 < d)
  (σ : CentralTwoCocycle (GeneralLinear (m * d) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

local notation "BU" => BlockShape.uniform m d hd
local notation "IU" => BlockShape.leviRootSubsetEquiv (m * d) (BlockShape.uniform m d hd)

set_option maxHeartbeats 1600000 in
/-- **The uniform Jacquet module of an induction from a coarser covered Levi.** Let `A` be a
representation of a covered standard Levi `M̃_J ⊇ M̃_I` (`I` the root set of the uniform shape
with `m` blocks of size `d`) whose normalized Jacquet modules along standard Levis not containing
`M̃_I` vanish. Then `r_I (i_J A)` has a finite filtration whose graded pieces are zero or
isomorphic to the block-permutation words `kpUniformWord (r^J_I A) p` for permutations `p`
whose inverses preserve the order of the uniform blocks inside each block of `J`; distinct
nonzero pieces have distinct permutations. -/
theorem kpUniformJacquet_coarseInduction_pieces
    {J : Finset (Fin (m * d - 1))} (hIJ : IU ⊆ J)
    (A : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ J))
    (hvan : ∀ (R : Finset (Fin (m * d - 1))) (hRJ : R ⊆ J),
      letI := D.topology; Nontrivial ((kpLeviJacquet σ D hn hRJ).obj A) → IU ⊆ R) :
    letI := D.topology
    letI := D.isTopologicalGroup
    ∃ (l : ℕ) (s : ObjectRepFiltration ((kpLeviJacquet σ D hn (Finset.subset_univ IU)).obj
        ((kpLeviInduction σ D hn (Finset.subset_univ J)).obj A)).obj l)
      (p : Fin l → Equiv.Perm (Fin m)),
      (∀ j, Subsingleton (s.smoothGradedObject j) ∨
        (IsKPUniformBlockShuffle hd J (p j).symm ∧
          Nonempty (s.smoothGradedObject j ≅
            kpUniformWord hd σ D ((kpLeviJacquet σ D hn hIJ).obj A) (p j)))) ∧
      ∀ j j', ¬ Subsingleton (s.smoothGradedObject j) →
        ¬ Subsingleton (s.smoothGradedObject j') → p j = p j' → j = j' := by
  classical
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  obtain ⟨l, s, e, hs⟩ := kpLeviGeometricLemma F (m * d) n σ D hn J IU Finset.univ
    (Finset.subset_univ J) (Finset.subset_univ IU) A
  -- Data attached to each piece.
  have hpiece : ∀ j : Fin l, ∃ q : Equiv.Perm (Fin m),
      Subsingleton (s.smoothGradedObject j) ∨
        ((∀ x, blockIndex (BU) ((e j).val x) = q.symm (blockIndex (BU) x)) ∧
          IsKPUniformBlockShuffle hd J q.symm ∧
          Nonempty (s.smoothGradedObject j ≅
            kpUniformWord hd σ D ((kpLeviJacquet σ D hn hIJ).obj A) q)) := by
    intro j
    obtain ⟨Iw, Jw, hIw, hJw, g, -, hgπ, hIwmem, hg, ⟨φ⟩⟩ := hs j
    by_cases hnt : Nontrivial ((kpLeviJacquet σ D hn hIw).obj A)
    · have hUIw : IU ⊆ Iw := hvan Iw hIw hnt
      have hconj : ∀ x ∈ kpStandardLevi σ IU, g * x * g⁻¹ ∈ kpStandardLevi σ IU := fun x hx =>
        ((hIwmem x).mp (kpStandardLevi_mono σ hUIw hx)).2
      have hnorm := normalizes_of_conj_mem σ hgπ hconj
      have hIweq : Iw = IU := by
        apply eq_of_forall_mem_kpStandardLevi_iff σ
        intro x
        constructor
        · intro hx
          have h1 := ((hIwmem x).mp hx).2
          have h2 := (hnorm (g * x * g⁻¹)).mp h1
          simpa [mul_assoc] using h2
        · intro hx
          exact kpStandardLevi_mono σ hUIw hx
      subst hIweq
      have hJweq : Jw = IU := by
        apply eq_of_forall_mem_kpStandardLevi_iff σ
        intro x
        rw [hg x, ← hnorm x]
      subst hJweq
      obtain ⟨ψ⟩ := kpLeviInduction_conjugation_full_iso σ D hn hJw rfl g hg hg
        ((kpLeviJacquet σ D hn hIw).obj A)
      obtain ⟨q, hq⟩ := exists_kpUniformPermutationLift_inv_mul_mem hd σ g ⟨(e j).val, hgπ⟩ hg
      let χ := conjugationFunctorObjIsoOfInvMulMem hg
        (kpUniformPermutationLift_normalizes_standard hd σ q) hq ((kpLeviJacquet σ D hn hIw).obj A)
      have hW : ((e j).val)⁻¹ * (BU).blockPermutation q ∈ Geometric.blockWeyl (BU) := by
        have h := hq
        rw [mem_kpStandardLevi, map_mul, map_inv, hgπ, projection_kpUniformPermutationLift,
          ← map_inv, ← map_mul] at h
        generalize (e j).val = w at h ⊢
        rw [kpRootShape_leviRootSubsetEquiv] at h
        exact (CuspidalSupport.permutation_mem_levi_iff (BU) _).mp h
      have hrel : ∀ x, blockIndex (BU) ((e j).val x) = q.symm (blockIndex (BU) x) := by
        intro x
        set w := (e j).val
        set y := ((BU).blockPermutation q).symm (w x)
        have h1 : blockIndex (BU) ((BU).blockPermutation q y) = q.symm (blockIndex (BU) y) :=
          CuspidalSupport.blockIndex_blockPermutation (BU) q y
        have h2 : (BU).blockPermutation q y = w x := Equiv.apply_symm_apply _ _
        have h3 : blockIndex (BU) (w⁻¹ ((BU).blockPermutation q y)) = blockIndex (BU) y := hW y
        rw [h2] at h3
        simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at h3
        rw [← h2, h1, ← h3]
      refine ⟨q, Or.inr ⟨hrel, ?_, ⟨φ ≪≫ ψ ≪≫ χ.symm⟩⟩⟩
      intro i i' hii' hsame
      obtain ⟨ai, hai⟩ := Geometric.exists_index_of_blockIndex_eq (kpRootShape (m * d) J)
        (a := (BU).index i ⟨0, hd⟩) rfl
      obtain ⟨ai', hai'⟩ := Geometric.exists_index_of_blockIndex_eq (kpRootShape (m * d) J)
        (a := (BU).index i' ⟨0, hd⟩) hsame.symm
      have hlt : (BU).index i ⟨0, hd⟩ < (BU).index i' ⟨0, hd⟩ :=
        (BU).index_lt_index_of_block_lt hii' _ _
      have hab : ai < ai' := by
        rw [← hai, ← hai'] at hlt
        exact (Geometric.index_strictMono (kpRootShape (m * d) J) _).lt_iff_lt.mp hlt
      have hw := (e j).property.1.1 _ hab
      simp only at hw
      rw [hai, hai'] at hw
      have hle := Geometric.blockIndex_monotone (BU) hw.le
      have hbi : blockIndex (BU) ((BU).index i ⟨0, hd⟩) = i := Geometric.blockIndex_index _ _ _
      have hbi' : blockIndex (BU) ((BU).index i' ⟨0, hd⟩) = i' := Geometric.blockIndex_index _ _ _
      rw [hrel, hrel, hbi, hbi'] at hle
      exact lt_of_le_of_ne hle (fun h => hii'.ne (q.symm.injective h))
    · refine ⟨1, Or.inl ?_⟩
      have hsub : Subsingleton ((kpLeviJacquet σ D hn hIw).obj A) :=
        not_nontrivial_iff_subsingleton.mp hnt
      have h2 := kpLeviInduction_subsingleton σ D hn hJw
        ((conjugationFunctor g hg).obj ((kpLeviJacquet σ D hn hIw).obj A)) hsub
      exact (SmoothRep.equivOfIso φ).toLinearEquiv.injective.subsingleton
  choose q hq using hpiece
  refine ⟨l, s, q, fun j => ?_, ?_⟩
  · rcases hq j with h | ⟨-, hsh, hiso⟩
    · exact Or.inl h
    · exact Or.inr ⟨hsh, hiso⟩
  · intro j j' hj hj' hqq
    obtain ⟨hrel, -, -⟩ := (hq j).resolve_left hj
    obtain ⟨hrel', -, -⟩ := (hq j').resolve_left hj'
    apply e.injective
    set w := (e j).val with hwdef
    set w' := (e j').val with hw'def
    have hinv : ∀ y, blockIndex (BU) (w⁻¹ y) = q j (blockIndex (BU) y) := by
      intro y
      have h := hrel (w⁻¹ y)
      simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h
      rw [Equiv.Perm.inv_def]
      exact ((q j).symm_apply_eq).mp h.symm
    have huU : w⁻¹ * w' ∈ Geometric.blockWeyl (BU) := by
      intro a
      change blockIndex (BU) (w⁻¹ (w' a)) = blockIndex (BU) a
      rw [hinv, hrel', hqq]
      exact (q j').apply_symm_apply _
    have huJ : w⁻¹ * w' ∈ Geometric.blockWeyl (kpRootShape (m * d) J) := by
      have h1 := (CuspidalSupport.permutation_mem_levi_iff (R := F) (BU) (w⁻¹ * w')).mpr huU
      rw [← kpRootShape_leviRootSubsetEquiv (m * d) (BU)] at h1
      exact (CuspidalSupport.permutation_mem_levi_iff (R := F) _ _).mp
        (leviSubgroup_kpRootShape_mono hIJ h1)
    have hdc : Geometric.weylDoubleCoset (kpRootShape (m * d) J) (kpRootShape (m * d) IU)
        ⟨w, (e j).property.1⟩ =
        Geometric.weylDoubleCoset (kpRootShape (m * d) J) (kpRootShape (m * d) IU)
          ⟨w', (e j').property.1⟩ := by
      apply DoubleCoset.eq.mpr
      exact ⟨1, Subgroup.one_mem _, w⁻¹ * w', huJ, by group⟩
    have h := Geometric.weylDoubleCoset_injective _ _ hdc
    have hww : w = w' := by
      have h' := congrArg (fun x : Geometric.MinimalRepresentatives
        (kpRootShape (m * d) J) (kpRootShape (m * d) IU) => x.val) h
      exact h'
    exact Subtype.ext hww

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- An irreducible representation is nonzero. -/
theorem not_subsingleton_of_isIrreducible {G : Type u} [Group G] [TopologicalSpace G]
    {X : SmoothRep.{0, u, u} ℂ G} (hX : X.IsIrreducible) : ¬ Subsingleton X := by
  have : Nontrivial X.representation.asModule :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) X.representation.asModule
  intro h
  exact not_subsingleton X.representation.asModule h

set_option maxHeartbeats 1600000 in
open Classical in
/-- **Counting the uniform Jacquet module of an induction from a coarser covered Levi.** Assume
(`hvan`) that the Jacquet module of `A` along every standard Levi of the covered Levi of `J` not
containing the uniform Levi vanishes, that the uniform Jacquet module `Y = r^J_I A` of `A` is
irreducible, and (`hfin`) that `r_I (i_J A)` has finite length. Then the number of composition
factors of `r_I (i_J A)` whose class satisfies `Q` is at most the number of permutations `p` with
`p⁻¹` a `J`-shuffle and `Q` true on the class of `kpUniformWord Y p`. -/
theorem kpUniformJacquet_coarseInduction_count_le
    {J : Finset (Fin (m * d - 1))} (hIJ : IU ⊆ J)
    (A : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ J))
    (hvan : ∀ (R : Finset (Fin (m * d - 1))) (hRJ : R ⊆ J),
      letI := D.topology; Nontrivial ((kpLeviJacquet σ D hn hRJ).obj A) → IU ⊆ R)
    (hY : letI := D.topology; ((kpLeviJacquet σ D hn hIJ).obj A).IsIrreducible)
    (hfin : letI := D.topology; letI := D.isTopologicalGroup
      ((kpLeviJacquet σ D hn (Finset.subset_univ IU)).obj
        ((kpLeviInduction σ D hn (Finset.subset_univ J)).obj A)).HasFiniteLength)
    (Q : letI := D.topology;
      SmoothRep.IrreducibleIsoClass.{0, u, u} ℂ (kpStandardLevi σ IU) → Prop) :
    letI := D.topology
    letI := D.isTopologicalGroup
    SmoothRep.ClassCount.count Q ⟨_, hfin⟩ ≤
      ((Finset.univ.filter (fun p : Equiv.Perm (Fin m) => IsKPUniformBlockShuffle hd J p.symm ∧
        Q (SmoothRep.irreducibleIsoClass (kpUniformWord hd σ D ((kpLeviJacquet σ D hn hIJ).obj A) p)
          (kpUniformWord_isIrreducible hd σ D _ hY p)))).card : ℤ) := by
  classical
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  obtain ⟨l, s, p, hp, hinj⟩ := kpUniformJacquet_coarseInduction_pieces hd σ D hn hIJ A hvan
  have hirr : ∀ j, Subsingleton (s.smoothGradedObject j) ∨ (s.smoothGradedObject j).IsIrreducible := by
    intro j
    rcases hp j with h | ⟨-, ⟨φ⟩⟩
    · exact Or.inl h
    · exact Or.inr (SmoothRep.isIrreducible_of_iso φ.symm (kpUniformWord_isIrreducible hd σ D _ hY _))
  rw [SmoothRep.ClassCount.count_of_filtration Q ⟨_, hfin⟩ s hirr]
  norm_cast
  apply Finset.card_le_card_of_injOn p
  · intro j hj
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj ⊢
    obtain ⟨hj1, hj2⟩ := hj
    rcases hp j with h | ⟨hsh, ⟨φ⟩⟩
    · exact absurd h (not_subsingleton_of_isIrreducible hj1)
    · refine ⟨hsh, ?_⟩
      rwa [← SmoothRep.irreducibleIsoClass_eq_of_iso hj1 _ φ]
  · intro j hj j' hj' hjj
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj hj'
    exact hinj j j' (not_subsingleton_of_isIrreducible hj.1)
      (not_subsingleton_of_isIrreducible hj'.1) hjj

set_option maxHeartbeats 1600000 in
/-- **Vanishing of Jacquet modules away from the uniform Levi.** Let `A` be a subquotient of the
Jacquet module along `M̃_J ⊇ M̃_I` of a subquotient `V` of the induction of a cuspidal
representation of the uniform covered Levi `M̃_I`. Then the Jacquet modules of `A` along standard
Levis of `M̃_J` not containing `M̃_I` vanish. -/
theorem kpUniform_jacquet_vanishing_of_isSubquotient
    {J : Finset (Fin (m * d - 1))}
    (A0 : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ IU))
    (hA0 : IsKPStandardCuspidal σ D hn IU A0)
    (V : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ Finset.univ))
    (hV : letI := D.topology; letI := D.isTopologicalGroup
      SmoothRep.IsSubquotient V ((kpLeviInduction σ D hn (Finset.subset_univ IU)).obj A0))
    (A : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ J))
    (hA : letI := D.topology; letI := D.isTopologicalGroup
      SmoothRep.IsSubquotient A ((kpLeviJacquet σ D hn (Finset.subset_univ J)).obj V)) :
    ∀ (R : Finset (Fin (m * d - 1))) (hRJ : R ⊆ J),
      letI := D.topology; Nontrivial ((kpLeviJacquet σ D hn hRJ).obj A) → IU ⊆ R := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro R hRJ hne
  have h1 := ExactSmoothTransport.map_isSubquotient (kpLeviJacquet σ D hn hRJ)
    (kpLeviJacquet_isExact σ D hn hRJ) hA
  obtain ⟨st⟩ := (kpLeviParabolicStages F (m * d) n σ D hn).1 R J Finset.univ hRJ
    (Finset.subset_univ J)
  have h2 := h1.of_iso_right (st.app V)
  have h3 := ExactSmoothTransport.map_isSubquotient (kpLeviJacquet σ D hn (hRJ.trans
    (Finset.subset_univ J))) (kpLeviJacquet_isExact σ D hn _) hV
  have h4 := Aubert.General.RepresentedParabolic.isSubquotient_trans' h2 h3
  have hsize : ∀ i, (kpRootShape (m * d) IU).size i = d := by
    rw [kpRootShape_leviRootSubsetEquiv]
    exact fun _ => rfl
  obtain ⟨hIR, -⟩ := kpUniformJacquet_detects_nontrivial σ D hn kpLeviCuspidalGeometricLemma
    kpLeviParabolicStages IU R Finset.univ (Finset.subset_univ IU) (hRJ.trans (Finset.subset_univ J))
    hd hsize A0 hA0 _ h4 hne
  exact hIR

set_option maxHeartbeats 1600000 in
/-- **An induction from a coarse Levi inside a cuspidal induction.** Let `A` be an irreducible
representation of a covered standard Levi `M̃_J ⊇ M̃_I` embedded in the relative induction of an
irreducible cuspidal representation `A0` of the uniform covered Levi `M̃_I`. Then the induction of
`A` to the whole cover is a subrepresentation of the induction of `A0`, its uniform Jacquet module
has finite length, and the Jacquet modules of `A` along standard Levis not containing `M̃_I`
vanish. -/
theorem kpUniform_coarseInduction_data_of_embedding
    {J : Finset (Fin (m * d - 1))} (hIJ : IU ⊆ J)
    (A : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ J))
    (hA : letI := D.topology; A.IsIrreducible)
    (A0 : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ IU))
    (hA0 : letI := D.topology; A0.IsIrreducible) (hc0 : IsKPStandardCuspidal σ D hn IU A0)
    (f : letI := D.topology; A ⟶ (kpLeviInduction σ D hn hIJ).obj A0)
    (hf : letI := D.topology; Function.Injective (SmoothRep.hom f)) :
    letI := D.topology
    letI := D.isTopologicalGroup
    SmoothRep.IsSubrepresentation ((kpLeviInduction σ D hn (Finset.subset_univ J)).obj A)
        ((kpLeviInduction σ D hn (Finset.subset_univ IU)).obj A0) ∧
      ((kpLeviJacquet σ D hn (Finset.subset_univ IU)).obj
        ((kpLeviInduction σ D hn (Finset.subset_univ J)).obj A)).HasFiniteLength ∧
      ∀ (R : Finset (Fin (m * d - 1))) (hRJ : R ⊆ J),
        Nontrivial ((kpLeviJacquet σ D hn hRJ).obj A) → IU ⊆ R := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let IndJ := kpLeviInduction σ D hn (Finset.subset_univ J)
  have hInd := kpLeviInduction_mapsShortExactIntertwiners σ D hn (Finset.subset_univ J)
    ((kpLeviParabolicGeometry F (m * d) n σ D hn).2.2.1 J Finset.univ (Finset.subset_univ J))
  obtain ⟨st⟩ := (kpLeviParabolicStages F (m * d) n σ D hn).2 IU J Finset.univ hIJ
    (Finset.subset_univ J)
  let g : IndJ.obj A ⟶ (kpLeviInduction σ D hn (Finset.subset_univ IU)).obj A0 :=
    IndJ.map f ≫ (st.app A0).hom
  have hg : Function.Injective (SmoothRep.hom g) := by
    intro x y hxy
    apply ExactSmoothTransport.map_injective IndJ hInd f hf
    exact (SmoothRep.equivOfIso (st.app A0)).injective hxy
  have hsub : SmoothRep.IsSubrepresentation (IndJ.obj A)
      ((kpLeviInduction σ D hn (Finset.subset_univ IU)).obj A0) := ⟨g, hg⟩
  have hfinU := kpLeviJacquet_kpLeviInduction_hasFiniteLength σ D hn (Finset.subset_univ IU)
    (Finset.subset_univ IU) A0 hA0 hc0
  have hJexact := kpLeviJacquet_isExact σ D hn (Finset.subset_univ IU)
  refine ⟨hsub, ?_, ?_⟩
  · exact hfinU.of_injective (f := Representation.IntertwiningMap.equivLinearMapAsModule _ _
      (SmoothRep.hom ((kpLeviJacquet σ D hn (Finset.subset_univ IU)).map g)))
      (ExactSmoothTransport.map_injective _ hJexact g hg)
  · have hfinJ : (IndJ.obj A).HasFiniteLength :=
      kpLeviInduction_hasFiniteLength_of_isIrreducible σ D hn (Finset.subset_univ J) A hA
    have : Nontrivial A := CuspidalSupport.nontrivial_of_isIrreducible A.representation
    have : Nontrivial (IndJ.obj A) := nontrivial_kpLeviInduction_of_rank (hn := hn) σ D (Finset.subset_univ J) A
    obtain ⟨V, hV, j, hj⟩ :=
      SmoothRep.RenardIrreducibleExistence.exists_irreducible_subrepresentation_of_finiteLength
        (IndJ.obj A) ((SmoothRep.renardFiniteLength_iff _).mpr hfinJ)
    obtain ⟨q, hq⟩ := kpLeviJacquet_hasInducingQuotient σ D hn (Finset.subset_univ J) A hA V hV j hj
    have hVsub : SmoothRep.IsSubquotient V
        ((kpLeviInduction σ D hn (Finset.subset_univ IU)).obj A0) :=
      SmoothRep.isSubquotient_iff_exists.mpr ⟨V, j ≫ g, 𝟙 V, by
        intro x y hxy
        exact hj (hg hxy), Function.surjective_id⟩
    exact kpUniform_jacquet_vanishing_of_isSubquotient hd σ D hn A0 hc0 V hVsub A
      (SmoothRep.isSubquotient_iff_exists.mpr ⟨_, 𝟙 _, q, Function.injective_id, hq⟩)

end Uniform

end Langlands.KazhdanPatterson
