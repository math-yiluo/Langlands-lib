import Langlands.Geometry.Building.KPUnramifiedMoyPrasadQuotientStatements
import Langlands.Geometry.Building.MoyPrasadPieceAssembly
import Langlands.Geometry.Building.KPMinimalCongruentLocalProperties
import Langlands.Geometry.Building.KPLocalMoyPrasadIntersectionLevi
import Langlands.Geometry.Building.IntegerRootReflections
import Langlands.Geometry.Building.IntegerMoyPrasadBlockSubgroups
import Langlands.BruhatTits.IntegralModels.MinimalCongruentCell
import Langlands.GroupScheme.Rational.RootRayFromFactorPairs
import Langlands.GroupScheme.Torus.WeightDecomposition

/-!
# Proof of the assembly of the Moy–Prasad isomorphism over `F^ur`

The theorem `unramifiedMoyPrasadAssemblyStatement` proves
`UnramifiedMoyPrasadAssemblyStatement` (Kaletha–Prasad, proof of Theorem 13.5.1 (1)). The
factors are indexed by `Option B.IndivisibleRoot`: `none` is the torus factor `j(T(K)_t)` with
Lie piece `dj(t(K)_t)`, and `some a` is the root block `U_{a,x,t} U_{2a,x,t}` with Lie piece
`Lie(𝒢_t) ∩ (𝔤_a + 𝔤_{2a})`. An enumeration of the indivisible roots by a generic cocharacter
orders the factors as in `orderedIntegralIndex`. The abstract assembly
`MoyPrasadPieceAssembly.exists_assembled_hom` then applies, with:

* the commutator bound `⁅G(K)_{x,r}, G(K)_{x,r}⁆ ≤ G(K)_{x,2r} ≤ G(K)_{x,s}`;
* the ordered factorization of `G(K)_{x,r}` (`minimalCongruentMoyPrasad_exists_orderedFactors`)
  and the premise `UnramifiedMoyPrasadOrderedFactorsStatement`;
* the premise `UnramifiedMoyPrasadLieGradingStatement` for `𝒢_r` and `𝒢_s`;
* the independence of the zero weight space and of the spans `𝔤_a + 𝔤_{2a}` of distinct
  indivisible roots, from the weight decomposition of `Lie(H)` under the split torus.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

attribute [local instance high] GenericLie.instIsScalarTower

/-- Grouping independent weights over disjoint supports preserves independence of finite sums. -/
private theorem eq_zero_of_sum_mem_weight_spans
    {k M α β : Type*} [Ring k] [AddCommGroup M] [Module k M]
    {n : ℕ} (W : α → Submodule k M) (T : β → Set α) (hW : iSupIndep W)
    (hT : Pairwise (Function.onFun Disjoint T)) (e : Fin n → β) (he : Function.Injective e)
    (v : Fin n → M) (hv : ∀ j, v j ∈ ⨆ c ∈ T (e j), W c) (h0 : ∑ j, v j = 0) (j : Fin n) :
    v j = 0 := by
  have h := (iSupIndep_biSup_of_pairwise_disjoint hW T hT).comp he
  exact (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1 h Finset.univ v
    (fun j _ => hv j) h0 j (Finset.mem_univ j)

namespace MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F)))} [IsAffineHom H.X.hom]
  (B : BuildingData F H) (hT : IsTorus B.centralizer.Z)

/-! ### The factors -/

/-- The root block subgroup `U_{a,x,t} U_{2a,x,t}` is the subgroup `filtrationBlockSubgroup`
carried by its generating set. -/
theorem rootBlockSubgroup_eq_filtrationBlockSubgroup (x : B.Apartment) (t : ℝ≥0)
    (a : relativeRoots B.i) :
    B.rootBlockSubgroup x t a =
      B.filtrationBlockSubgroup (exists_order_eq_one F) x (t : ℝ) a.2 :=
  Subgroup.closure_eq (B.filtrationBlockSubgroup (exists_order_eq_one F) x (t : ℝ) a.2)

/-- The factor subgroups of depth `t`: the image `j(T(K)_t)` of the minimal congruent torus
filtration for `none`, and the root block `U_{a,x,t} U_{2a,x,t}` for `some a`. -/
def assemblyPieceGroup (x : B.Apartment) (t : ℝ≥0) :
    Option B.IndivisibleRoot → Subgroup (rationalPoints H)
  | none => B.torusImageWith (B.minimalCongruentTorusFiltration hT) t
  | some a => B.rootBlockSubgroup x t a.1

/-- The factor subgroups carry the depth-`t` factor sets `minimalCongruentFactorSet`. -/
theorem coe_assemblyPieceGroup (x : B.Apartment) (t : ℝ≥0) (o : Option B.IndivisibleRoot) :
    (B.assemblyPieceGroup hT x t o : Set (rationalPoints H)) =
      B.minimalCongruentFactorSet hT x t (o.map Subtype.val) := by
  cases o with
  | none => rfl
  | some a =>
    change (B.rootBlockSubgroup x t a.1 : Set (rationalPoints H)) =
      B.apartment.filtrationBlock x (fun _ => (t : ℝ)) a.1
    rw [B.rootBlockSubgroup_eq_filtrationBlockSubgroup x t a.1]
    rfl

/-- The Lie pieces of a model `M` at depth `t`: the torus lattice `dj(t(K)_t)` for `none`, and
`Lie(M) ∩ (𝔤_a + 𝔤_{2a})` for `some a`. -/
def assemblyPieceLie (M : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) H)
    (t : ℝ≥0) :
    Option B.IndivisibleRoot →
      Submodule (fixedFieldIntegers F) (GenericLie (fixedFieldIntegers F) H)
  | none => B.minimalCongruentTorusLie hT t
  | some a => M.lieLattice ⊓ B.rootLieSpace a.1

/-- The weight pieces of `Lie(H)`: the zero weight space for `none`, and `𝔤_a + 𝔤_{2a}` for
`some a`. -/
def assemblyPieceWeight :
    Option B.IndivisibleRoot →
      Submodule (fixedFieldIntegers F) (GenericLie (fixedFieldIntegers F) H)
  | none => B.zeroWeightLieSpace
  | some a => B.rootLieSpace a.1

/-- The torus isomorphism and the root-block isomorphisms, as one family indexed by
`Option B.IndivisibleRoot`. -/
def assemblyPieceHom (x : B.Apartment) (r s : ℝ≥0)
    (Mr Ms : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) H)
    (φT : B.torusImageWith (B.minimalCongruentTorusFiltration hT) r →*
      Multiplicative ((B.minimalCongruentTorusLie hT r).toAddSubgroup ⧸
        (B.minimalCongruentTorusLie hT s).toAddSubgroup.addSubgroupOf
          (B.minimalCongruentTorusLie hT r).toAddSubgroup))
    (φR : ∀ a : B.IndivisibleRoot, B.rootBlockSubgroup x r a.1 →*
      Multiplicative ((Mr.lieLattice ⊓ B.rootLieSpace a.1).toAddSubgroup ⧸
        (Ms.lieLattice ⊓ B.rootLieSpace a.1).toAddSubgroup.addSubgroupOf
          (Mr.lieLattice ⊓ B.rootLieSpace a.1).toAddSubgroup)) :
    ∀ o : Option B.IndivisibleRoot, B.assemblyPieceGroup hT x r o →*
      Multiplicative ((B.assemblyPieceLie hT Mr r o).toAddSubgroup ⧸
        (B.assemblyPieceLie hT Ms s o).toAddSubgroup.addSubgroupOf
          (B.assemblyPieceLie hT Mr r o).toAddSubgroup)
  | none => φT
  | some a => φR a

/-! ### The Lie grading -/

section Grading

variable {B hT}
variable {M : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) H} {t : ℝ≥0}

/-- The Lie pieces of `M` lie in `Lie(M)`. -/
theorem assemblyPieceLie_le
    (h : M.lieLattice = B.minimalCongruentTorusLie hT t ⊔
      ⨆ a : B.IndivisibleRoot, M.lieLattice ⊓ B.rootLieSpace a.1)
    (o : Option B.IndivisibleRoot) : B.assemblyPieceLie hT M t o ≤ M.lieLattice := by
  cases o with
  | none => exact (le_sup_left : B.minimalCongruentTorusLie hT t ≤ _).trans_eq h.symm
  | some a => exact inf_le_left

/-- The Lie pieces of `M` lie in the weight pieces. -/
theorem assemblyPieceLie_le_weight
    (h : M.lieLattice ⊓ B.zeroWeightLieSpace = B.minimalCongruentTorusLie hT t)
    (o : Option B.IndivisibleRoot) : B.assemblyPieceLie hT M t o ≤ B.assemblyPieceWeight o := by
  cases o with
  | none => exact h.symm.trans_le inf_le_right
  | some a => exact inf_le_right

/-- `Lie(M)` is the supremum of its Lie pieces. -/
theorem eq_iSup_assemblyPieceLie
    (h : M.lieLattice = B.minimalCongruentTorusLie hT t ⊔
      ⨆ a : B.IndivisibleRoot, M.lieLattice ⊓ B.rootLieSpace a.1) :
    M.lieLattice = ⨆ o, B.assemblyPieceLie hT M t o := by
  rw [iSup_option]
  exact h

end Grading

/-! ### Independence of the weight pieces -/

/-- A positive multiple of a relative root is nonzero, since a generic cocharacter pairs
nontrivially with the root. -/
theorem nsmul_ne_zero_of_isGenericCocharacter {ν : cocharacterLattice B.S}
    (hν : IsGenericCocharacter B.i ν) {a : characterLattice B.S} (ha : a ∈ relativeRoots B.i)
    {m : ℕ} (hm : 0 < m) : m • a ≠ 0 := by
  intro h0
  apply hν a ha
  have h := congrArg (fun χ => latticePairing B.S χ ν) h0
  simp only [map_nsmul, LinearMap.smul_apply, map_zero, LinearMap.zero_apply,
    nsmul_eq_mul] at h
  rcases mul_eq_zero.1 h with h | h
  · exact absurd (by exact_mod_cast h) hm.ne'
  · exact h

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 450000 in
/-- If vectors `w j` of the weight pieces of distinct indices `e j` sum to zero, then each
`w j` is zero: the zero weight space and the spans `𝔤_a + 𝔤_{2a}` of distinct indivisible
roots are independent. -/
theorem eq_zero_of_sum_mem_assemblyPieceWeight {ν : cocharacterLattice B.S}
    (hν : IsGenericCocharacter B.i ν) {n : ℕ} {e : Fin n → Option B.IndivisibleRoot}
    (he : Function.Injective e) (w : Fin n → GenericLie (fixedFieldIntegers F) H)
    (hw : ∀ j, w j ∈ B.assemblyPieceWeight (e j)) (hsum : ∑ j, w j = 0) (j : Fin n) :
    w j = 0 := by
  classical
  let : Smooth H.X.hom := B.isConnectedReductive.smooth
  let : Mono B.i.hom.hom.left := B.isMaximalSplitTorus.isSplitSubtorus.mono
  have hS : IsSplitTorus B.S.toGrp := B.isMaximalSplitTorus.isSplitSubtorus.1
  let W : characterLattice B.S → Submodule (UnramifiedClosure F)
      (Additive (lieKernel H (UnramifiedClosure F))) := weightSpace B.i
  let T : Option B.IndivisibleRoot → Set (characterLattice B.S) := fun o =>
    Option.elim o {0} fun a => (RelativeRoot.cyclicTail (a.1 : characterLattice B.S) 1 : Set _)
  have h0 : ∀ a : B.IndivisibleRoot,
      (0 : characterLattice B.S) ∉ (RelativeRoot.cyclicTail (a.1 : characterLattice B.S) 1 :
        Set (characterLattice B.S)) := by
    rintro a ⟨m, -, hm, hma⟩
    exact B.nsmul_ne_zero_of_isGenericCocharacter hν a.1.2 hm hma
  have hTd : Pairwise (Function.onFun Disjoint T) := by
    rintro (_ | a) (_ | b) hab
    · exact absurd rfl hab
    · refine Set.disjoint_left.2 fun χ h1 h2 => h0 b ?_
      change χ ∈ ({0} : Set (characterLattice B.S)) at h1
      rw [Set.mem_singleton_iff] at h1
      rw [h1] at h2
      exact h2
    · refine Set.disjoint_left.2 fun χ h1 h2 => h0 a ?_
      change χ ∈ ({0} : Set (characterLattice B.S)) at h2
      rw [Set.mem_singleton_iff] at h2
      rw [h2] at h1
      exact h1
    · have hne : (a.1 : characterLattice B.S) ≠ b.1 := fun h =>
        hab (congrArg some (Subtype.ext (Subtype.ext h)))
      exact B.hasOppositeFactorPairs.disjoint_cyclicTail_indivisibleRoots B.i hS a.2 b.2 hne
  have hW : iSupIndep W :=
    (isInternal_weightSpace_of_isSplitTorus _ H B.S hS B.i).submodule_iSupIndep
  have hmem : ∀ (o : Option B.IndivisibleRoot) (X : GenericLie (fixedFieldIntegers F) H),
      X ∈ B.assemblyPieceWeight o →
        (X : Additive (lieKernel H (UnramifiedClosure F))) ∈ ⨆ χ ∈ T o, W χ := by
    rintro (_ | a) X hX
    · change (X : Additive (lieKernel H (UnramifiedClosure F))) ∈ weightSpace B.i 0 at hX
      exact le_biSup W (Set.mem_singleton (0 : characterLattice B.S)) hX
    · let χa : characterLattice B.S := a.1
      change (X : Additive (lieKernel H (UnramifiedClosure F))) ∈
        ⨆ m : {m : ℕ // 0 < m}, weightSpace B.i (m.1 • χa) at hX
      have hle : (⨆ m : {m : ℕ // 0 < m}, W (m.1 • χa)) ≤ ⨆ χ ∈ T (some a), W χ := by
        refine iSup_le fun m => le_biSup W ?_
        exact ⟨m.1, m.2, m.2, rfl⟩
      exact hle hX
  let v : Fin n → Additive (lieKernel H (UnramifiedClosure F)) := w
  have hv (j : Fin n) : v j ∈ ⨆ χ ∈ T (e j), W χ := hmem (e j) (w j) (hw j)
  have hv0 : ∑ j : Fin n, v j = 0 := hsum
  exact eq_zero_of_sum_mem_weight_spans W T hW hTd e he v hv hv0 j

/-! ### The ordering of the factors -/

section Index

variable {B}
variable {nneg npos : ℕ}

/-- The factor indices in the order of `orderedIntegralIndex`: the roots `aneg`, the torus, the
roots `apos`. -/
def assemblyIndex (aneg : Fin nneg → B.IndivisibleRoot) (apos : Fin npos → B.IndivisibleRoot) :
    Fin (nneg + (npos + 1)) → Option B.IndivisibleRoot :=
  Fin.addCases (fun j => some (aneg j)) (Fin.cases none fun j => some (apos j))

theorem orderedIntegralIndex_eq_map_assemblyIndex (aneg : Fin nneg → B.IndivisibleRoot)
    (apos : Fin npos → B.IndivisibleRoot) (j : Fin (nneg + (npos + 1))) :
    BruhatTits.IntegralModels.TorusRootModelFamilyData.orderedIntegralIndex (C := B)
        (fun j => (aneg j).1) (fun j => (apos j).1) j =
      (assemblyIndex aneg apos j).map Subtype.val := by
  induction j using Fin.addCases with
  | left j =>
    simp only [BruhatTits.IntegralModels.TorusRootModelFamilyData.orderedIntegralIndex,
      assemblyIndex, Fin.addCases_left, Option.map_some]
  | right j =>
    induction j using Fin.cases with
    | zero =>
      simp only [BruhatTits.IntegralModels.TorusRootModelFamilyData.orderedIntegralIndex,
        assemblyIndex, Fin.addCases_right, Fin.cases_zero, Option.map_none]
    | succ j =>
      simp only [BruhatTits.IntegralModels.TorusRootModelFamilyData.orderedIntegralIndex,
        assemblyIndex, Fin.addCases_right, Fin.cases_succ, Option.map_some]

theorem assemblyIndex_injective {aneg : Fin nneg → B.IndivisibleRoot}
    {apos : Fin npos → B.IndivisibleRoot} (hneg : Function.Injective aneg)
    (hpos : Function.Injective apos) (hsep : ∀ j j', aneg j ≠ apos j') :
    Function.Injective (assemblyIndex aneg apos) := by
  intro j j' h
  induction j using Fin.addCases with
  | left j =>
    induction j' using Fin.addCases with
    | left j' =>
      simp only [assemblyIndex, Fin.addCases_left, Option.some.injEq] at h
      rw [hneg h]
    | right j' =>
      induction j' using Fin.cases with
      | zero => simp only [assemblyIndex, Fin.addCases_left, Fin.addCases_right,
          Fin.cases_zero, reduceCtorEq] at h
      | succ j' =>
        simp only [assemblyIndex, Fin.addCases_left, Fin.addCases_right, Fin.cases_succ,
          Option.some.injEq] at h
        exact absurd h (hsep j j')
  | right j =>
    induction j using Fin.cases with
    | zero =>
      induction j' using Fin.addCases with
      | left j' => simp only [assemblyIndex, Fin.addCases_left, Fin.addCases_right,
          Fin.cases_zero, reduceCtorEq] at h
      | right j' =>
        induction j' using Fin.cases with
        | zero => rfl
        | succ j' => simp only [assemblyIndex, Fin.addCases_right, Fin.cases_zero,
            Fin.cases_succ, reduceCtorEq] at h
    | succ j =>
      induction j' using Fin.addCases with
      | left j' =>
        simp only [assemblyIndex, Fin.addCases_left, Fin.addCases_right, Fin.cases_succ,
          Option.some.injEq] at h
        exact absurd h.symm (hsep j' j)
      | right j' =>
        induction j' using Fin.cases with
        | zero => simp only [assemblyIndex, Fin.addCases_right, Fin.cases_zero,
            Fin.cases_succ, reduceCtorEq] at h
        | succ j' =>
          simp only [assemblyIndex, Fin.addCases_right, Fin.cases_succ,
            Option.some.injEq] at h
          rw [hpos h]

theorem assemblyIndex_surjective {aneg : Fin nneg → B.IndivisibleRoot}
    {apos : Fin npos → B.IndivisibleRoot}
    (hcover : ∀ a : B.IndivisibleRoot, (∃ j, aneg j = a) ∨ ∃ j, apos j = a) :
    Function.Surjective (assemblyIndex aneg apos) := by
  rintro (_ | a)
  · exact ⟨Fin.natAdd nneg 0, by simp only [assemblyIndex, Fin.addCases_right, Fin.cases_zero]⟩
  · rcases hcover a with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨Fin.castAdd (npos + 1) j, by simp only [assemblyIndex, Fin.addCases_left]⟩
    · exact ⟨Fin.natAdd nneg j.succ, by
        simp only [assemblyIndex, Fin.addCases_right, Fin.cases_succ]⟩

end Index

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
/-- The indivisible roots that pair positively with a cocharacter admit an injective
enumeration by `Fin`. -/
theorem exists_indivisiblePositiveRoots_enumeration (v : cocharacterLattice B.S) :
    ∃ (n : ℕ) (a : Fin n → B.IndivisibleRoot),
      Function.Injective (fun j => (a j).1) ∧
      Set.range (fun j => ((a j).1 : characterLattice B.S)) =
        RelativeRoot.indivisiblePositiveRoots B.i v := by
  have hroots : (relativeRoots B.i).Finite := B.finite_relativeRoots
  have hfin : (RelativeRoot.indivisiblePositiveRoots B.i v).Finite :=
    hroots.subset (fun _ ha => ha.1.1)
  obtain ⟨n, e, hrange⟩ := hfin.fin_embedding
  have he (j : Fin n) : e j ∈ RelativeRoot.indivisiblePositiveRoots B.i v :=
    hrange ▸ Set.mem_range_self j
  let a (j : Fin n) : B.IndivisibleRoot := ⟨⟨e j, (he j).1.1⟩, (he j).1⟩
  exact ⟨n, a, fun _ _ h => e.injective (congrArg Subtype.val h), hrange⟩

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
/-- For a generic cocharacter, the signed root enumerations and the torus together enumerate
the indices of the assembly. -/
theorem exists_assemblyIndex {ν : cocharacterLattice B.S} (hν : IsGenericCocharacter B.i ν) :
    ∃ (nneg npos : ℕ) (neg : Fin nneg → B.IndivisibleRoot) (pos : Fin npos → B.IndivisibleRoot),
      Function.Injective (fun j => (neg j).1) ∧
      Set.range (fun j => ((neg j).1 : characterLattice B.S)) =
        RelativeRoot.indivisiblePositiveRoots B.i (-ν) ∧
      Function.Injective (fun j => (pos j).1) ∧
      Set.range (fun j => ((pos j).1 : characterLattice B.S)) =
        RelativeRoot.indivisiblePositiveRoots B.i ν ∧
      Function.Bijective (assemblyIndex neg pos) := by
  obtain ⟨nneg, neg, hneginj, hrneg⟩ := B.exists_indivisiblePositiveRoots_enumeration (-ν)
  obtain ⟨npos, pos, hposinj, hrpos⟩ := B.exists_indivisiblePositiveRoots_enumeration ν
  have hn (j : Fin nneg) : (neg j).1.1 ∈ RelativeRoot.indivisiblePositiveRoots B.i (-ν) :=
    hrneg ▸ Set.mem_range_self j
  have hp (j : Fin npos) : (pos j).1.1 ∈ RelativeRoot.indivisiblePositiveRoots B.i ν :=
    hrpos ▸ Set.mem_range_self j
  refine ⟨nneg, npos, neg, pos, hneginj, hrneg, hposinj, hrpos, ?_, ?_⟩
  · refine assemblyIndex_injective
      (fun _ _ h => hneginj (congrArg Subtype.val h))
      (fun _ _ h => hposinj (congrArg Subtype.val h)) ?_
    intro j k h
    have hpair : 0 < latticePairing B.S (neg j).1.1 (-ν) := (hn j).2
    have hpositive : 0 < latticePairing B.S (pos k).1.1 ν := (hp k).2
    have hchar : (neg j).1.1 = (pos k).1.1 :=
      congrArg (fun a : B.IndivisibleRoot => a.1.1) h
    rw [hchar, map_neg (latticePairing B.S (pos k).1.1) ν] at hpair
    exact (not_lt_of_gt hpositive) (neg_pos.mp hpair)
  · apply assemblyIndex_surjective (aneg := neg) (apos := pos)
    intro a
    rcases lt_or_gt_of_ne (hν a.1.1 a.1.2) with h | h
    · have ha : a.1.1 ∈ RelativeRoot.indivisiblePositiveRoots B.i (-ν) :=
        ⟨a.2, (map_neg (latticePairing B.S a.1.1) ν).symm ▸ neg_pos.mpr h⟩
      obtain ⟨j, hj⟩ := hrneg.symm ▸ ha
      exact Or.inl ⟨j, Subtype.ext (Subtype.ext hj)⟩
    · have ha : a.1.1 ∈ RelativeRoot.indivisiblePositiveRoots B.i ν := ⟨a.2, h⟩
      obtain ⟨j, hj⟩ := hrpos.symm ▸ ha
      exact Or.inr ⟨j, Subtype.ext (Subtype.ext hj)⟩

end MaximalUnramified.BuildingData

open MaximalUnramified.BuildingData
open BruhatTits.IntegralModels (minimalCongruentFactorSet_subset minimalCongruentMoyPrasad_antitone)
open BruhatTits.IntegralModels.TorusRootModelFamilyData (orderedIntegralIndex)

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 2500000 in
/-- The torus and root-block quotient homomorphisms assemble into a compatible quotient
homomorphism over the maximal unramified field, using ordered factors and the Lie grading. -/
theorem unramifiedMoyPrasadAssemblyStatement : UnramifiedMoyPrasadAssemblyStatement.{u} := by
  intro hfactors hgrading F _ _ _ _ H _ B hT x r s hr hrs hs2 Mr Ms hMr hMs hptsr hptss I ρ ℓ
  rintro ⟨φT, hφTs, hφTk, hφTc⟩ ⟨φR, hφR, hφRc⟩
  classical
  obtain ⟨ν, hν⟩ := B.exists_genericCocharacter
  obtain ⟨nneg, npos, neg, pos, hneginj, hrneg, hposinj, hrpos, hidxi, hidxs⟩ :=
    B.exists_assemblyIndex hν
  let aneg (j : Fin nneg) : relativeRoots B.i := (neg j).1
  let apos (j : Fin npos) : relativeRoots B.i := (pos j).1
  let J := Fin (nneg + (npos + 1))
  let idx : J → Option B.IndivisibleRoot := assemblyIndex neg pos
  let Gr := B.minimalCongruentMoyPrasad hT x r
  let Gs := B.minimalCongruentMoyPrasad hT x s
  let Pr (j : J) := B.assemblyPieceGroup hT x r (idx j)
  let Ps (j : J) := B.assemblyPieceGroup hT x s (idx j)
  let Ar := Mr.lieLattice.toAddSubgroup
  let As := Ms.lieLattice.toAddSubgroup
  let Lr (j : J) := (B.assemblyPieceLie hT Mr r (idx j)).toAddSubgroup
  let Ls (j : J) := (B.assemblyPieceLie hT Ms s (idx j)).toAddSubgroup
  let W (j : J) := (B.assemblyPieceWeight (idx j)).toAddSubgroup
  let ord (j : J) := orderedIntegralIndex (C := B) aneg apos j
  have hfactor (t : ℝ≥0) (j : J) (p : rationalPoints H) :
      p ∈ B.assemblyPieceGroup hT x t (idx j) ↔ p ∈ B.minimalCongruentFactorSet hT x t (ord j) := by
    change p ∈ (B.assemblyPieceGroup hT x t (idx j) : Set (rationalPoints H)) ↔ _
    rw [B.coe_assemblyPieceGroup]
    rw [show ord j = (idx j).map Subtype.val from orderedIntegralIndex_eq_map_assemblyIndex neg pos j]
  have hsrr : s ≤ r + r := by simpa only [two_mul] using hs2
  have hcomm : ⁅Gr, Gr⁆ ≤ Gs :=
    (B.minimalCongruentMoyPrasad_commutator_le hT x r r).trans
      (minimalCongruentMoyPrasad_antitone B hT x hsrr)
  have hPr (j : J) : Pr j ≤ Gr := fun p hg =>
    minimalCongruentFactorSet_subset B hT x r (ord j) ((hfactor r j p).1 hg)
  have hfac (g : rationalPoints H) (hg : g ∈ Gr) :
      ∃ p : J → rationalPoints H, (∀ j, p j ∈ Pr j) ∧ (List.ofFn p).prod = g := by
    obtain ⟨p, hp, hprod⟩ :=
      B.minimalCongruentMoyPrasad_exists_orderedFactors hT x r hr ν hν aneg apos hrneg hrpos hg
    exact ⟨p, fun j => (hfactor r j (p j)).2 (hp j), hprod⟩
  have huniq (p : J → rationalPoints H) (hp : ∀ j, p j ∈ Pr j) :
      (List.ofFn p).prod ∈ Gs ↔ ∀ j, p j ∈ Ps j :=
    (hfactors F H B hT x r s hr hrs ν hν nneg npos aneg apos hneginj hrneg hposinj hrpos p
      (fun j => (hfactor r j (p j)).1 (hp j))).trans
        (forall_congr' fun j => (hfactor s j (p j)).symm)
  have hGradingR := hgrading F H B hT x r Mr hMr hptsr
  have hGradingS := hgrading F H B hT x s Ms hMs hptss
  have hLr (j : J) : Lr j ≤ Ar :=
    assemblyPieceLie_le (B := B) (hT := hT) hGradingR.2 (idx j)
  have hLs (j : J) : Ls j ≤ As :=
    assemblyPieceLie_le (B := B) (hT := hT) hGradingS.2 (idx j)
  have hLrW (j : J) : Lr j ≤ W j :=
    assemblyPieceLie_le_weight (B := B) (hT := hT) hGradingR.1 (idx j)
  have hLsW (j : J) : Ls j ≤ W j :=
    assemblyPieceLie_le_weight (B := B) (hT := hT) hGradingS.1 (idx j)
  have hAr (X : GenericLie (fixedFieldIntegers F) H) (hX : X ∈ Ar) :
      ∃ w : J → GenericLie (fixedFieldIntegers F) H, (∀ j, w j ∈ Lr j) ∧ ∑ j, w j = X := by
    change X ∈ Mr.lieLattice at hX
    rw [eq_iSup_assemblyPieceLie hGradingR.2] at hX
    exact MoyPrasadPieceAssembly.exists_sum_of_mem_iSup (B.assemblyPieceLie hT Mr r) idx hidxs hX
  have hAs (X : GenericLie (fixedFieldIntegers F) H) (hX : X ∈ As) :
      ∃ w : J → GenericLie (fixedFieldIntegers F) H, (∀ j, w j ∈ Ls j) ∧ ∑ j, w j = X := by
    change X ∈ Ms.lieLattice at hX
    rw [eq_iSup_assemblyPieceLie hGradingS.2] at hX
    exact MoyPrasadPieceAssembly.exists_sum_of_mem_iSup (B.assemblyPieceLie hT Ms s) idx hidxs hX
  have hW (w : J → GenericLie (fixedFieldIntegers F) H) (hw : ∀ j, w j ∈ W j)
      (hsum : ∑ j, w j = 0) (j : J) : w j = 0 :=
    B.eq_zero_of_sum_mem_assemblyPieceWeight hν hidxi w hw hsum j
  let pieceHom := B.assemblyPieceHom hT x r s Mr Ms φT φR
  have hpiece (o : Option B.IndivisibleRoot) : Function.Surjective (pieceHom o) ∧
      (pieceHom o).ker =
        (B.assemblyPieceGroup hT x s o).subgroupOf (B.assemblyPieceGroup hT x r o) := by
    cases o with
    | none => exact ⟨hφTs, hφTk⟩
    | some a => exact hφR a
  have hcompat (i : I) (o : Option B.IndivisibleRoot) (g : B.assemblyPieceGroup hT x r o)
      (X : (B.assemblyPieceLie hT Mr r o).toAddSubgroup)
      (h : pieceHom o g = Multiplicative.ofAdd (QuotientAddGroup.mk X)) :
      ∃ (o' : Option B.IndivisibleRoot) (hg : ρ i g ∈ B.assemblyPieceGroup hT x r o')
        (hX : ℓ i X ∈ (B.assemblyPieceLie hT Mr r o').toAddSubgroup),
        pieceHom o' ⟨_, hg⟩ = Multiplicative.ofAdd (QuotientAddGroup.mk ⟨_, hX⟩) := by
    cases o with
    | none =>
      change B.torusImageWith (B.minimalCongruentTorusFiltration hT) r at g
      change (B.minimalCongruentTorusLie hT r).toAddSubgroup at X
      change φT g = Multiplicative.ofAdd (QuotientAddGroup.mk X) at h
      refine ⟨none, ?_⟩
      exact hφTc i g X h
    | some a =>
      change B.rootBlockSubgroup x r a.1 at g
      change (Mr.lieLattice ⊓ B.rootLieSpace a.1).toAddSubgroup at X
      change φR a g = Multiplicative.ofAdd (QuotientAddGroup.mk X) at h
      obtain ⟨b, hb⟩ := hφRc i a g X h
      exact ⟨some b, hb⟩
  let φ : ∀ j, Pr j →* Multiplicative (Lr j ⧸ (Ls j).addSubgroupOf (Lr j)) :=
    fun j => pieceHom (idx j)
  have hφs (j : J) : Function.Surjective (φ j) := (hpiece (idx j)).1
  have hφk (j : J) : (φ j).ker = (Ps j).subgroupOf (Pr j) := (hpiece (idx j)).2
  have hφc (i : I) (j : J) (g : Pr j) (X : Lr j)
      (h : φ j g = Multiplicative.ofAdd (QuotientAddGroup.mk X)) :
      ∃ (j' : J) (hg : ρ i g ∈ Pr j') (hX : ℓ i X ∈ Lr j'),
        φ j' ⟨_, hg⟩ = Multiplicative.ofAdd (QuotientAddGroup.mk ⟨_, hX⟩) := by
    obtain ⟨o, ho⟩ := hcompat i (idx j) g X h
    obtain ⟨j', rfl⟩ := hidxs o
    exact ⟨j', ho⟩
  have assembled := MoyPrasadPieceAssembly.exists_assembled_hom
    (Γ := rationalPoints H) (M := GenericLie (fixedFieldIntegers F) H) (I := I)
    (n := nneg + (npos + 1))
    (Gr := Gr) (Gs := Gs) (Ar := Ar) (As := As)
    (Pr := Pr) (Ps := Ps) (Lr := Lr) (Ls := Ls) (W := W)
    hcomm hPr hfac huniq hLr hLs hAr hAs hLrW hLsW hW φ hφs hφk ρ ℓ hφc
  exact assembled

end Langlands.Geometry.Building
