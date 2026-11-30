import Langlands.BruhatTits.IntegralModels.MinimalCongruentUnipotentSubgroup
import Langlands.GroupScheme.IntegralModel.ClosedImmersionCriterion
import Langlands.GroupScheme.Rational.LeviFactorization
import Langlands.GroupScheme.Rational.RootSubgroupRepresentability
import Langlands.GroupScheme.Rational.RootSubgroupMultipleInclusion
import Langlands.GroupScheme.Rational.RootFactorizationFromExistence
import Langlands.GroupScheme.RelativeLevi.OppositeBorelLocalConstruction
import Langlands.Geometry.Building.RankOneDoubledInputCoroot
import Langlands.Geometry.Building.IntegerRootReflections
import Langlands.BruhatTits.IntegralModels.MultipliableRootBlockModels
import Langlands.BruhatTits.IntegralModels.MultipliableRootBlockDoubleExistence

/-! # KP Theorem 8.5.2 at constant depth over the maximal unramified integers

The smooth model of `G(K)ᵐᶜ_{x,r}` (module `MinimalCongruentModelExistence`), the factor
models of the torus and the root blocks at depth `r`, their closed embeddings (KP Lemma 8.5.5
through the ordered open cell, and through the block model of `a` for a divisible root `2a`),
the unipotent subgroup schemes (module `MinimalCongruentUnipotentSubgroup`) and the open cells
(module `MinimalCongruentCell`). The inputs are the block models of multipliable roots
(`multipliableRootBlockModel`, module `MultipliableRootBlockModels`) and the closed embedding of
the double root in them (`multipliableRootBlockDoubleExistence`, module
`MultipliableRootBlockDoubleExistence`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open Langlands.BruhatTits.IntegralModels

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Geometry.Building

set_option maxHeartbeats 6400000 in
/-- **KP Theorem 8.5.2 at the constant concave function `r`, given the multipliable root
blocks and the closed embedding of their double roots.** -/
theorem unramifiedMoyPrasadModel_of_blocks
    (hmult : MultipliableRootBlockModelStatement.{u})
    (hdouble : MultipliableRootBlockDoubleStatement.{u}) :
    UnramifiedMoyPrasadModelStatement.{u} := by
  intro F _ _ _ _ H _ B hT x r
  classical
  obtain ⟨hdvr, hhens, hsep⟩ := fixedFieldIntegers_strictHenselian F
  let := hdvr
  let := hhens
  let := hsep
  have : IsAlgClosed (IsLocalRing.ResidueField (fixedFieldIntegers F)) :=
    (fixedFieldResidueIsAlgClosure F).isAlgClosed
  have : Smooth H.X.hom := B.isConnectedReductive.smooth
  have hS : IsSplitTorus B.S.toGrp := B.isMaximalSplitTorus.isSplitSubtorus.1
  have hext := IntegralModel.fixedField_hasSmoothHomExtension IntegralModel.smoothHomExtension F
  obtain ⟨M, hMs, hMc, hMpts⟩ := exists_minimalCongruentModel hmult B hT x r
  obtain ⟨E, hrep, N₀, -, hN₀pts, A, hA⟩ := exists_minimalCongruentDepthZeroCell B hT x
  choose N hNs hNc hNpts hNcong using
    fun o => A.exists_minimalCongruentFactorModel hT hrep hmult o r
  have hφ : ∀ o, Nonempty ((N o).Hom M (A.genericMap o)) := fun o =>
    hext _ _ (A.genericMap o) (N o) M (hNs o) fun g hg => by
      rw [hMpts]
      apply minimalCongruentFactorSet_subset B hT x r o
      rw [← hNpts o]
      exact ⟨g, hg, rfl⟩
  let φ := fun o => (hφ o).some
  -- the generic factor inclusions are closed immersions
  have hincl : ∀ o, IsClosedImmersion (A.genericMap o).hom.hom.left := by
    intro o
    cases o with
    | none =>
      exact SubgroupFunctor.IsRepresentedBy.isClosedSubgroup_of_isClosedRepresentable hrep
        ⟨_, _, B.centralizer.isRepresentedBy, B.centralizer.isClosedSubgroup⟩
    | some a =>
      have ha0 : (a : characterLattice B.S) ≠ 0 := (mem_relativeRoots.mp a.2).1
      obtain ⟨U, jU, hjU, hjUc, -, -⟩ :=
        RelativeRoot.subgroup_has_smooth_closed_representative hS B.i a ha0
      exact SubgroupFunctor.IsRepresentedBy.isClosedSubgroup_of_isClosedRepresentable
        (A.rootModel a).isRootSubgroup ⟨U, jU, hjU, hjUc⟩
  -- the factor intersections, for the torus and the indivisible roots
  have hlift : ∀ o, ∀ g, rationalPoints.map (A.genericMap o) g ∈
      B.minimalCongruentFactorSet hT x r o → g ∈ (N o).integralPoints := by
    intro o g hg
    rw [← hNpts o] at hg
    obtain ⟨g', hg', heq⟩ := hg
    rw [← A.genericMap_injective hrep o heq]
    exact hg'
  have hcomapT : M.integralPoints.comap (rationalPoints.map (A.genericMap none)) ≤
      (N none).integralPoints := by
    intro g hg
    apply hlift none g
    change rationalPoints.map E.i g ∈ M.integralPoints at hg
    rw [hMpts] at hg
    let e : E.T.toGrp ≅ B.centralizer.Z :=
      hrep.isoOfIsRepresentedBy B.centralizer.isRepresentedBy
    have he : e.hom ≫ B.centralizer.j = E.i :=
      SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy_hom_comp
        hrep B.centralizer.isRepresentedBy
    have hg' : rationalPoints.map E.i g =
        rationalPoints.map B.centralizer.j (rationalPoints.map e.hom g) := by
      rw [← he]
      simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
    rw [hg'] at hg
    change rationalPoints.map E.i g ∈ B.minimalCongruentFactorSet hT x r none
    rw [hg']
    have hz : rationalPoints.map e.hom g ∈ B.minimalCongruentTorusFiltration hT r := by
      rw [← minimalCongruentMoyPrasad_comap_centralizer B hT x r]
      exact hg
    exact ⟨_, hz, rfl⟩
  have hcomapR : ∀ a : relativeRoots B.i,
      (a : characterLattice B.S) ∈ RelativeRoot.indivisibleRoots B.i →
      M.integralPoints.comap (rationalPoints.map (A.genericMap (some a))) ≤
        (N (some a)).integralPoints := by
    intro a ha g hg
    apply hlift (some a) g
    change rationalPoints.map (A.rootModel a).inclusion g ∈ M.integralPoints at hg
    rw [hMpts] at hg
    have hgU : rationalPoints.map (A.rootModel a).inclusion g ∈ rootGroupPoints B.i a := by
      change _ ∈ (RelativeRoot.subgroup B.i a).carrier (Over.mk (𝟙 _))
      rw [← (A.rootModel a).isRootSubgroup.2]
      exact SubgroupFunctor.mem_range.mpr ⟨g, rfl⟩
    by_cases h0 : r = 0
    · subst h0
      change _ ∈ B.minimalCongruentFactorSet hT x 0 (some a)
      rw [minimalCongruentFactorSet_zero_some]
      exact mem_filtration_zero_of_mem_minimalCongruentMoyPrasad B hT x a hgU hg
    · have hr : 0 < r := pos_of_ne_zero h0
      obtain ⟨ν, hν⟩ := B.isMaximalSplitTorus.1.1.exists_genericCocharacter B.i
      have hν' : IsGenericCocharacter B.i (-ν) := fun b hb => by
        rw [map_neg]
        exact neg_ne_zero.mpr (hν b hb)
      rcases lt_or_gt_of_ne (hν a a.2) with hneg | hpos
      · obtain ⟨n, apos, hi, hapos⟩ := B.exists_indivisiblePositiveRoots_injective_enumeration (-ν)
        have hmem : (a : characterLattice B.S) ∈ RelativeRoot.indivisiblePositiveRoots B.i (-ν) :=
          ⟨ha, by rw [map_neg]; omega⟩
        rw [← hapos] at hmem
        obtain ⟨k, hk⟩ := hmem
        have hak : apos k = a := Subtype.ext hk
        have h := mem_filtrationBlock_of_mem_minimalCongruentMoyPrasad B hT x hr (-ν) hν' apos hi
          hapos k (g := rationalPoints.map (A.rootModel a).inclusion g) (by rw [hak]; exact hgU)
          hg
        rw [hak] at h
        exact h
      · obtain ⟨n, apos, hi, hapos⟩ := B.exists_indivisiblePositiveRoots_injective_enumeration ν
        have hmem : (a : characterLattice B.S) ∈ RelativeRoot.indivisiblePositiveRoots B.i ν :=
          ⟨ha, hpos⟩
        rw [← hapos] at hmem
        obtain ⟨k, hk⟩ := hmem
        have hak : apos k = a := Subtype.ext hk
        have h := mem_filtrationBlock_of_mem_minimalCongruentMoyPrasad B hT x hr ν hν apos hi
          hapos k (g := rationalPoints.map (A.rootModel a).inclusion g) (by rw [hak]; exact hgU)
          hg
        rw [hak] at h
        exact h
  -- one ordered open cell
  obtain ⟨ν₀, hν₀⟩ := B.isMaximalSplitTorus.1.1.exists_genericCocharacter B.i
  obtain ⟨nneg, aneg, hanegi, haneg⟩ :=
    B.exists_indivisiblePositiveRoots_injective_enumeration (-ν₀)
  obtain ⟨npos, apos, haposi, hapos⟩ :=
    B.exists_indivisiblePositiveRoots_injective_enumeration ν₀
  let idx := TorusRootModelFamilyData.orderedIntegralIndex (C := B) aneg apos
  have hcell := A.isOpenImmersion_minimalCongruentCell hT hrep hN₀pts ν₀ hν₀ aneg apos haneg
    hapos (hA ν₀ hν₀ nneg npos aneg apos hanegi haneg haposi hapos) r M hMs hMpts
    (fun j => N (idx j)) (fun j => hNs _) (fun j => hNpts _) (fun j => φ (idx j))
  have hidx : ∀ j, idx j = none ∨ ∃ a : relativeRoots B.i, idx j = some a ∧
      (a : characterLattice B.S) ∈ RelativeRoot.indivisibleRoots B.i := by
    intro j
    induction j using Fin.addCases with
    | left k =>
      right
      refine ⟨aneg k, OrderedFixerFactorizationProof.orderedIntegralIndex_castAdd aneg apos k, ?_⟩
      have : (aneg k : characterLattice B.S) ∈ RelativeRoot.indivisiblePositiveRoots B.i (-ν₀) := by
        rw [← haneg]
        exact ⟨k, rfl⟩
      exact this.1
    | right k =>
      induction k using Fin.cases with
      | zero =>
        left
        exact OrderedFixerFactorizationProof.orderedIntegralIndex_natAdd_zero aneg apos
      | succ k =>
        right
        refine ⟨apos k, OrderedFixerFactorizationProof.orderedIntegralIndex_natAdd_succ aneg apos k,
          ?_⟩
        have : (apos k : characterLattice B.S) ∈ RelativeRoot.indivisiblePositiveRoots B.i ν₀ := by
          rw [← hapos]
          exact ⟨k, rfl⟩
        exact this.1
  have hcomapIdx : ∀ j, M.integralPoints.comap (rationalPoints.map (A.genericMap (idx j))) ≤
      (N (idx j)).integralPoints := by
    intro j
    rcases hidx j with h | ⟨a, h, ha⟩
    · rw [h]
      exact hcomapT
    · rw [h]
      exact hcomapR a ha
  have : ∀ j, IsClosedImmersion (A.genericMap (idx j)).hom.hom.left := fun j => hincl _
  have hclIdx : ∀ j, IsClosedImmersion (φ (idx j)).hom.hom.hom.left := fun j =>
    IntegralModel.Hom.isClosedImmersion_of_isOpenImmersion_orderedMultiplication
      (M := fun j => N (idx j)) (fun j => hNs _) (fun j => φ (idx j)) hcomapIdx j
  -- closed immersions for the torus and the indivisible roots
  have hclInd : ∀ o, (o = none ∨ ∃ a : relativeRoots B.i, o = some a ∧
      (a : characterLattice B.S) ∈ RelativeRoot.indivisibleRoots B.i) →
      IsClosedImmersion (φ o).hom.hom.hom.left := by
    rintro o (rfl | ⟨a, rfl, ha⟩)
    · have h := hclIdx (Fin.natAdd nneg 0)
      change IsClosedImmersion (φ (TorusRootModelFamilyData.orderedIntegralIndex aneg apos
        (Fin.natAdd nneg 0))).hom.hom.hom.left at h
      rw [OrderedFixerFactorizationProof.orderedIntegralIndex_natAdd_zero aneg apos] at h
      exact h
    · rcases lt_or_gt_of_ne (hν₀ a a.2) with hneg | hpos
      · have hmem : (a : characterLattice B.S) ∈
            RelativeRoot.indivisiblePositiveRoots B.i (-ν₀) := ⟨ha, by rw [map_neg]; omega⟩
        rw [← haneg] at hmem
        obtain ⟨k, hk⟩ := hmem
        have hak : aneg k = a := Subtype.ext hk
        have h := hclIdx (Fin.castAdd (npos + 1) k)
        change IsClosedImmersion (φ (TorusRootModelFamilyData.orderedIntegralIndex aneg apos
          (Fin.castAdd (npos + 1) k))).hom.hom.hom.left at h
        rw [OrderedFixerFactorizationProof.orderedIntegralIndex_castAdd aneg apos k, hak] at h
        exact h
      · have hmem : (a : characterLattice B.S) ∈ RelativeRoot.indivisiblePositiveRoots B.i ν₀ :=
          ⟨ha, hpos⟩
        rw [← hapos] at hmem
        obtain ⟨k, hk⟩ := hmem
        have hak : apos k = a := Subtype.ext hk
        have h := hclIdx (Fin.natAdd nneg k.succ)
        change IsClosedImmersion (φ (TorusRootModelFamilyData.orderedIntegralIndex aneg apos
          (Fin.natAdd nneg k.succ))).hom.hom.hom.left at h
        rw [OrderedFixerFactorizationProof.orderedIntegralIndex_natAdd_succ aneg apos k, hak] at h
        exact h
  -- closed immersions for all factors
  have hcl : ∀ o, IsClosedImmersion (φ o).hom.hom.hom.left := by
    intro o
    cases o with
    | none => exact hclInd none (Or.inl rfl)
    | some b =>
      by_cases hind : (b : characterLattice B.S) ∈ RelativeRoot.indivisibleRoots B.i
      · exact hclInd (some b) (Or.inr ⟨b, rfl, hind⟩)
      · -- `b = 2 • c` for a multipliable root `c`
        have hex : ∃ c ∈ relativeRoots B.i, ∃ m : ℕ, 1 < m ∧ m • c = (b : characterLattice B.S) := by
          by_contra hcon
          push Not at hcon
          exact hind ⟨b.2, fun c hc m hm => hcon c hc m hm⟩
        obtain ⟨c, hc, m, hm, hmc⟩ := hex
        have hm2 : m = 2 := by
          have hmem : m • c ∈ relativeRoots B.i := hmc ▸ b.2
          rcases B.hasOppositeFactorPairs.eq_one_or_two_of_nsmul_mem B.i hS hmem with h | h <;>
            omega
        subst hm2
        let c' : relativeRoots B.i := ⟨c, hc⟩
        have h2c : 2 • (c' : characterLattice B.S) ∈ relativeRoots B.i := hmc ▸ b.2
        have hcind := mem_indivisibleRoots_of_two_smul_mem (B := B) c' h2c
        have hcl' := hclInd (some c') (Or.inr ⟨c', rfl, hcind⟩)
        have h4 : 2 • (b : characterLattice B.S) ∉ relativeRoots B.i := by
          intro h
          rw [← hmc, ← mul_nsmul'] at h
          rcases B.hasOppositeFactorPairs.eq_one_or_two_of_nsmul_mem B.i hS h with h' | h' <;>
            omega
        -- the inclusion of `U_b` into `U_c`
        have hrepb : (RelativeRoot.subgroup B.i (2 • (c' : characterLattice B.S))).IsRepresentedBy
            (A.rootModel b).inclusion := by
          have := (A.rootModel b).isRootSubgroup
          rw [← hmc] at this
          exact this
        have hle : SubgroupFunctor.range (A.rootModel b).inclusion ≤
            RelativeRoot.subgroup B.i (c' : characterLattice B.S) := by
          rw [hrepb.2]
          exact RelativeRoot.double_subgroup_le B.i _
        let k := SubgroupFunctor.IsRepresentedBy.factorHom (A.rootModel c').isRootSubgroup
          (A.rootModel b).inclusion hle
        have hk : k ≫ (A.rootModel c').inclusion = (A.rootModel b).inclusion :=
          SubgroupFunctor.IsRepresentedBy.factorHom_comp _ _ hle
        have hptsb : (((N (some b)).integralPoints.map
            (rationalPoints.map (A.rootModel b).inclusion) : Subgroup (rationalPoints H)) :
              Set (rationalPoints H)) =
            B.apartment.filtration x (2 • (c' : characterLattice B.S)) (r : ℝ) := by
          have h := hNpts (some b)
          rw [minimalCongruentFactorSet_some_of_not_mem B hT x r b h4, ← hmc] at h
          exact h
        have hψ : Nonempty ((N (some b)).Hom (N (some c')) k) :=
          hext _ _ k (N (some b)) (N (some c')) (hNs _) fun t ht => by
            apply hlift (some c')
            change rationalPoints.map (A.rootModel c').inclusion (rationalPoints.map k t) ∈ _
            have hkt : rationalPoints.map (A.rootModel c').inclusion (rationalPoints.map k t) =
                rationalPoints.map (A.rootModel b).inclusion t := by
              rw [← hk]
              simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
            rw [hkt]
            have h1 : rationalPoints.map (A.rootModel b).inclusion t ∈
                (B.apartment.filtration x (2 • (c' : characterLattice B.S)) (r : ℝ) :
                  Set (rationalPoints H)) := by
              rw [← hptsb]
              exact ⟨t, ht, rfl⟩
            refine ⟨1, (B.apartment.filtration x c' _).one_mem, _, ?_, one_mul _⟩
            rw [B.apartment.doubleFiltration_of_mem x c' _ h2c]
            exact h1
        let ψ := hψ.some
        have : IsAffineHom (A.rootModel c').rootGroup.X.hom := (A.rootModel c').isAffineHom_rootGroup
        have : IsAffineHom (A.rootModel b).rootGroup.X.hom := (A.rootModel b).isAffineHom_rootGroup
        have hψcl : IsClosedImmersion ψ.hom.hom.hom.left :=
          hdouble F H B x c' h2c (A.rootModel c').rootGroup (A.rootModel c').inclusion
            (A.rootModel c').isRootSubgroup (A.rootModel b).rootGroup (A.rootModel b).inclusion
            hrepb k hk r (N (some c')) (N (some b)) (hNs _) (hNs _) (hNpts (some c')) hptsb ψ
        have hcomp : (φ (some b)).hom = ψ.hom ≫ (φ (some c')).hom := by
          apply IntegralModel.hom_eq_of_generic
          apply (cancel_mono M.genericIso.hom).mp
          simp only [CategoryTheory.Functor.map_comp, Category.assoc, (φ (some b)).generic_comm,
            (φ (some c')).generic_comm]
          rw [← Category.assoc, ψ.generic_comm, Category.assoc]
          change _ = (N (some b)).genericIso.hom ≫ (k ≫ (A.rootModel c').inclusion)
          rw [hk]
          rfl
        rw [hcomp, Grp.comp_hom_hom, Over.comp_left]
        infer_instance
  refine ⟨M, hMs, hMc, hMpts, A.genericGroup, A.genericMap, N, φ, hrep,
    SetLike.coe_injective (hNpts none), fun a => ⟨(A.rootModel a).isRootSubgroup, hNpts (some a)⟩,
    fun o => ⟨hNs o, hNc o, hcl o⟩, fun ν hν => ?_, ?_⟩
  · exact A.exists_minimalCongruentUnipotentSubgroup hT hrep hN₀pts hA r M hMs hMpts N hNs hNpts
      φ ν hν
  · intro ν hν nneg npos aneg apos hanegi haneg haposi hapos
    exact A.isOpenImmersion_minimalCongruentCell hT hrep hN₀pts ν hν aneg apos haneg hapos
      (hA ν hν nneg npos aneg apos hanegi haneg haposi hapos) r M hMs hMpts
      (fun j => N (TorusRootModelFamilyData.orderedIntegralIndex aneg apos j)) (fun j => hNs _)
      (fun j => hNpts _) (fun j => φ (TorusRootModelFamilyData.orderedIntegralIndex aneg apos j))

/-- **KP Theorem 8.5.2 at the constant concave function `r` over the maximal unramified
integers.** The group `G(K)ᵐᶜ_{x,r}` is the group of integral points of a smooth model `M` of
`H` with geometrically connected fibres; the torus and root factor models at depth `r` embed in
`M` as closed subgroup schemes, the positive root factors of every generic cocharacter span a
smooth closed subgroup scheme with unipotent fibres, and the ordered multiplication of the
factors is an open immersion. The block models of multipliable roots are
`multipliableRootBlockModel`, and the closed embedding of the double root in them follows from
`multipliableRootBlockDoubleExistence`. -/
theorem unramifiedMoyPrasadModel : UnramifiedMoyPrasadModelStatement.{u} :=
  unramifiedMoyPrasadModel_of_blocks multipliableRootBlockModel
    (multipliableRootBlockDouble_of_existence multipliableRootBlockDoubleExistence)

end Langlands.Geometry.Building
