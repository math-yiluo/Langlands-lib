import Langlands.Representation.CuspidalSupport.RationalNormKernelFixedLevelFinitenessProof
import Langlands.Representation.Compact.CompactIsotypicSplittingProof
import Langlands.Representation.Compact.ProjectorCofan
import Langlands.Representation.CompactCoefficient.TotalProjector
import Langlands.Representation.CompactCoefficient.TotalCompactness
import Langlands.Representation.Category.DisjointConstituentCoproduct
import Langlands.AlgebraicGeometry.PointTopology.RationalPointHaarProof
import Langlands.Representation.Plancherel.RationalNormKernelUnimodularProof
import Langlands.Representation.Unitary.CentralQuotientForm
import Langlands.Topology.Nonarchimedean.Subgroup
import Mathlib.Topology.Algebra.Nonarchimedean.TotallyDisconnected

/-! # Category decomposition of the actual norm kernel in Renard VI.3.4 -/

noncomputable section

open CategoryTheory Limits MeasureTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Renard.CompactRepresentation
open Langlands.CompactCoefficientClass
open scoped CategoryTheory.MonObj

namespace Langlands.CuspidalSupport

universe uF uV

section CompactClasses

variable {H : Type uF} [Group H] [TopologicalSpace H]
  [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
  [MeasurableSpace H] [BorelSpace H] (m : Measure H) [m.IsHaarMeasure]

section FactorComparison

variable [IsTopologicalGroup H]

/-- A class sum is fixed by its projector. Conversely the internal isotypic
sum gives a smooth coproduct via its bijective summation intertwiner. -/
private theorem classCoproduct_iff_projector_fixed
    [SigmaCompactSpace H] [m.Regular] [m.IsMulRightInvariant]
    (c : CompactCoefficientClass.{uF, uV} H) (A : SmoothRep.{0, uF, uV} ℂ H) :
    (∃ (I : Type uV) (D : I → IrreducibleCompactCoefficientRep.{uF, uV} H)
      (j : ∀ i, (D i).obj ⟶ A), (∀ i, ofRep (D i) = c) ∧
        Nonempty (IsColimit (Cofan.mk A j))) ↔ ∀ x : A, blockProjector m c A x = x := by
  classical
  constructor
  · rintro ⟨I, D, j, hc, ⟨hj⟩⟩ x
    let p : A ⟶ A := SmoothRep.ofHom (blockProjector m c A)
    have hp : p = 𝟙 A := by
      apply hj.hom_ext
      rintro ⟨i⟩
      ext y
      change blockProjector m c A (SmoothRep.hom (j i) y) = SmoothRep.hom (j i) y
      rw [blockProjector_natural m c (j i), ← hc i, blockProjector_rep]
    exact congrArg (fun f : A ⟶ A => SmoothRep.hom f x) hp
  · intro hfix
    obtain ⟨I, W, hIndep, hSpan, hW⟩ := (isotypicPart_iff_blockProjector_fixed m c A).mpr hfix
    let D (i : I) : IrreducibleCompactCoefficientRep.{uF, uV} H :=
      ⟨SmoothRep.subrepresentation A (W i), (hW i).choose⟩
    let j (i : I) : (D i).obj ⟶ A := SmoothRep.subtype A (W i)
    refine ⟨I, D, j, fun i => (hW i).choose_spec, ⟨?_⟩⟩
    apply SmoothRep.cofanIsColimitOfBijective (fun i => (D i).obj)
    change Function.Bijective (DirectSum.coeLinearMap (fun i => (W i).toSubmodule))
    apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    · intro i
      have hi := congrArg Subrepresentation.toSubmodule (disjoint_iff.mp (hIndep i))
      simp only [Subrepresentation.toSubmodule_inf, Subrepresentation.toSubmodule_iSup] at hi
      exact disjoint_iff.mpr hi
    · rw [← Subrepresentation.toSubmodule_iSup, hSpan]
      rfl

/-- The remaining factor excludes every nonzero compact smooth subquotient.
Naturality of the class projectors carries zero action through both legs of a
subquotient, and the compact-isotypic part exhausts any compact object. -/
private theorem noCompactSubquotient_iff_projector_zero (A : SmoothRep.{0, uF, uV} ℂ H) :
    (∀ D : SmoothRep.{0, uF, uV} ℂ H, Nontrivial D → SmoothRep.IsSubquotient D A →
      ¬ HasCompactSmoothDualCoefficients D.representation) ↔
        ∀ (c : CompactCoefficientClass.{uF, uV} H) (x : A), blockProjector m c A x = 0 := by
  constructor
  · intro hA
    have hav : avoidingPart H (Set.univ : Set (CompactCoefficientClass.{uF, uV} H)) A := by
      intro D hD hDA _
      let : Representation.IsIrreducible D.representation := hD.1
      exact hA D (IsSimpleModule.nontrivial (MonoidAlgebra ℂ H) D.representation.asModule) hDA hD.2
    intro c x
    exact (avoidingPart_iff_blockProjector_zero m _ A).mp hav c (Set.mem_univ _) x
  · intro hA D hD hDA hCompact
    obtain ⟨C, i, q, hi, hq⟩ := SmoothRep.isSubquotient_iff_exists.mp hDA
    have hzero (c : CompactCoefficientClass.{uF, uV} H) (x : D) :
        blockProjector m c D x = 0 := by
      have hC (y : C) : blockProjector m c C y = 0 := by
        apply hi
        rw [← blockProjector_natural m c i, hA, map_zero]
      obtain ⟨y, rfl⟩ := hq x
      rw [blockProjector_natural m c q, hC, map_zero]
    have htop := totalIsotypicSubrepresentation_eq_top_of_compactCoefficients m D hCompact
    obtain ⟨x, hx⟩ := exists_ne (0 : D)
    apply hx
    have hmem : x ∈ totalIsotypicSubrepresentation.{uF, uV} D := by rw [htop]; trivial
    change x ∈ ⨆ c : CompactCoefficientClass.{uF, uV} H, isotypicSubrepresentation c D at hmem
    have hbot (c : CompactCoefficientClass.{uF, uV} H) : isotypicSubrepresentation c D = ⊥ := by
      rw [← blockProjector_range m c D]
      apply eq_bot_iff.mpr
      rintro _ ⟨y, rfl⟩
      exact hzero c y
    simp only [hbot, iSup_bot] at hmem
    exact (Submodule.mem_bot ℂ).mp hmem

end FactorComparison

/-- Refine the (KF) direction of IV.1.7 into its individual compact-class
components and the complementary range, using an actual range cofan. -/
private theorem categoryDecomposition_of_finite_compactClasses [NonarchimedeanGroup H]
    (P : Option (CompactCoefficientClass.{uF, uV} H) →
      ObjectProperty (SmoothRep.{0, uF, uV} ℂ H))
    (hSome : ∀ c A, P (some c) A ↔ ∀ x : A, blockProjector m c A x = x)
    (hNone : ∀ A, P none A ↔ ∀ c (x : A), blockProjector m c A x = 0)
    (hKF : ∀ K : OpenSubgroup H, IsCompact (K : Set H) →
      (fixedStratum.{uF, uV} K.toSubgroup).Finite) : Renard.IsCategoryDecomposition P := by
  classical
  constructor
  · intro A
    let p (c : CompactCoefficientClass.{uF, uV} H) := blockProjector m c A
    have hf := finiteSupport_of_finite_fixedStratum p
      (fun c => (blockProjector_ker m c A).ge) hKF
    have hp (c) (x : A) : p c (p c x) = p c x := blockProjector_idempotent m c A x
    have ho (c d) (hcd : c ≠ d) (x : A) : p c (p d x) = 0 :=
      blockProjector_orthogonal m hcd A x
    let total := pointwiseFiniteSum p hf
    have htotal (x : A) : total (total x) = total x :=
      pointwiseFiniteSum_idempotent p hf hp ho x
    have htotal_p (c) (x : A) : total (p c x) = p c x :=
      pointwiseFiniteSum_component p hf hp ho c x
    have hp_total (c) (x : A) : p c (total x) = p c x :=
      component_pointwiseFiniteSum p hf hp ho c x
    let e : Option (CompactCoefficientClass.{uF, uV} H) →
        A.representation.IntertwiningMap A.representation
      | none => Representation.IntertwiningMap.id _ - total
      | some c => p c
    have heFinite (x : A) : Function.HasFiniteSupport (fun i => e i x) :=
      Set.finite_option.mpr (hf x)
    have heIdem (i) (x : A) : e i (e i x) = e i x := by
      cases i with
      | none =>
        change (x - total x) - total (x - total x) = x - total x
        rw [map_sub, htotal, sub_self, sub_zero]
      | some c => exact hp c x
    have heOrth (i j) (hij : i ≠ j) (x : A) : e i (e j x) = 0 := by
      cases i with
      | none =>
        cases j with
        | none => exact (hij rfl).elim
        | some d =>
          change p d x - total (p d x) = 0
          rw [htotal_p, sub_self]
      | some c =>
        cases j with
        | none =>
          change p c (x - total x) = 0
          rw [map_sub, hp_total, sub_self]
        | some d => exact ho c d (fun h => hij (congrArg some h)) x
    have heSum (x : A) : (∑ᶠ i, e i x) = x := by
      rw [finsum_option (show Function.HasFiniteSupport (fun c => e (some c) x) from hf x)]
      change (x - total x) + total x = x
      exact sub_add_cancel x (total x)
    refine ⟨fun i => SmoothRep.subrepresentation A (e i).range,
      fun i => SmoothRep.subtype A (e i).range, ?_,
      ⟨SmoothRep.projectorRangeCofanIsColimit A e heFinite heIdem heOrth heSum⟩⟩
    intro i
    cases i with
    | none =>
      apply (hNone _).mpr
      intro c x
      apply SmoothRep.subtype_injective A (e none).range
      rw [← blockProjector_natural m c (SmoothRep.subtype A (e none).range), map_zero]
      obtain ⟨y, hy⟩ := x.property
      change p c x.val = 0
      rw [← hy]
      exact heOrth (some c) none (by simp) y
    | some c =>
      apply (hSome c _).mpr
      intro x
      apply SmoothRep.subtype_injective A (e (some c)).range
      rw [← blockProjector_natural m c (SmoothRep.subtype A (e (some c)).range)]
      obtain ⟨y, hy⟩ := x.property
      change p c x.val = x.val
      rw [← hy]
      exact hp c y
  · intro i j hij A B hA hB f
    cases i with
    | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some d =>
        exact hom_eq_zero_of_blockProjector_zero_fixed m d
          ((hNone A).mp hA d) ((hSome d B).mp hB) f
    | some c =>
      apply hom_eq_zero_of_blockProjector_fixed_zero m c ((hSome c A).mp hA) _ f
      cases j with
      | none => exact (hNone B).mp hB c
      | some d =>
        intro x
        rw [← (hSome d B).mp hB x]
        exact blockProjector_orthogonal m (fun h => hij (congrArg some h)) B x

end CompactClasses

/-- Renard VI.3.4, with the actual compact-class coproduct factors and the
factor excluding every nonzero compact actual subquotient. -/
theorem rationalNormKernelCategoryDecomposition :
    RationalNormKernelCategoryDecompositionStatement.{uF, uV} := by
  intro F _ _ _ _ G hG T i hi
  have := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have := hG.smooth
  have := hi.isSplitSubtorus.mono
  let : TopologicalSpace (GroupScheme.rationalPoints G) := rationalPointTopology F G.X
  intro _ _ _ ν hν hStandard hRoots hUnip
  let : IsTopologicalGroup (GroupScheme.rationalPoints G) := rationalPoint_isTopologicalGroup F G
  let : SecondCountableTopology (GroupScheme.rationalPoints G) :=
    rationalPoint_secondCountableTopology F G
  let : SecondCountableTopology (Plancherel.rationalCommonNormKernel G) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  let : LocallyCompactSpace (Plancherel.rationalCommonNormKernel G) :=
    (Plancherel.isOpen_rationalCommonNormKernel G).locallyCompactSpace
  let : NonarchimedeanGroup (Plancherel.rationalCommonNormKernel G) :=
    subgroupNonarchimedean _
  let : SigmaCompactSpace (Plancherel.rationalCommonNormKernel G) :=
    sigmaCompactSpace_of_locallyCompact_secondCountable
  let H := Plancherel.rationalCommonNormKernel G
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  let m : Measure H := Measure.haar
  let : m.IsHaarMeasure := inferInstanceAs (Measure.IsHaarMeasure (Measure.haar (G := H)))
  let : m.Regular := inferInstanceAs (Measure.Regular (Measure.haar (G := H)))
  let : m.IsMulRightInvariant := Haar.isMulRightInvariant_of_modularCharacter_eq_one
    (Plancherel.rationalNormKernelUnimodular F G hG) m
  exact categoryDecomposition_of_finite_compactClasses m (rationalNormKernelProductProperties G)
    (classCoproduct_iff_projector_fixed m) (noCompactSubquotient_iff_projector_zero m)
    (rationalNormKernelFixedLevelFiniteness.{uF, uV} F G hG T i hi ν hν hStandard hRoots hUnip)

end Langlands.CuspidalSupport
