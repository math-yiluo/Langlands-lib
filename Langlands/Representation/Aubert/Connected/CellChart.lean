import Langlands.Representation.Aubert.General.OppositeCellUnit
import Langlands.Representation.Aubert.General.FaceTerm
import Langlands.Representation.Aubert.General.CuspidalRemainderTransport

/-! # Open-cell units in Levi coordinates -/

noncomputable section
open CategoryTheory MeasureTheory
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
universe u v

namespace Langlands.Aubert.General
open SmoothRep FaceStage

/-- A pair of semidirect decompositions with common Levi in coordinates `B`,
with the hypotheses of the open-cell map from the first induction to the
second Jacquet functor. -/
structure CellChart (G B : Type u) [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [Group B] [TopologicalSpace B] where
  P : Subgroup G
  M : Subgroup G
  N : Subgroup G
  Q : Subgroup G
  U : Subgroup G
  d : IsSemidirectDecomposition P M N
  e : IsSemidirectDecomposition Q M U
  hN : IsClosed (N : Set G)
  hU : IsClosed (U : Set G)
  b : B ≃ₜ* M
  hproj : Continuous d.projection
  hPU : ∀ x : G, x ∈ P → x ∈ U → x = 1
  hcof : ∀ W : OpenSubgroup G, ∃ K : OpenSubgroup G,
    IsCompact (K : Set G) ∧ IsOppositeCellLevel P U K ∧ K ≤ W
  hmod : ∀ m : M,
    ((HaarModulus.closedInverseHalfCharacter U hU M e.levi_le_normalizer m : ℂˣ) : ℂ) *
    ((HaarModulus.closedHalfCharacter N hN P d.le_normalizer
      ⟨m, d.levi_le m.property⟩ : ℂˣ) : ℂ) *
    ((Jacquet.complexCharacter (HaarModulus.closedRestrictCharacter U hU M
      e.levi_le_normalizer) m : ℂˣ) : ℂ) = 1

namespace CellChart
variable {G B : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] [Group B] [TopologicalSpace B] (D : CellChart G B)

/-- Induce from `P` with the given coordinates. -/
abbrev ind := coarseInduction.{u,v} D.d D.hN D.b

/-- Restrict along `U` with the same coordinates. -/
abbrev res := coarseJacquet.{u,max u v} D.e D.hU D.b

/-- The volume of the intersection with the Jacquet radical. -/
def volume (K : OpenSubgroup G) : ℂ :=
  letI : MeasurableSpace D.U := borel _
  letI : BorelSpace D.U := ⟨rfl⟩
  letI : LocallyCompactSpace D.U := D.hU.locallyCompactSpace
  oppositeCellVolume (Measure.haar : Measure D.U) K

theorem volume_ne_zero (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) : D.volume K ≠ 0 := by
  let : MeasurableSpace D.U := borel _
  let : BorelSpace D.U := ⟨rfl⟩
  let : LocallyCompactSpace D.U := D.hU.locallyCompactSpace
  exact oppositeCellVolume_ne_zero D.hU Measure.haar K hK

/-- The original map on the literal Levi subgroup. -/
def subgroupUnit :
    𝟭 (SmoothRep.{0,u,max u v} ℂ D.M) ⟶ normalizedInductionFunctor.{u,max u v} D.d D.hN ⋙
      jacquetFunctor.{u,max u v} D.e D.hU :=
  letI : MeasurableSpace D.U := borel _
  letI : BorelSpace D.U := ⟨rfl⟩
  letI : LocallyCompactSpace D.U := D.hU.locallyCompactSpace
  oppositeCellUnit.{u,v} D.d D.hN D.hU D.e.levi_le_normalizer Measure.haar
    D.hproj D.hPU D.hcof D.hmod

/-- Transport the open-cell map to `B` using the unit of pullback equivalence. -/
def unit : 𝟭 (SmoothRep.{0,u,max u v} ℂ B) ⟶ D.ind.{u,v} ⋙ D.res.{u,v} :=
  (pullbackEquivalence.{u,u,max u v} D.b.symm).unitIso.hom ≫
    Functor.whiskerRight (Functor.whiskerLeft (pullbackFunctor D.b.symm) D.subgroupUnit.{u,v})
      (pullbackFunctor D.b)

/-- Transport of an adjunction with the specified subgroup unit. -/
def inChart (a : normalizedInductionFunctor.{u,max u v} D.d D.hN ⊣
    jacquetFunctor.{u,max u v} D.e D.hU) : D.ind.{u,v} ⊣ D.res.{u,v} :=
  (pullbackEquivalence.{u,u,max u v} D.b.symm).toAdjunction.comp a

theorem inChart_unit (a : normalizedInductionFunctor.{u,max u v} D.d D.hN ⊣
    jacquetFunctor.{u,max u v} D.e D.hU) (ha : a.unit = D.subgroupUnit.{u,v}) :
    (D.inChart a).unit = D.unit.{u,v} := by
  refine NatTrans.ext (funext fun A => ?_)
  refine (Adjunction.comp_unit_app (pullbackEquivalence.{u,u,max u v} D.b.symm).toAdjunction
    a A).trans ?_
  rw [ha]
  rfl

/-- Projection onto the Jacquet module. -/
abbrev proj (X : SmoothRep.{0,u,max u v} ℂ G) : X →ₗ[ℂ] D.res.{u,v}.obj X :=
  Jacquet.Localization.mk X.representation D.U 1

/-- Evaluation of a section in the given coordinates. -/
abbrev value (A : SmoothRep.{0,u,max u v} ℂ B) (f : D.ind.{u,v}.obj A) (x : G) : A :=
  coarseEval.{u,v} D.d D.hN D.b A f x

/-- The elementary section with value `t` on `K` and zero off `P K`. -/
def IsSection (K : OpenSubgroup G) (A : SmoothRep.{0,u,max u v} ℂ B)
    (t : A) (f : D.ind.{u,v}.obj A) : Prop :=
  (∀ x ∈ K, D.value.{u,v} A f x = t) ∧
    ∀ y : G, (¬ ∃ p : D.P, ∃ k : K, y = (p : G) * (k : G)) → D.value.{u,v} A f y = 0

/-- Compute the cell map from any such representative, without a separate fixed-vector
hypothesis on `t`. -/
theorem unit_apply (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    (hfac : IsOppositeCellLevel D.P D.U K) (A : SmoothRep.{0,u,max u v} ℂ B)
    (t : A) (f : D.ind.{u,v}.obj A) (hf : D.IsSection.{u,v} K A t f) :
    SmoothRep.hom (D.unit.{u,v}.app A) t =
      (D.volume K)⁻¹ • D.proj.{u,v} (D.ind.{u,v}.obj A) f := by
  let : MeasurableSpace D.U := borel _
  let : BorelSpace D.U := ⟨rfl⟩
  let : LocallyCompactSpace D.U := D.hU.locallyCompactSpace
  let B' := pullback D.b.symm A
  let σ := inducingRepresentation D.d D.hN B'
  have ht : t ∈ fixedVectors σ (Induction.conjOpenSubgroup D.P K 1).toSubgroup := by
    have h := eval_mem_fixed_of_forall_mul (h := D.d) (hN := D.hN) B' K f 1
      (fun l hl => (hf.1 (l * 1) (K.mul_mem hl K.one_mem)).trans (hf.1 1 K.one_mem).symm)
    exact (hf.1 1 K.one_mem) ▸ h
  have he : f = cellFunction D.d D.hN B' K hK t ht := by
    apply Induction.FiniteProductTensorBijective.smoothFunctions_ext
    intro y
    change Induction.eval D.P σ f y =
      Induction.eval D.P σ (cellFunction D.d D.hN B' K hK t ht) y
    by_cases hy : ∃ p : D.P, ∃ k : K, y = (p : G) * (k : G)
    · obtain ⟨p, k, rfl⟩ := hy
      refine (Induction.eval_covariant D.P σ f p k).trans ?_
      exact (congrArg (σ p) (hf.1 k k.property)).trans (cellFunction_apply B' K hK t ht p k).symm
    · exact (hf.2 y hy).trans (cellFunction_eq_zero B' K hK t ht y hy).symm
  rw [he]
  exact oppositeCellUnit_app_apply D.d D.hN D.hU D.e.levi_le_normalizer Measure.haar
    D.hproj D.hPU D.hcof D.hmod B' K hK hfac t ht

/-- Every inducing vector has such representatives at all sufficiently small levels. -/
theorem exists_isSection (A : SmoothRep.{0,u,max u v} ℂ B) (t : A) :
    ∃ W : OpenSubgroup G, ∀ K : OpenSubgroup G, IsCompact (K : Set G) → K ≤ W →
      ∃ f : D.ind.{u,v}.obj A, D.IsSection.{u,v} K A t f := by
  let B' := pullback D.b.symm A
  obtain ⟨W, hW⟩ := exists_openSubgroup_forall_mem_fixedVectors (hU := D.hN) D.hproj B' t
  refine ⟨W, fun K hK hKW => ⟨cellFunction D.d D.hN B' K hK t (hW K hKW), ?_,
    cellFunction_eq_zero B' K hK t (hW K hKW)⟩⟩
  intro k hk
  have he := cellFunction_apply B' K hK t (hW K hKW) 1 ⟨k, hk⟩
  rw [Subgroup.coe_one, one_mul, map_one] at he
  exact he

/-- Right translation by the level preserves a cell representative. -/
theorem value_mul (K : OpenSubgroup G) (A : SmoothRep.{0,u,max u v} ℂ B)
    (t : A) (f : D.ind.{u,v}.obj A) (hf : D.IsSection.{u,v} K A t f)
    (x y : G) (hy : y ∈ K) : D.value.{u,v} A f (x * y) = D.value.{u,v} A f x := by
  by_cases hx : ∃ p : D.P, ∃ k : K, x = (p : G) * (k : G)
  · obtain ⟨p, k, rfl⟩ := hx
    rw [mul_assoc]
    let σ := inducingRepresentation D.d D.hN (pullback D.b.symm A)
    exact (Induction.eval_covariant D.P σ f p (k * y)).trans
      ((congrArg (σ p) ((hf.1 _ (K.mul_mem k.property hy)).trans (hf.1 _ k.property).symm)).trans
        (Induction.eval_covariant D.P σ f p k).symm)
  · refine (hf.2 (x * y) ?_).trans (hf.2 x hx).symm
    rintro ⟨p, k, he⟩
    apply hx
    refine ⟨p, ⟨k * y⁻¹, K.mul_mem k.property (K.inv_mem hy)⟩, ?_⟩
    change x = (p : G) * ((k : G) * y⁻¹)
    rw [← mul_assoc, ← he, mul_inv_cancel_right]

/-- Jacquet restriction of a morphism acts on representatives. -/
theorem proj_map {X Y : SmoothRep.{0,u,max u v} ℂ G} (a : X ⟶ Y) (x : X) :
    SmoothRep.hom (D.res.{u,v}.map a) (D.proj.{u,v} X x) =
      D.proj.{u,v} Y (SmoothRep.hom a x) := rfl

end CellChart
end Langlands.Aubert.General
