import Langlands.BaseChange.ParabolicSupportJacquetAutomorphism
import Langlands.BaseChange.ProductLeviRestrictionAutomorphism
import Langlands.Representation.Geometric.ProductLeviSupportCut

/-! # Entrywise covariance on the product-Levi Jacquet support grades -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

namespace Langlands.PadicField.TopologicalData

open CategoryTheory hiding eval
open GeneralLinear Geometric Induction BaseChange

universe u v z

variable {p : ℕ} [Fact p.Prime] {D : PadicField.{v} p}
  (T : D.TopologicalData) {n : ℕ} (B : BlockShape n) (Q S : BlockRefinement B)

local notation "E" => D.Carrier
local notation "B₁" => B.flatten Q
local notation "B₂" => B.flatten S

variable {a b : ℕ} (s : letI := T.topology
  OrderedDoubleCosets ((B.flatten Q).parabolic D.Carrier)
    ((B.flatten S).parabolic D.Carrier) (a + b))
  (hcut : letI := T.topology
    s.initialOrbits ⟨a, by omega⟩ = (coarseParabolicLocus (F := D) B Q)ᶜ)
  (i : Fin b)

local notation "j" => Fin.natAdd a i
local notation "U" => parabolicInductionSupportFiltration T B₁ B₂ s
local notation "J" => parabolicJacquetSupportFiltration T B₁ B₂ s
local notation "α" => productLeviQuotientMap T B Q S
local notation "hker" => productLeviSupportCut_ker T B Q S s hcut
local notation "hsurj" => productLeviQuotientMap_surjective T B Q S
set_option quotPrecheck false in
local notation "tail" => (J).quotientTail α hker hsurj
set_option quotPrecheck false in
local notation "tailIso" => (J).quotientTailGradedIso α hker hsurj i
set_option quotPrecheck false in
local notation "I" => SmoothRep.pullbackFunctor (flattenedLeviEquivContinuous E B Q).symm ⋙
  T.normalizedRefinedInductionFunctor B Q

/-- The upper support section defines a grade in the quotient tail by mapping
its ambient Jacquet support class through the induced quotient isomorphism. -/
abbrev productLeviJacquetSupportClass :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ∀ (A : SmoothRep.{0, v, z} ℂ ((B₁).Levi E)), ((U).step (j).succ).representation A →
      ((tail).graded i).obj A := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro A f
  exact ((tailIso).hom.app A).hom (parabolicJacquetSupportClass T B₁ B₂ s j A f)

/-- Every class in the inner Jacquet support grade has an ambient upper support representative. -/
theorem productLeviJacquetSupportClass_surjective :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ∀ A : SmoothRep.{0, v, z} ℂ ((B₁).Levi E),
      Function.Surjective (T.productLeviJacquetSupportClass B Q S s hcut i A) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro A y
  let e := Representation.equivOfIso ((tailIso).app A)
  obtain ⟨f, hf⟩ := parabolicJacquetSupportClass_surjective T B₁ B₂ s j A (e.symm y)
  exact ⟨f, (congrArg e hf).trans (e.apply_symm_apply y)⟩

/-- The inner Jacquet class representing the grade is the class of the
restriction of the original upper support section to the coarse Levi. -/
theorem productLeviJacquetSupportClass_on_restriction :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ∀ (A : SmoothRep.{0, v, z} ℂ ((B₁).Levi E)) (f : ((U).step (j).succ).representation A),
      ∃ x : ((tail).step i.succ).representation A,
        x.val = refinedJacquetMk B S ((I).obj A).representation
          (productLeviRestrictionMap T B Q A f.val) ∧
        (((tail).step i.castSucc).quotientProjection ((tail).step i.succ) A).hom x =
          T.productLeviJacquetSupportClass B Q S s hcut i A f := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro A f
  let ρ := ((T.normalizedParabolicInductionFunctor B₁).obj A).representation
  let y : ((J).step (j).succ).representation A :=
    ⟨(B₂).jacquetMk ρ f.val, f.val, f.property, rfl⟩
  let x := ((((J).step (j).succ).directImageHom α).app A).hom y
  exact ⟨x, productLeviQuotientMap_mk T B Q S A f.val, rfl⟩

variable {F : Type u} [Field F] [TopologicalSpace F] [Algebra F D.Carrier]
  (w : MinimalRepresentatives (B.flatten Q) (B.flatten S))
  (L : BlockRefinement (B.flatten Q)) (R : BlockRefinement (B.flatten S))
  (hL : IsIntersectionRefinement (F := D.Carrier) (B.flatten Q) (B.flatten S) w.val L)
  (hR : IsIntersectionRefinement (F := D.Carrier) (B.flatten S) (B.flatten Q) w.val⁻¹ R)

/-- The product-Levi quotient tail inherits the covariance of the ambient
normalized Jacquet support grade. Its classes are represented by restricted
upper support sections. -/
theorem productLeviJacquetSupportComparison_periodic
    (hw : letI := T.topology; s.representative j = permutation n E w.val) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := T.fieldT2
    letI := T.generalLinearLocallyCompactSpace n
    ∀ [IsModuleTopology F E] (σ : E ≃ₐ[F] E) (k : ℕ), k ≠ 0 → σ ^ k = 1 →
      ∃ e : ∀ A : SmoothRep.{0, v, z} ℂ ((B₁).Levi E),
        (((tail).graded i).obj A).ρ.Equiv
          (T.normalizedRefinedInduced B₂ R
            (refinedIntersectionTransport E B₁ B₂ w.val L R hL.2.1 hR.2.1
              (T.normalizedRefinedJacquet B₁ L A.representation))),
        ∀ (A A' : SmoothRep.{0, v, z} ℂ ((B₁).Levi E))
          (f : ((U).step (j).succ).representation A)
          (f' : ((U).step (j).succ).representation A')
          (c : A.representation.IntertwiningMap
            (A'.representation.comp (leviAut σ B₁).toMonoidHom)),
          (∀ g : GeneralLinear n E, eval _ _ f'.val (entrywiseAut σ n g) = c (eval _ _ f.val g)) →
          ∀ m : (B₂).Levi E,
            eval _ _ (e A' (T.productLeviJacquetSupportClass B Q S s hcut i A' f')) (leviAut σ B₂ m) =
              refinedJacquetEntrywiseMap σ B₁ L c
                (eval _ _ (e A (T.productLeviJacquetSupportClass B Q S s hcut i A f)) m) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.fieldT2
  let := T.generalLinearLocallyCompactSpace n
  intro _ σ k hk hσ
  obtain ⟨e, he⟩ := T.parabolicJacquetSupportComparison_periodic.{u, v, z}
    B₁ B₂ w L R hL hR s j hw σ k hk hσ
  let eTail := fun A : SmoothRep.{0, v, z} ℂ ((B₁).Levi E) =>
    Representation.equivOfIso ((tailIso).app A)
  refine ⟨fun A => (eTail A).symm.trans (e A), ?_⟩
  intro A A' f f' c hf m
  change eval _ _ (e A' ((eTail A').symm ((eTail A')
      (parabolicJacquetSupportClass T B₁ B₂ s j A' f')))) (leviAut σ B₂ m) =
    refinedJacquetEntrywiseMap σ B₁ L c (eval _ _ (e A ((eTail A).symm ((eTail A)
      (parabolicJacquetSupportClass T B₁ B₂ s j A f)))) m)
  have hleft := congrArg (fun x => eval _ _ (e A' x) (leviAut σ B₂ m))
    ((eTail A').symm_apply_apply (parabolicJacquetSupportClass T B₁ B₂ s j A' f'))
  have hright := congrArg (fun x => refinedJacquetEntrywiseMap σ B₁ L c (eval _ _ (e A x) m))
    ((eTail A).symm_apply_apply (parabolicJacquetSupportClass T B₁ B₂ s j A f))
  exact hleft.trans ((he A A' c f f' hf m).trans hright.symm)

end Langlands.PadicField.TopologicalData
