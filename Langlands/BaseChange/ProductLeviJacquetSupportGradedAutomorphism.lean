import Langlands.BaseChange.ProductLeviJacquetSupportStability
import Langlands.BaseChange.TwistedCharacter.StableFiltration

/-! # The twisting operator on the product-Levi support grades -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

namespace Langlands.PadicField.TopologicalData

open CategoryTheory hiding eval
open GeneralLinear Geometric Induction BaseChange

universe u v z

variable {F : Type u} [Field F] [TopologicalSpace F]
  {p : ℕ} [Fact p.Prime] {D : PadicField.{v} p} [Algebra F D.Carrier]
  (T : D.TopologicalData) {n : ℕ} (B : BlockShape n) (Q S : BlockRefinement B)

local notation "E" => D.Carrier
local notation "H" => B.flatten Q
local notation "K" => B.flatten S

variable {a b : ℕ} (s : letI := T.topology
  OrderedDoubleCosets ((B.flatten Q).parabolic D.Carrier)
    ((B.flatten S).parabolic D.Carrier) (a + b))
  (hcut : letI := T.topology
    s.initialOrbits ⟨a, by omega⟩ = (coarseParabolicLocus (F := D) B Q)ᶜ)
  (w : Fin (a + b) → MinimalRepresentatives (B.flatten Q) (B.flatten S))

local notation "U" => parabolicInductionSupportFiltration T H K s
local notation "J" => parabolicJacquetSupportFiltration T H K s
local notation "q" => productLeviQuotientMap T B Q S
set_option quotPrecheck false in
local notation "tail" => (J).quotientTail q (productLeviSupportCut_ker T B Q S s hcut)
  (productLeviQuotientMap_surjective T B Q S)
set_option quotPrecheck false in
local notation "I" => SmoothRep.pullbackFunctor (flattenedLeviEquivContinuous E B Q).symm ⋙
  T.normalizedRefinedInductionFunctor B Q

variable (i : Fin b)

local notation "j" => Fin.natAdd a i

/-- For a periodic entrywise automorphism, the comparison on the actual quotient
tail carries the induced endomorphism to entrywise transport of functions with
the Jacquet map on their coefficients. -/
theorem productLeviJacquetSupportGradedEnd_periodic
    (hw : letI := T.topology; ∀ l, s.representative l = permutation n E (w l).val)
    (L : BlockRefinement (B.flatten Q)) (R : BlockRefinement (B.flatten S))
    (hL : IsIntersectionRefinement (F := E) (B.flatten Q) (B.flatten S) (w j).val L)
    (hR : IsIntersectionRefinement (F := E) (B.flatten S) (B.flatten Q) (w j).val⁻¹ R) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := T.fieldT2
    letI := T.generalLinearLocallyCompactSpace n
    ∀ [IsModuleTopology F E] (σ : E ≃ₐ[F] E) (k : ℕ), k ≠ 0 → σ ^ k = 1 →
      ∀ (A : SmoothRep.{0, v, z} ℂ ((H).Levi E))
        (c : A.representation.Equiv (A.representation.comp (leviAut σ H).toMonoidHom))
        (e : ((I).obj A).representation.Equiv
          (((I).obj A).representation.comp (leviAut σ B).toMonoidHom))
        (_he : ∀ (f : (I).obj A) (m : B.Levi E),
          eval _ _ (e f) (leviAut σ B m) = c (eval _ _ f m)),
      let d := refinedJacquetEntrywiseMap σ B S e.toIntertwiningMap
      ∀ (hd : ∀ (l : Fin (b + 1)) (x : RefinedJacquetModule B S ((I).obj A).representation),
        x ∈ ((tail).step l).obj A → d x ∈ ((tail).step l).obj A),
      ∃ eGrade : (((tail).graded i).obj A).ρ.Equiv
          (T.normalizedRefinedInduced K R
            (refinedIntersectionTransport E H K (w j).val L R hL.2.1 hR.2.1
              (T.normalizedRefinedJacquet H L A.representation))),
        ∀ (x : ((tail).graded i).obj A) (m : (K).Levi E),
          eval _ _ (eGrade ((tail).gradedEnd A d hd i x)) (leviAut σ K m) =
            refinedJacquetEntrywiseMap σ H L c.toIntertwiningMap (eval _ _ (eGrade x) m) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.fieldT2
  let := T.generalLinearLocallyCompactSpace n
  intro _ σ k hk hσ A c e he d hd
  obtain ⟨eGrade, hGrade⟩ := T.productLeviJacquetSupportComparison_periodic
    B Q S s hcut i (w j) L R hL hR (hw j) σ k hk hσ
  refine ⟨eGrade A, ?_⟩
  intro x m
  obtain ⟨f, rfl⟩ := T.productLeviJacquetSupportClass_surjective B Q S s hcut i A x
  let a := T.parabolicInductionSigmaEquiv H σ A c
  have ha := T.parabolicInductionSigmaEquiv_eval H σ A c f.val
  let f' : ((U).step (j).succ).representation A :=
    ⟨a f.val, T.parabolicInductionSupport_mem_entrywise H K s σ (fun l => (w l).val) hw
      (j).succ A A c.toLinearMap f (a f.val) ha⟩
  obtain ⟨y, hy, hyq⟩ := T.productLeviJacquetSupportClass_on_restriction B Q S s hcut i A f
  obtain ⟨y', hy', hy'q⟩ := T.productLeviJacquetSupportClass_on_restriction B Q S s hcut i A f'
  have hr : e (productLeviRestrictionMap T B Q A f.val) =
      productLeviRestrictionMap T B Q A f'.val := by
    apply Induction.smoothFunctions_ext
    intro m'
    obtain ⟨l, rfl⟩ := (leviAut σ B).surjective m'
    exact (he _ l).trans
      (T.productLeviRestrictionMap_eval_entrywise B Q σ A A c.toIntertwiningMap
        f.val f'.val ha l).symm
  have hStep : (tail).stepEnd A d hd i.succ y = y' := by
    apply Subtype.ext
    change d y.val = y'.val
    refine (congrArg d hy).trans ?_
    change refinedJacquetMk B S ((I).obj A).representation
      (e (productLeviRestrictionMap T B Q A f.val)) = y'.val
    exact (congrArg (refinedJacquetMk B S ((I).obj A).representation) hr).trans hy'.symm
  let π := (((tail).step i.castSucc).quotientProjection ((tail).step i.succ) A).hom
  have hClass : (tail).gradedEnd A d hd i (T.productLeviJacquetSupportClass B Q S s hcut i A f) =
      T.productLeviJacquetSupportClass B Q S s hcut i A f' :=
    (congrArg ((tail).gradedEnd A d hd i) hyq.symm).trans
      (((tail).gradedEnd_projection A d hd i y).trans ((congrArg π hStep).trans hy'q))
  exact (congrArg (fun t => eval _ _ (eGrade A t) (leviAut σ K m)) hClass).trans
    (hGrade A A f f' c.toIntertwiningMap ha m)

end Langlands.PadicField.TopologicalData
