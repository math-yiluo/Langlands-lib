import Langlands.BaseChange.ProductLeviJacquetSupportGradedAutomorphism
import Langlands.Group.GL.CompactOpen
import Langlands.Representation.Geometric.ProductLeviTailOrdering
import Langlands.Representation.Geometric.CosetOrbitOrdering
import Langlands.Topology.GroupAction.FiniteOrbitProof
import Langlands.Group.GL.CountabilityProof
import Langlands.Representation.Geometric.StandardIntersectionsProof
import Langlands.Representation.Geometric.PadicParabolicBruhatProof

/-! # Twisted trace expansion along the product-Levi geometric filtration -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

namespace Langlands.PadicField.TopologicalData

open CategoryTheory hiding eval
open GeneralLinear Geometric Induction BaseChange MeasureTheory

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

local notation "q" => productLeviQuotientMap T B Q S
local notation "J" => parabolicJacquetSupportFiltration T H K s
set_option quotPrecheck false in
local notation "tail" => (J).quotientTail q (productLeviSupportCut_ker T B Q S s hcut)
  (productLeviQuotientMap_surjective T B Q S)
set_option quotPrecheck false in
local notation "I" => SmoothRep.pullbackFunctor (flattenedLeviEquivContinuous E B Q).symm ⋙
  T.normalizedRefinedInductionFunctor B Q

include hcut in
/-- The distribution of the normalized Jacquet restriction of normalized
product-Levi induction is the sum of the distributions of its geometric
pieces, with entrywise transport on each piece's induced functions. -/
theorem productLeviGeometricTwistedTrace
    (hw : letI := T.topology; ∀ j, s.representative j = permutation n E (w j).val)
    (L : Fin b → BlockRefinement (B.flatten Q)) (R : Fin b → BlockRefinement (B.flatten S))
    (hL : ∀ i, IsIntersectionRefinement (F := E) (B.flatten Q) (B.flatten S)
      (w (Fin.natAdd a i)).val (L i))
    (hR : ∀ i, IsIntersectionRefinement (F := E) (B.flatten S) (B.flatten Q)
      (w (Fin.natAdd a i)).val⁻¹ (R i)) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := T.fieldT2
    letI := T.generalLinearLocallyCompactSpace n
    letI := T.leviT2Space K
    letI := T.leviLocallyCompactSpace K
    ∀ [TotallyDisconnectedSpace ((K).Levi E)] [MeasurableSpace ((K).Levi E)]
      [BorelSpace ((K).Levi E)]
      (μ : Measure ((K).Levi E)) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant],
    ∀ [IsModuleTopology F E] (σ : E ≃ₐ[F] E) (k : ℕ), k ≠ 0 → σ ^ k = 1 →
      ∀ (A : SmoothRep.{0, v, z} ℂ ((H).Levi E))
        (c : A.representation.Equiv (A.representation.comp (leviAut σ H).toMonoidHom))
        (e : ((I).obj A).representation.Equiv
          (((I).obj A).representation.comp (leviAut σ B).toMonoidHom)),
        (∀ (f : (I).obj A) (m : B.Levi E),
          eval _ _ (e f) (leviAut σ B m) = c (eval _ _ f m)) →
      let ρ := ((innerJacquetInductionFunctor T B Q S).obj A).ρ
      let P := fun i => T.normalizedRefinedInduced K (R i)
        (refinedIntersectionTransport E H K (w (Fin.natAdd a i)).val
          (L i) (R i) (hL i).2.1 (hR i).2.1 (T.normalizedRefinedJacquet H (L i) A.representation))
      ∀ (hρ : IsAdmissible ρ),
      ∃ (hP : ∀ i, IsAdmissible (P i)) (dP : ∀ _i : Fin b, Module.End ℂ _),
        twistedDistribution μ ρ hρ (refinedJacquetEntrywiseMap σ B S e.toIntertwiningMap) =
          ∑ i, twistedDistribution μ (P i) (hP i) (dP i) ∧
        ∀ i f m, eval _ _ (dP i f) (leviAut σ K m) =
          refinedJacquetEntrywiseMap σ H (L i) c.toIntertwiningMap (eval _ _ f m) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.fieldT2
  let := T.generalLinearLocallyCompactSpace n
  let := T.leviT2Space K
  let := T.leviLocallyCompactSpace K
  intro _ _ _ μ _ _ _ σ k hk hσ A c e he ρ P hρ
  let := T.leviNonarchimedean K
  let d := refinedJacquetEntrywiseMap σ B S e.toIntertwiningMap
  have hd := T.productLeviJacquetSupport_mem_entrywise B Q S s hcut σ
    (fun j => (w j).val) hw A c e he
  obtain ⟨hG, hsum⟩ := twistedDistribution_sum_graded μ (tail) A d hd hρ
  have hpiece (i : Fin b) := T.productLeviJacquetSupportGradedEnd_periodic B Q S s hcut w i
    hw (L i) (R i) (hL i) (hR i) σ k hk hσ A c e he hd
  choose eP heP using hpiece
  let hP : ∀ i, IsAdmissible (P i) := fun i =>
    isAdmissible_of_injective (eP i).symm.toIntertwiningMap (eP i).symm.injective (hG i)
  let dP := fun i => (eP i).toLinearEquiv.conj ((tail).gradedEnd A d hd i)
  have hconj (i : Fin b) (x : ((tail).graded i).obj A) :
      dP i (eP i x) = eP i ((tail).gradedEnd A d hd i x) := by
    change (eP i).toLinearEquiv.conj _ ((eP i).toLinearEquiv x) = _
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    rfl
  refine ⟨hP, dP, hsum.trans (Finset.sum_congr rfl ?_), ?_⟩
  · intro i _
    exact twistedDistribution_eq_of_equivariant μ _ (hG i) (P i) (hP i)
      ((tail).gradedEnd A d hd i) (dP i) (eP i).toLinearEquiv
      (fun g x => LinearMap.congr_fun ((eP i).isIntertwining' g) x)
      (fun x => (hconj i x).symm)
  · intro i f m
    obtain ⟨x, rfl⟩ := (eP i).surjective f
    exact (congrArg (fun y => eval _ _ y (leviAut σ K m)) (hconj i x)).trans (heP i x m)

omit s hcut w

/-- The geometric twisted trace expansion in positive rank, with the pieces
indexed by an enumeration of the coarse-block-preserving minimal representatives. -/
theorem exists_productLeviGeometricTwistedTrace (hn : 0 < n) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := T.fieldT2
    letI := T.leviT2Space K
    letI := T.leviLocallyCompactSpace K
    ∃ (b : ℕ) (w : Fin b ≃ BlockMinimalRepresentatives B Q S)
      (L : Fin b → BlockRefinement H) (R : Fin b → BlockRefinement K)
      (hL : ∀ i, IsIntersectionRefinement (F := E) H K (w i).val.val (L i))
      (hR : ∀ i, IsIntersectionRefinement (F := E) K H (w i).val.val⁻¹ (R i)),
      ∀ [TotallyDisconnectedSpace ((K).Levi E)] [MeasurableSpace ((K).Levi E)]
        [BorelSpace ((K).Levi E)]
        (μ : Measure ((K).Levi E)) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant],
      ∀ [IsModuleTopology F E] (σ : E ≃ₐ[F] E) (k : ℕ), k ≠ 0 → σ ^ k = 1 →
        ∀ (A : SmoothRep.{0, v, z} ℂ ((H).Levi E))
          (c : A.representation.Equiv (A.representation.comp (leviAut σ H).toMonoidHom))
          (e : ((I).obj A).representation.Equiv
            (((I).obj A).representation.comp (leviAut σ B).toMonoidHom)),
          (∀ (f : (I).obj A) (m : B.Levi E),
            eval _ _ (e f) (leviAut σ B m) = c (eval _ _ f m)) →
        let ρ := ((innerJacquetInductionFunctor T B Q S).obj A).ρ
        let P := fun i => T.normalizedRefinedInduced K (R i)
          (refinedIntersectionTransport E H K (w i).val.val
            (L i) (R i) (hL i).2.1 (hR i).2.1 (T.normalizedRefinedJacquet H (L i) A.representation))
        ∀ (hρ : IsAdmissible ρ),
        ∃ (hP : ∀ i, IsAdmissible (P i)) (dP : ∀ _i : Fin b, Module.End ℂ _),
          twistedDistribution μ ρ hρ (refinedJacquetEntrywiseMap σ B S e.toIntertwiningMap) =
            ∑ i, twistedDistribution μ (P i) (hP i) (dP i) ∧
          ∀ i f m, eval _ _ (dP i f) (leviAut σ K m) =
            refinedJacquetEntrywiseMap σ H (L i) c.toIntertwiningMap (eval _ _ f m) := by
  classical
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.fieldT2
  let := T.leviT2Space K
  let := T.leviLocallyCompactSpace K
  let := T.generalLinearNonarchimedean n
  let := T.generalLinearLocallyCompactSpace n
  let := T.generalLinearT2Space n
  let := T.generalLinearSigmaCompactSpace n
  have hBruhat := padicParabolicBruhat p D n hn H K
  let : Finite (DoubleCoset.Quotient
      ((H).parabolic E : Set (GeneralLinear n E))
      ((K).parabolic E : Set (GeneralLinear n E))) :=
    Finite.of_surjective _ hBruhat.surjective
  obtain ⟨_, ⟨s⟩⟩ := (closedSubgroupOrbitOrdering_of_finiteOrbitOrdering
    Langlands.Topology.finiteOrbitOrdering) (GeneralLinear n E)
      ((H).parabolic E) ((K).parabolic E)
      ((H).isClosed_parabolic E) ((K).isClosed_parabolic E) inferInstance
  obtain ⟨a, b, _, t, _, hcut⟩ := exists_productLeviSupportCut T B Q S s
  let o := minimalPermutationOrdering H K t hBruhat
  let e := o.1
  let u := o.2.val
  have hrep : ∀ i, u.representative i = permutation n E (e i).val := o.2.property
  have hcut' : u.initialOrbits ⟨a, by omega⟩ = (coarseParabolicLocus (F := D) B Q)ᶜ :=
    (minimalPermutationOrdering_initialOrbits H K t hBruhat ⟨a, by omega⟩).trans hcut
  have htail := blockWeyl_iff_tailIndex T B Q S e u hrep hcut'
  choose L hL using fun i : Fin b =>
    (padicStandardIntersectionsTheorem p D n hn H K (e (Fin.natAdd a i))).1
  choose R hR using fun i : Fin b =>
    (padicStandardIntersectionsTheorem p D n hn H K (e (Fin.natAdd a i))).2
  exact ⟨b, blockTailEquiv B Q S e htail, L, R, hL, hR,
    T.productLeviGeometricTwistedTrace B Q S u hcut' e hrep L R hL hR⟩

end Langlands.PadicField.TopologicalData
