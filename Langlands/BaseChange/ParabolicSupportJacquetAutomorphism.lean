import Langlands.BaseChange.ParabolicOrbitNormalizedAutomorphism
import Langlands.Representation.Geometric.ParabolicSupportOrbitEvaluation

/-! # Entrywise covariance on the actual parabolic Jacquet support grade -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

namespace Langlands.PadicField.TopologicalData

open GeneralLinear Geometric Induction BaseChange

universe u v z

variable {F : Type u} [Field F] [TopologicalSpace F]
  {p : ℕ} [Fact p.Prime] {D : PadicField.{v} p} [Algebra F D.Carrier]
  (T : D.TopologicalData) {n : ℕ} (B C : BlockShape n)
  (w : MinimalRepresentatives B C) (S : BlockRefinement B) (R : BlockRefinement C)
  (hS : IsIntersectionRefinement (F := D.Carrier) B C w.val S)
  (hR : IsIntersectionRefinement (F := D.Carrier) C B w.val⁻¹ R)
  {l : ℕ} (s : letI := T.topology
    OrderedDoubleCosets (B.parabolic D.Carrier) (C.parabolic D.Carrier) l)
  (i : Fin l)

local notation "E" => D.Carrier
local notation "P" => B.parabolic E
local notation "χ" => T.leviHalfCharacter B
local notation "W" => permutation n E w.val

/-- The actual Jacquet support grade has a comparison with normalized refined
induction that carries entrywise covariance of upper support representatives
to entrywise covariance of the induced functions on the target Levi. -/
theorem parabolicJacquetSupportComparison_periodic
    (hw : letI := T.topology; s.representative i = W) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := T.fieldT2
    letI := T.generalLinearLocallyCompactSpace n
    let t := parabolicInductionSupportFiltration.{v, z} T B C s
    let tJ := parabolicJacquetSupportFiltration.{v, z} T B C s
    ∀ [IsModuleTopology F E] (σ : E ≃ₐ[F] E) (k : ℕ), k ≠ 0 → σ ^ k = 1 →
      ∃ e : ∀ A : SmoothRep.{0, v, z} ℂ (B.Levi E),
        ((tJ.graded i).obj A).ρ.Equiv
          (T.normalizedRefinedInduced C R
            (refinedIntersectionTransport E B C w.val S R hS.2.1 hR.2.1
              (T.normalizedRefinedJacquet B S A.representation))),
        ∀ (A A' : SmoothRep.{0, v, z} ℂ (B.Levi E))
          (a : A.representation.IntertwiningMap
            (A'.representation.comp (leviAut σ B).toMonoidHom))
          (f : (t.step i.succ).representation A)
          (f' : (t.step i.succ).representation A'),
          (∀ g : GeneralLinear n E,
            eval P (B.inducingRepresentation χ A'.representation) f'.val (entrywiseAut σ n g) =
              a (eval P (B.inducingRepresentation χ A.representation) f.val g)) →
          ∀ m : C.Levi E,
            eval _ _ (e A' (parabolicJacquetSupportClass T B C s i A' f')) (leviAut σ C m) =
              refinedJacquetEntrywiseMap σ B S a
                (eval _ _ (e A (parabolicJacquetSupportClass T B C s i A f)) m) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.fieldT2
  let := T.generalLinearLocallyCompactSpace n
  intro t tJ _ σ k hk hσ
  obtain ⟨e, he⟩ := T.parabolicOrbitJacquetComparison_periodic.{u, v, z}
    B C w S R hS hR σ k hk hσ
  let eJ := parabolicJacquetSupportOrbitIso.{v, z} T B C s i W hw
  refine ⟨fun A => (Representation.equivOfIso (eJ.app A)).trans (e A), ?_⟩
  intro A A' a f f' hf m
  obtain ⟨g, hg, hg_eval⟩ :=
    parabolicJacquetSupportOrbitIso_on_support.{v, z} T B C s i W hw A f
  obtain ⟨g', hg', hg'_eval⟩ :=
    parabolicJacquetSupportOrbitIso_on_support.{v, z} T B C s i W hw A' f'
  have htransport : ∀ q : C.parabolic E,
      eval _ _ g'.val (entrywiseParabolicAut σ C q) = a (eval _ _ g.val q) := by
    intro q
    rw [hg'_eval, hg_eval]
    change eval P _ f'.val (W⁻¹ * entrywiseAut σ n q.val) =
      a (eval P _ f.val (W⁻¹ * q.val))
    simpa only [map_mul, map_inv, entrywiseAut_permutation] using hf (W⁻¹ * q.val)
  have hleft := congrArg (fun x => eval _ _ (e A' x) (leviAut σ C m)) hg'
  have hright := congrArg
    (fun x => refinedJacquetEntrywiseMap σ B S a (eval _ _ (e A x) m)) hg
  have h := he A A' a g g' htransport m
  exact hleft.trans (h.trans hright.symm)

end Langlands.PadicField.TopologicalData
