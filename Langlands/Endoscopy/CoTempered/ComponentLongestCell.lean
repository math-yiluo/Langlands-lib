import Langlands.Endoscopy.CoTempered.ComponentLeviCell
import Langlands.Endoscopy.CoTempered.ComponentLongest

/-! # Recognition of the longest orbit by its source Levi projection -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
namespace Langlands.Endoscopy.CoTempered.ComponentEuler
open Langlands.Aubert.Twisted Langlands.Aubert.General Induction Geometric Support
universe g g' i i' r v

variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {H : Subgroup G} {D : IndexTwo H}
    {G' : Type g'} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
    {L : Subgroup G'} [LocallyCompactSpace L] [NonarchimedeanGroup L] {D' : IndexTwo L}
    (I : InductionChart D D') (S : I.Splitting)
    {ι' : Type i'} [Fintype ι'] [LinearOrder ι'] (C' : IndexTwo.TerminalData D' ι')
    (A : SmoothRep.{0,g',max g' v} ℂ G') {d : ℕ} (E : ExactTerminal C' A d)
    {t : Finset ι'} (ht : t.map C'.action.a.toEmbedding = t)

local notation "A₀" => SmoothRep.restrictSubgroup L A
local notation "ρ" => Langlands.SmoothRep.representation A₀
local notation "q" => Jacquet.Localization.mk ρ (C'.U t) 1
local notation "ξ" => Complex.coefficientRepresentation C'.P C'.M C'.U C'.dec C'.closed A₀ t
local notation "R" => I.refinement (C'.P t)
local notation "τ" => I.directCoefficient (C'.P t) ξ
local notation "T" => valueMap C'.action A₀ A₀ (A.representation D'.ε) (C'.component A) ht

namespace InductionChart

/-- Projection of a point of the refined parabolic into the original Levi. -/
abbrev refinedPoint (P : Subgroup L) : I.refinement P →* L :=
  I.p.comp (Subgroup.inclusion (I.refinement_le P))

omit [IsTopologicalGroup G] [IsTopologicalGroup G'] [Fintype ι'] in
/-- The two half-moduli in the terminal term cancel. Only the induction
character of the outer chart remains on the Jacquet classes. -/
theorem directCoefficient_class (x : R) (v : A₀) :
    (τ) x (q v) = (I.χ (I.refinedPoint (C'.P t) x) : ℂ) •
      q (ρ (I.refinedPoint (C'.P t) x) v) := by
  let z := splitStagesProjection (I.refinement_le (C'.P t)) I.p (I.mem_refinement (C'.P t)) x
  have hc : ξ = Aubert.SubgroupTransition.inducing (C'.P t) (C'.U t)
      (C'.dec t).le_normalizer ρ :=
    inducingRepresentation_jacquet_eq (C'.dec t) (C'.closed t) (C'.unimod t) A₀
  change (I.χ z.val : ℂ) • (ξ) z (q v) = _
  rw [hc]
  rfl

theorem presented_longestPiece [NonarchimedeanGroup H] : Presented D (R) (τ) (T) (I.longestPiece S C' A E ht) :=
  ⟨Representation.Equiv.refl _, I.longestPiece_eval S C' A E ht⟩

end InductionChart

namespace Support.StableCell

private theorem same_class {K : Type g'} [Group K] {V : Type v} [AddCommGroup V]
    [Module ℂ V] (π : Representation ℂ K V) (U : Subgroup K) (a b : K)
    (h : a * b⁻¹ ∈ U) (v : V) :
    Jacquet.Localization.mk π U 1 (π a v) = Jacquet.Localization.mk π U 1 (π b v) := by
  have h' := Jacquet.Localization.mk_apply_subgroup π U 1 ⟨a * b⁻¹, h⟩ (π b v)
  simpa only [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right,
    MonoidHom.one_apply, Units.val_one, one_smul] using h'

variable [LocallyCompactSpace H] [NonarchimedeanGroup H] [T2Space H]
    {ι : Type i} [LinearOrder ι] {C : IndexTwo.TerminalData D ι} {s : Finset ι}
    {Q : Subgroup H} {w : H} (c : StableCell C s Q w)
    (σ : Induction.SmoothRep.{0,g,r} ℂ Q) (B : Module.End ℂ σ.obj)
    (hB : ∀ (x : Q) (v : σ.obj), B (σ.obj.ρ ⟨C.action.θ x.val, (c.hQ _).mpr x.property⟩ v) =
      σ.obj.ρ x (B v))
    (p : Q →* L) (χ : L →* ℂˣ)
    (e : σ.obj.ρ.Equiv ((twist χ (SmoothRep.restrictSubgroup L A).representation).comp p))

/-- Equality with the actual longest piece follows from subgroup, character
and original coefficient data, without a comparison of induced operators. -/
theorem presented_longest
    (hR : (R) ≤ C.P s)
    (hJ : ∀ x : C.P s, x.val ∈ (R) ↔ (C.dec s).projection x ∈ orbitStabilizer Q (C.M s) w)
    (hr : (c.radicalMap p).range = C'.U t) (hχ : C'.U t ≤ χ.ker)
    (hp : ∀ x, I.refinedPoint (C'.P t) x * (p (sourcePoint hR hJ x))⁻¹ ∈ C'.U t)
    (hm : ∀ x, I.χ (I.refinedPoint (C'.P t) x) = c.ratio hR hJ x * χ (p (sourcePoint hR hJ x)))
    (hy : ∀ v, e (B (σ.obj.ρ c.y v)) = A.representation D'.ε (e v)) :
    Presented D (R) (c.refined σ hR hJ) (c.operator σ B hB) (I.longestPiece S C' A E ht) := by
  refine c.presented_of_source σ p χ ρ e (C'.U t) hr hχ hR hJ B hB
    (I.presented_longestPiece S C' A E ht) ?_ ?_
  · intro x v
    rw [I.directCoefficient_class C' A x v, hm x, same_class ρ (C'.U t) _ _ (hp x) v]
  · intro v
    rw [hy]
    rfl

end Support.StableCell
end Langlands.Endoscopy.CoTempered.ComponentEuler
