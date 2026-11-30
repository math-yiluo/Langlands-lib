import Langlands.BaseChange.RelativeGeometricPieceTrace
import Langlands.BaseChange.TwistedLeviInductionStages
import Langlands.Representation.Geometric.NestedLeviCompatibilityProof
import Langlands.Representation.Twist.AlgebraProof

/-! # Relative induction in stages and the half modulus -/

noncomputable section

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

open GeneralLinear Geometric HarmonicAnalysis Induction MeasureTheory
open NestedInductionProof (leviCast leviModulus_cast leviModulus_flatten)

universe u v z z'

section Modulus

variable {p : ℕ} [Fact p.Prime] {D : PadicField.{v} p} (T : D.TopologicalData)
  {n : ℕ} (B : BlockShape n) (S : BlockRefinement B) (R : BlockRefinement (B.flatten S))

local notation "E" => D.Carrier
local notation "K" => B.flatten S
set_option quotPrecheck false in
local notation "C" => (B.flatten S).flatten R
local notation "U" => B.composeRefinement S R
local notation "e" => leviCast E (B.flatten_composeRefinement S R)

private theorem leviCast_eq_transport {X Y : BlockShape n} (h : X = Y) (m : X.Levi E) :
    leviCast E h m = h ▸ m := by
  subst Y
  rfl

/-- Under flattening in stages, the half modulus of the composite refinement is
the restricted outer half modulus times the inner one. -/
theorem relativeLeviHalfModulus_stages (hC : (C).parabolic E ≤ (K).parabolic E) :
    (relativeLeviHalfModulus T B U).comp (e).toMonoidHom =
      relativeCharacterRestriction hC (relativeLeviHalfModulus T B S) *
        relativeLeviHalfModulus T K R := by
  apply MonoidHom.ext
  intro m
  let r := flattenedLeviEquiv E K R m
  let s := flattenedLeviEquiv E B S r.val
  let t := flattenedLeviEquiv E B U (e m)
  have hval : t.val = s.val := by
    change (flattenedLeviEquiv E B U (e m)).val = _
    rw [leviCast_eq_transport]
    exact nestedLeviCompatibility.{0, v}.2 E n B S R U _ m
  have hmod : T.refinedLeviModulus B U t =
      T.refinedLeviModulus B S s * T.refinedLeviModulus K R r := by
    have ht := leviModulus_flatten T B U t
    have hs : T.leviModulus B s.val * T.refinedLeviModulus B S s = T.leviModulus K r.val := by
      simpa only [s, MulEquiv.symm_apply_apply] using leviModulus_flatten T B S s
    have hr : T.leviModulus K r.val * T.refinedLeviModulus K R r = T.leviModulus C m := by
      simpa only [r, MulEquiv.symm_apply_apply] using leviModulus_flatten T K R r
    change _ = T.leviModulus (B.flatten U) ((flattenedLeviEquiv E B U).symm
      (flattenedLeviEquiv E B U (e m))) at ht
    rw [MulEquiv.symm_apply_apply, leviModulus_cast, ← hr, ← hs, mul_assoc, hval] at ht
    exact mul_left_cancel ht
  change (T.refinedLeviHalfModulus B U t) =
    (T.refinedLeviHalfModulus B S
      (flattenedLeviEquiv E B S ((relLeviSection hC m).val))) *
      (T.refinedLeviHalfModulus K R r)
  rw [relLeviSection_val_flatten E K R]
  change (T.refinedLeviHalfModulus B U t) =
    (T.refinedLeviHalfModulus B S s) * (T.refinedLeviHalfModulus K R r)
  simp only [PadicField.TopologicalData.refinedLeviHalfModulus, MonoidHom.comp_apply,
    Jacquet.complexCharacter, Jacquet.positiveHalfCharacter, hmod, map_mul]

end Modulus

section Coefficient

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E]
  (σ : E ≃ₐ[F] E) {n : ℕ} {C D : BlockShape n}
  {V : Type z} [AddCommGroup V] [Module ℂ V]

/-- Pullback of a σ-intertwiner along a homomorphism commuting with the entrywise action. -/
def compLeviSigmaEquiv (f : D.Levi E →* C.Levi E)
    (hf : ∀ m, f (leviAut σ D m) = leviAut σ C (f m))
    {ρ : Representation ℂ (C.Levi E) V}
    (a : ρ.Equiv (ρ.comp (leviAut σ C).toMonoidHom)) :
    Representation.Equiv (ρ.comp f) ((ρ.comp f).comp (leviAut σ D).toMonoidHom) :=
  Representation.Equiv.mk a.toLinearEquiv (fun m => by
    change a.toLinearMap.comp (ρ (f m)) = (ρ (f (leviAut σ D m))).comp a.toLinearMap
    rw [hf]
    exact a.isIntertwining' (f m))

@[simp]
theorem compLeviSigmaEquiv_apply (f : D.Levi E →* C.Levi E)
    (hf : ∀ m, f (leviAut σ D m) = leviAut σ C (f m))
    {ρ : Representation ℂ (C.Levi E) V}
    (a : ρ.Equiv (ρ.comp (leviAut σ C).toMonoidHom)) (x : V) :
    compLeviSigmaEquiv σ f hf a x = a x := rfl

/-- Changing the shape by equality commutes with the entrywise action. -/
theorem leviCast_symm_leviAut (h : C = D) (m : D.Levi E) :
    (leviCast E h).symm (leviAut σ D m) = leviAut σ C ((leviCast E h).symm m) := by
  subst D
  rfl

end Coefficient

section Trace

variable {F : Type u} [Field F] [TopologicalSpace F]
  {E : Type v} [Field E] [TopologicalSpace E] [IsTopologicalRing E]
  [Algebra F E] [IsModuleTopology F E] {n : ℕ} {B C D : BlockShape n}
  [MeasurableSpace (B.Levi E)] [BorelSpace (B.Levi E)] [T2Space (B.Levi E)]
  [LocallyCompactSpace (B.Levi E)] [TotallyDisconnectedSpace (B.Levi E)]
  (μ : Measure (B.Levi E)) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
  (σ : E ≃ₐ[F] E) {V : Type z} [AddCommGroup V] [Module ℂ V]

local notation "Ind[" B "," C "]" Ξ =>
  smoothInduced (relParabolic E B C) (MonoidHom.comp Ξ (relProjection E B C))

/-- Two relative inductions have the same twisted distribution as direct
relative induction, with the coefficient operator kept in the comparison. -/
theorem twistedDistribution_relInductionStages (hCB : C.parabolic E ≤ B.parabolic E)
    (hDC : D.parabolic E ≤ C.parabolic E)
    (Ξ : Representation ℂ (D.Levi E) V) (a : Ξ.Equiv (Ξ.comp (leviAut σ D).toMonoidHom))
    (hI : IsAdmissible (Ind[B,C] (Ind[C,D] Ξ))) :
    ∃ hJ : IsAdmissible (Ind[B,D] Ξ),
      twistedDistribution μ _ hI (relInducedSigmaIntertwiner σ B C _
        (relInducedSigmaIntertwiner σ C D Ξ a)).toLinearMap =
      twistedDistribution μ _ hJ (relInducedSigmaIntertwiner σ B D Ξ a).toLinearMap := by
  let e := relInductionStagesEquiv hCB hDC Ξ
  let hJ := isAdmissible_of_equiv e hI
  exact ⟨hJ, twistedDistribution_eq_of_equivariant μ _ hI _ hJ _ _ e.toLinearEquiv
    (e.toIntertwiningMap.isIntertwining _ _) (relInductionStagesEquiv_twist σ hCB hDC Ξ a)⟩

variable {W : Type z'} [AddCommGroup W] [Module ℂ W]

/-- Changing the coefficient by an equivalence and transporting along a shape
equality preserve the relative induced trace when the coefficient operators commute. -/
theorem twistedDistribution_relInduced_congr (h : C = D)
    (Ξ : Representation ℂ (C.Levi E) V) (Ψ : Representation ℂ (D.Levi E) W)
    (a : Ξ.Equiv (Ξ.comp (leviAut σ C).toMonoidHom))
    (b : Ψ.Equiv (Ψ.comp (leviAut σ D).toMonoidHom))
    (e : Ξ.Equiv (Ψ.comp (leviCast E h).toMonoidHom)) (he : ∀ x, e (a x) = b (e x))
    (hI : IsAdmissible (Ind[B,C] Ξ)) :
    ∃ hJ : IsAdmissible (Ind[B,D] Ψ),
      twistedDistribution μ _ hI (relInducedSigmaIntertwiner σ B C Ξ a).toLinearMap =
        twistedDistribution μ _ hJ (relInducedSigmaIntertwiner σ B D Ψ b).toLinearMap := by
  subst D
  let eP : Representation.Equiv (Ξ.comp (relProjection E B C)) (Ψ.comp (relProjection E B C)) :=
    Representation.Equiv.mk e.toLinearEquiv (fun q => e.isIntertwining' (relProjection E B C q))
  let eI := smoothInducedEquiv (relParabolic E B C) eP
  let hJ := isAdmissible_of_equiv eI hI
  refine ⟨hJ, twistedDistribution_eq_of_equivariant μ _ hI _ hJ _ _ eI.toLinearEquiv
    (eI.toIntertwiningMap.isIntertwining _ _) ?_⟩
  intro f
  apply Subtype.ext
  apply Subtype.ext
  funext m
  change eval _ _ (eI (relInducedSigmaIntertwiner σ B C Ξ a f)) m =
    eval _ _ (relInducedSigmaIntertwiner σ B C Ψ b (eI f)) m
  change eval _ _ (smoothInducedEquiv _ eP (relInducedSigmaIntertwiner σ B C Ξ a f)) m =
    eval _ _ (relInducedSigmaIntertwiner σ B C Ψ b (smoothInducedEquiv _ eP f)) m
  rw [smoothInducedEquiv_eval, eval_relInducedSigmaIntertwiner,
    eval_relInducedSigmaIntertwiner, smoothInducedEquiv_eval]
  exact he _

end Trace

section Normalized

variable {F : Type u} [Field F] [TopologicalSpace F]
  {p : ℕ} [Fact p.Prime] {D : PadicField.{v} p} [Algebra F D.Carrier]
  (T : D.TopologicalData) {n : ℕ} (B : BlockShape n) (S : BlockRefinement B)
  (R : BlockRefinement (B.flatten S)) {V : Type z} [AddCommGroup V] [Module ℂ V]

local notation "E" => D.Carrier
local notation "K" => B.flatten S
set_option quotPrecheck false in
local notation "C" => (B.flatten S).flatten R
local notation "U" => B.composeRefinement S R
local notation "C'" => B.flatten U
local notation "e" => leviCast E (B.flatten_composeRefinement S R)
local notation "χS" => relativeLeviHalfModulus T B S
local notation "χR" => relativeLeviHalfModulus T K R
local notation "χU" => relativeLeviHalfModulus T B U
local notation "Ind[" X "," Y "]" ρ =>
  smoothInduced (relParabolic E X Y) (MonoidHom.comp ρ (relProjection E X Y))

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 4200000 in
/-- A staged relative induction of the two half-modulus twists has the
twisted trace of direct relative induction of the composite half-modulus twist. -/
theorem twistedDistribution_relInductionStages_halfModulus
    (hS : (K).parabolic E ≤ B.parabolic E) (hR : (C).parabolic E ≤ (K).parabolic E) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := T.leviTopologicalGroup B
    letI := T.leviT2Space B
    letI := T.leviLocallyCompactSpace B
    ∀ [TotallyDisconnectedSpace (B.Levi E)] [MeasurableSpace (B.Levi E)] [BorelSpace (B.Levi E)]
      (μ : Measure (B.Levi E)) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
      [IsModuleTopology F E] (σ : E ≃ₐ[F] E)
      (ω : Representation ℂ ((C).Levi E) V)
      (a : ω.Equiv (ω.comp (leviAut σ C).toMonoidHom)),
      let η := relativeCharacterRestriction hR χS
      let ξ := twist η (twist χR ω)
      let ψ := twist χU (ω.comp (e).symm.toMonoidHom)
      ∀ (hησ : ∀ m, η (leviAut σ C m) = η m)
        (hI : IsAdmissible (Ind[B,K] (Ind[K,C] ξ))),
        let b := twistTwistedIntertwiner (leviAut σ C) η hησ
          (twistTwistedIntertwiner (leviAut σ C) χR
            (relativeLeviHalfModulus_entrywise T K R σ) a)
        let c := twistTwistedIntertwiner (leviAut σ C') χU
          (relativeLeviHalfModulus_entrywise T B U σ)
          (compLeviSigmaEquiv σ (e).symm.toMonoidHom
            (leviCast_symm_leviAut σ (B.flatten_composeRefinement S R)) a)
        ∃ hJ : IsAdmissible (Ind[B,C'] ψ),
          twistedDistribution μ _ hI (relInducedSigmaIntertwiner σ B K _
            (relInducedSigmaIntertwiner σ K C ξ b)).toLinearMap =
            twistedDistribution μ _ hJ (relInducedSigmaIntertwiner σ B C' ψ c).toLinearMap := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.leviTopologicalGroup B
  let := T.leviT2Space B
  let := T.leviLocallyCompactSpace B
  intro _ _ _ μ _ _ _ σ ω a η ξ ψ hησ hI b c
  obtain ⟨hC, hcomp⟩ := twistedDistribution_relInductionStages μ σ hS hR ξ b hI
  have hξ : ξ = ψ.comp (e).toMonoidHom := by
    change twist (relativeCharacterRestriction hR χS) (twist χR ω) =
      (twist χU (ω.comp (e).symm.toMonoidHom)).comp (e).toMonoidHom
    rw [twist_twist, twist_comp, relativeLeviHalfModulus_stages T B S R hR]
    congr 1
    ext m x
    change ω m x = ω ((e).symm (e m)) x
    rw [MulEquiv.symm_apply_apply]
  let d : ξ.Equiv (ψ.comp (e).toMonoidHom) :=
    Representation.Equiv.mk (LinearEquiv.refl ℂ V) (fun m => by rw [← hξ]; rfl)
  obtain ⟨hJ, hcast⟩ := twistedDistribution_relInduced_congr μ σ
    (B.flatten_composeRefinement S R) ξ ψ b c d (fun _ => rfl) hC
  exact ⟨hJ, hcomp.trans hcast⟩

end Normalized

end Langlands.BaseChange.TwistedLeviPaleyWiener
