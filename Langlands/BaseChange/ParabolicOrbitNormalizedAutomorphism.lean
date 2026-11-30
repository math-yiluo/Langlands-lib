import Langlands.BaseChange.ParabolicOrbitCompactAutomorphism

/-! # Entrywise transport through the normalized parabolic orbit comparison -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

namespace Langlands.BaseChange

open GeneralLinear Geometric

universe u v z z'

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E]
  (σ : E ≃ₐ[F] E) {n : ℕ} (B : BlockShape n) (S : BlockRefinement B)

/-- The entrywise automorphism stabilizes every block of the refined radical. -/
theorem leviAut_mem_refinedUnipotent_iff (m : B.Levi E) :
    leviAut σ B m ∈ refinedUnipotent E B S ↔ m ∈ refinedUnipotent E B S := by
  simp only [mem_refinedUnipotent, leviAut_apply]
  exact forall_congr' fun i =>
    TwistedVanDijk.entrywiseAut_mem_unipotentSubgroup_iff σ (S i) (m i)

variable {V : Type z} [AddCommGroup V] [Module ℂ V]
  {W : Type z'} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ (B.Levi E) V} {τ : Representation ℂ (B.Levi E) W}

/-- A source intertwiner into the entrywise pullback descends to the actual refined
Jacquet quotient, with both carriers expressed using the original actions. -/
def refinedJacquetEntrywiseMap
    (a : ρ.IntertwiningMap (τ.comp (leviAut σ B).toMonoidHom)) :
    RefinedJacquetModule B S ρ →ₗ[ℂ] RefinedJacquetModule B S τ := by
  let N := refinedUnipotent E B S
  refine Jacquet.lift ρ N ((refinedJacquetMk B S τ).comp a.toLinearMap) ?_
  intro g
  apply LinearMap.ext
  intro x
  let g' : N := ⟨leviAut σ B g, (leviAut_mem_refinedUnipotent_iff σ B S g).2 g.2⟩
  change refinedJacquetMk B S τ (a (ρ g x)) = refinedJacquetMk B S τ (a x)
  have h : a (ρ g x) = τ g' (a x) := LinearMap.congr_fun (a.isIntertwining' g.val) x
  rw [h]
  exact Jacquet.mk_apply_subgroup τ N g' (a x)

@[simp] theorem refinedJacquetEntrywiseMap_mk
    (a : ρ.IntertwiningMap (τ.comp (leviAut σ B).toMonoidHom)) (x : V) :
    refinedJacquetEntrywiseMap σ B S a (refinedJacquetMk B S ρ x) =
      refinedJacquetMk B S τ (a x) := rfl

end Langlands.BaseChange

namespace Langlands.PadicField.TopologicalData

open GeneralLinear Geometric Induction BaseChange

universe u v z z'

variable {F : Type u} [Field F] [TopologicalSpace F]
  {p : ℕ} [Fact p.Prime] {D : PadicField.{v} p} [Algebra F D.Carrier]
  (T : D.TopologicalData) {n : ℕ} (B C : BlockShape n)
  (w : MinimalRepresentatives B C) (S : BlockRefinement B) (R : BlockRefinement C)
  (hS : IsIntersectionRefinement (F := D.Carrier) B C w.val S)
  (hR : IsIntersectionRefinement (F := D.Carrier) C B w.val⁻¹ R)

local notation "E" => D.Carrier
local notation "H" => parabolicOrbitStabilizer E B C w.val
local notation "Q" => parabolicOrbitStagesQuotient E B C w.val
local notation "χ" => T.leviHalfModulus B
local notation "c" => parabolicOrbitCoefficient E B C w.val χ
local notation "d" => parabolicOrbitIntegratedCoefficient E B C w.val χ
local notation "δ" => Jacquet.inverseHalfCharacter (T.leviModulus C)
local notation "eI" => T.parabolicOrbitInductionTransportEquiv B C w S R hS hR

/-- The normalized coefficient identification carries the nested transport to
transport on the actual refined Jacquet quotient. -/
theorem parabolicOrbitNormalizedNestedCoefficientEquiv_entrywise
    {V : Type z} [AddCommGroup V] [Module ℂ V]
    {W : Type z'} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (B.Levi E) V} {τ : Representation ℂ (B.Levi E) W} :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := T.fieldT2
    letI := T.generalLinearLocallyCompactSpace n
    ∀ [IsModuleTopology F E] (σ : E ≃ₐ[F] E)
      (a : ρ.IntertwiningMap (τ.comp (leviAut σ B).toMonoidHom))
      (x : Representation.Coinvariants (parabolicOrbitNestedCoefficient E B C w.val χ ρ)),
      T.parabolicOrbitNormalizedNestedCoefficientEquiv B C w S R hS hR τ
          (parabolicOrbitNestedCoefficientTransport σ B C w.val χ
            (T.leviHalfModulus_entrywise B σ) a x) =
        refinedJacquetEntrywiseMap σ B S a
          (T.parabolicOrbitNormalizedNestedCoefficientEquiv B C w S R hS hR ρ x) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.fieldT2
  let := T.generalLinearLocallyCompactSpace n
  intro _ σ a x
  obtain ⟨y, rfl⟩ := Representation.Coinvariants.mk_surjective _ x
  rw [parabolicOrbitNestedCoefficientTransport_mk,
    T.parabolicOrbitNormalizedNestedCoefficientEquiv_mk B C w S R hS hR,
    T.parabolicOrbitNormalizedNestedCoefficientEquiv_mk B C w S R hS hR,
    refinedJacquetEntrywiseMap_mk]

/-- Transport of the normalized refined induced functions follows pointwise
from transport of the compact orbit functions. -/
theorem parabolicOrbitInductionTransportEquiv_eval_entrywise
    {V : Type z} [AddCommGroup V] [Module ℂ V]
    {W : Type z'} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (B.Levi E) V} {τ : Representation ℂ (B.Levi E) W} :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := T.fieldT2
    letI := T.generalLinearLocallyCompactSpace n
    ∀ [IsModuleTopology F E] (σ : E ≃ₐ[F] E)
      (a : ρ.IntertwiningMap (τ.comp (leviAut σ B).toMonoidHom))
      (f : CompactFunctions Q (d ρ)) (f' : CompactFunctions Q (d τ)) (m : C.Levi E),
      eval Q (d τ) f'.val (leviAut σ C m) =
        parabolicOrbitNestedCoefficientTransport σ B C w.val χ
          (T.leviHalfModulus_entrywise B σ) a (eval Q (d ρ) f.val m) →
      eval _ _ (eI τ f') (leviAut σ C m) =
        refinedJacquetEntrywiseMap σ B S a (eval _ _ (eI ρ f) m) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.fieldT2
  let := T.generalLinearLocallyCompactSpace n
  intro _ σ a f f' m hf
  have hleft := T.parabolicOrbitInductionTransportEquiv_eval.{v, z'} B C w S R hS hR τ f'
      (leviAut σ C m)
  have hright := T.parabolicOrbitInductionTransportEquiv_eval.{v, z} B C w S R hS hR ρ f m
  refine hleft.trans (Eq.trans ?_ (congrArg (refinedJacquetEntrywiseMap σ B S a) hright).symm)
  let modulus := T.leviModulus C
  let inverseSqrt (r : NNRealˣ) : ℂ := ((NNReal.sqrt (r : NNReal) : ℝ) : ℂ)⁻¹
  have hδ : (δ (leviAut σ C m) : ℂ) = (δ m : ℂ) :=
    (Jacquet.inverseHalfCharacter_apply modulus (leviAut σ C m)).trans
      ((congrArg inverseSqrt (T.leviModulus_entrywise C σ m)).trans
        (Jacquet.inverseHalfCharacter_apply modulus m).symm)
  let transport := parabolicOrbitNestedCoefficientTransport σ B C w.val χ
    (T.leviHalfModulus_entrywise B σ) a
  let x := eval Q (d ρ) f.val m
  have hscale : (δ (leviAut σ C m) : ℂ) • eval Q (d τ) f'.val (leviAut σ C m) =
      transport ((δ m : ℂ) • x) :=
    (congrArg₂ (· • ·) hδ hf).trans (map_smul transport (δ m : ℂ) x).symm
  have h := T.parabolicOrbitNormalizedNestedCoefficientEquiv_entrywise.{u, v, z, z'}
    B C w S R hS hR σ a ((δ m : ℂ) • x)
  exact (congrArg (T.parabolicOrbitNormalizedNestedCoefficientEquiv B C w S R hS hR τ)
    hscale).trans h

local notation "J" => Parabolic.leviCoinvariants C

/-- The normalized orbit comparison can be chosen to transport the source
intertwiner to the pointwise refined Jacquet map on refined induction. -/
theorem parabolicOrbitJacquetComparison_periodic :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := T.fieldT2
    letI := T.generalLinearLocallyCompactSpace n
    ∀ [IsModuleTopology F E] (σ : E ≃ₐ[F] E) (k : ℕ), k ≠ 0 → σ ^ k = 1 →
      ∃ e : ∀ A : SmoothRep.{0, v, z} ℂ (B.Levi E),
        (twist δ (J (compactInduced H (c A.representation)))).Equiv
          (T.normalizedRefinedInduced C R
            (refinedIntersectionTransport E B C w.val S R hS.2.1 hR.2.1
              (T.normalizedRefinedJacquet B S A.representation))),
        ∀ (A A' : SmoothRep.{0, v, z} ℂ (B.Levi E))
          (a : A.representation.IntertwiningMap
            (A'.representation.comp (leviAut σ B).toMonoidHom))
          (f : CompactFunctions H (c A.representation))
          (f' : CompactFunctions H (c A'.representation)),
          (∀ q : C.parabolic E,
            eval H _ f'.val (entrywiseParabolicAut σ C q) = a (eval H _ f.val q)) →
          ∀ m : C.Levi E,
            eval _ _ (e A' (Representation.Coinvariants.mk _ f')) (leviAut σ C m) =
              refinedJacquetEntrywiseMap σ B S a
                (eval _ _ (e A (Representation.Coinvariants.mk _ f)) m) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.fieldT2
  let := T.generalLinearLocallyCompactSpace n
  intro _ σ k hk hσ
  have hE := T.parabolicOrbitCompactComparison_periodic.{u, v, z} B C w.val σ k hk hσ
  obtain ⟨e, he⟩ := hE
  refine ⟨fun A => (twistEquiv δ (e A)).trans (eI A.representation), ?_⟩
  intro A A' a f f' hf m
  have h := he A A' a f f' hf m
  change eval _ _ (eI A'.representation (e A' (Representation.Coinvariants.mk _ f')))
      (leviAut σ C m) =
    refinedJacquetEntrywiseMap σ B S a
      (eval _ _ (eI A.representation (e A (Representation.Coinvariants.mk _ f))) m)
  exact T.parabolicOrbitInductionTransportEquiv_eval_entrywise B C w S R hS hR σ a
    (e A (Representation.Coinvariants.mk _ f)) (e A' (Representation.Coinvariants.mk _ f')) m h

end Langlands.PadicField.TopologicalData
