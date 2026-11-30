import Langlands.BaseChange.ParabolicOrbitAutomorphism
import Langlands.BaseChange.TwistedVanDijk.Measures
import Langlands.LocalField.PadicBridge
import Langlands.Representation.Geometric.ParabolicOrbitCompactComparison
import Langlands.Representation.Induction.SplitStagesCoefficientTransport

/-! # Entrywise covariance of the compact parabolic orbit comparison -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 350000

namespace Langlands.BaseChange

open GeneralLinear Geometric Induction

universe u v z z'

section Coefficients

variable {F : Type u} [Field F] [TopologicalSpace F]
  {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [IsModuleTopology F E]
  (σ : E ≃ₐ[F] E) {n : ℕ} (B C : BlockShape n) (w : Equiv.Perm (Fin n))

local notation "P" => parabolicOrbitStages E B C w
local notation "H" => parabolicOrbitStabilizer E B C w
local notation "I" => parabolicOrbitNestedIntersection E B C w
local notation "hker" => parabolicOrbitStages_kernel_le E B C w
local notation "hHP" => parabolicOrbitStabilizer_le_stages E B C w
local notation "α" => entrywiseParabolicAut σ C
local notation "αL" => TwistedVanDijk.leviContinuousAut σ C
local notation "hPα" => parabolicOrbitStages_mem_entrywiseParabolicAut_iff σ B C w
local notation "hHα" => parabolicOrbitStabilizer_mem_entrywiseParabolicAut_iff σ B C w
local notation "hrα" => leviProjection_entrywiseParabolicAut σ C

variable {V : Type z} [AddCommGroup V] [Module ℂ V]
  {W : Type z'} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ (B.Levi E) V} {τ : Representation ℂ (B.Levi E) W}

/-- Transport on the coefficient classes of the actual stabilizer intersection. -/
def parabolicOrbitNestedCoefficientTransport (χ : B.Levi E →* ℂˣ)
    (hχ : ∀ m, χ (leviAut σ B m) = χ m)
    (A : ρ.IntertwiningMap (τ.comp (leviAut σ B).toMonoidHom)) :
    Representation.Coinvariants (parabolicOrbitNestedCoefficient E B C w χ ρ) →ₗ[ℂ]
      Representation.Coinvariants (parabolicOrbitNestedCoefficient E B C w χ τ) :=
  transportCoefficientCoinvariants I
    (splitStagesKernelAutomorphism (C.leviProjection E) (C.leviInParabolic E)
      (C.leviProjection_section E) P hker α αL hPα hrα)
    (splitStagesKernelAutomorphism_mem_iff (C.leviProjection E) (C.leviInParabolic E)
      (C.leviProjection_section E) P H hker α αL hPα hHα hrα)
    (splitStagesKernelCoefficientIntertwiner (C.leviProjection E) (C.leviInParabolic E)
      (C.leviProjection_section E) P H hker hHP α αL hPα hHα hrα
      (parabolicOrbitCoefficientIntertwiner σ B C w χ hχ A))

@[simp]
theorem parabolicOrbitNestedCoefficientTransport_mk (χ : B.Levi E →* ℂˣ)
    (hχ : ∀ m, χ (leviAut σ B m) = χ m)
    (A : ρ.IntertwiningMap (τ.comp (leviAut σ B).toMonoidHom)) (v : V) :
    parabolicOrbitNestedCoefficientTransport σ B C w χ hχ A
      (Representation.Coinvariants.mk (parabolicOrbitNestedCoefficient E B C w χ ρ) v) =
        Representation.Coinvariants.mk (parabolicOrbitNestedCoefficient E B C w χ τ) (A v) :=
  rfl

end Coefficients

end Langlands.BaseChange

namespace Langlands.PadicField.TopologicalData

open GeneralLinear Geometric Induction BaseChange MeasureTheory MeasureTheory.Measure

universe u v z

variable {F : Type u} [Field F] [TopologicalSpace F]
  {p : ℕ} [Fact p.Prime] {D : PadicField.{v} p} [Algebra F D.Carrier]
  (T : D.TopologicalData) {n : ℕ} (B C : BlockShape n) (w : Equiv.Perm (Fin n))

/-- The supplied p-adic Levi modulus is invariant under the entrywise action. -/
theorem leviModulus_entrywise :
    letI := T.topology
    ∀ [IsModuleTopology F D.Carrier] (σ : D.Carrier ≃ₐ[F] D.Carrier) (m : B.Levi D.Carrier),
      T.leviModulus B (leviAut σ B m) = T.leviModulus B m := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro _ σ m
  change (LocalFieldData.ofInstances D.Carrier).leviModulus B (leviAut σ B m) =
    (LocalFieldData.ofInstances D.Carrier).leviModulus B m
  exact leviModulus_leviAut σ B m

/-- The positive half modulus is invariant for the same action. -/
theorem leviHalfModulus_entrywise :
    letI := T.topology
    ∀ [IsModuleTopology F D.Carrier] (σ : D.Carrier ≃ₐ[F] D.Carrier) (m : B.Levi D.Carrier),
      T.leviHalfModulus B (leviAut σ B m) = T.leviHalfModulus B m := by
  let := T.topology
  intro _ σ m
  apply Units.ext
  rw [T.leviHalfModulus_apply, T.leviHalfModulus_apply, T.leviModulus_entrywise B σ]

local notation "E" => D.Carrier
local notation "H" => parabolicOrbitStabilizer E B C w
local notation "Q" => parabolicOrbitStagesQuotient E B C w
local notation "χ" => T.leviHalfModulus B
local notation "c" => parabolicOrbitCoefficient E B C w χ
local notation "d" => parabolicOrbitIntegratedCoefficient E B C w χ

/-- The compact orbit equivalences can be chosen to commute with simultaneous
entrywise transport of the parabolic argument and the source coefficient. -/
theorem parabolicOrbitCompactComparison_periodic :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := T.fieldT2
    letI := T.generalLinearLocallyCompactSpace n
    ∀ [IsModuleTopology F E] (σ : E ≃ₐ[F] E) (k : ℕ), k ≠ 0 → σ ^ k = 1 →
      ∃ e : ∀ A : SmoothRep.{0, v, z} ℂ (B.Levi E),
        (Parabolic.leviCoinvariants C (compactInduced H (c A.representation))).Equiv
          (compactInduced Q (d A.representation)),
        ∀ (A A' : SmoothRep.{0, v, z} ℂ (B.Levi E))
          (a : A.representation.IntertwiningMap
            (A'.representation.comp (leviAut σ B).toMonoidHom))
          (f : CompactFunctions H (c A.representation))
          (f' : CompactFunctions H (c A'.representation)),
          (∀ q : C.parabolic E,
            eval H _ f'.val (entrywiseParabolicAut σ C q) = a (eval H _ f.val q)) →
          ∀ m : C.Levi E,
            eval Q _ (e A' (Representation.Coinvariants.mk _ f')).val (leviAut σ C m) =
              parabolicOrbitNestedCoefficientTransport σ B C w χ
                (T.leviHalfModulus_entrywise B σ) a
                (eval Q _ (e A (Representation.Coinvariants.mk _ f)).val m) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.fieldT2
  let := T.generalLinearLocallyCompactSpace n
  let := T.parabolicLocallyCompactSpace C
  intro _ σ k hk hσ
  let N := (parabolicOrbitStagesRetraction E B C w).ker
  let I := parabolicOrbitNestedIntersection E B C w
  let : MeasurableSpace N := borel N
  let : BorelSpace N := ⟨rfl⟩
  let : MeasurableSpace I := borel I
  let : BorelSpace I := ⟨rfl⟩
  let : MeasurableSpace (QuotientIntegration.LeftQuotient I) := borel _
  let : BorelSpace (QuotientIntegration.LeftQuotient I) := ⟨rfl⟩
  let := T.unipotentRadicalLocallyCompactSpace C
  let : LocallyCompactSpace N :=
    (parabolicOrbitNestedRadicalEquiv E B C w).toHomeomorph.isClosedEmbedding.locallyCompactSpace
  have hm := T.parabolicOrbitNested_measureExists B C w
  dsimp only at hm
  obtain ⟨μN, μI, hμN, hμNr, hμNri, hμI, hμIr, hμIri, ν, hν, hc⟩ := hm
  let := hμN
  let := hμNr
  let := hμNri
  let := hμI
  let := hμIr
  let := hμIri
  let := hν
  have hsmooth (A : SmoothRep.{0, v, z} ℂ (B.Levi E)) : IsSmooth (c A.representation) :=
    isSmooth_comp (parabolicOrbitToSourceLevi E B C w)
      (continuous_parabolicOrbitToSourceLevi E B C w)
      ((isSmooth_twist_iff χ A.representation (T.isOpen_ker_leviHalfModulus B)).mpr A.isSmooth)
  have hN : IsClosed ((C.leviProjection E).ker : Set (C.parabolic E)) :=
    isClosed_singleton.preimage (C.leviProjectionContinuous E).continuous
  let r := C.leviProjection E
  let s := C.leviInParabolic E
  let hrs := C.leviProjection_section E
  let P := parabolicOrbitStages E B C w
  let hker := parabolicOrbitStages_kernel_le E B C w
  let hHP := parabolicOrbitStabilizer_le_stages E B C w
  let hr := (C.leviProjectionContinuous E).continuous
  let hs := (C.leviInParabolicContinuous E).continuous
  let hP := isClosed_parabolicOrbitStages E B C w
  let hH := isClosed_parabolicOrbitStabilizer E B C w
  let hsH := parabolicOrbitStages_section_mem E B C w
  let hKernelBasis := T.parabolicOrbitNestedKernel_compactOpenBasis B C w
  let hBasis := T.parabolicOrbitParabolic_compactOpenBasis C
  let α := entrywiseParabolicAut σ C
  let αL := TwistedVanDijk.leviContinuousAut σ C
  let hPα := parabolicOrbitStages_mem_entrywiseParabolicAut_iff σ B C w
  let hHα := parabolicOrbitStabilizer_mem_entrywiseParabolicAut_iff σ B C w
  have hrα (q : C.parabolic E) : r (α q) = αL (r q) :=
    leviProjection_entrywiseParabolicAut σ C q
  have hsα (m : C.Levi E) : s (αL m) = α (s m) :=
    leviInParabolic_leviAut σ C m
  let αN : N ≃ₜ* N := splitStagesKernelAutomorphism r s hrs P hker α αL hPα hrα
  have hIα (x : N) : αN x ∈ I ↔ x ∈ I :=
    splitStagesKernelAutomorphism_mem_iff r s hrs P H hker α αL hPα hHα hrα x
  have hνPreserving :
      MeasurePreserving (QuotientIntegration.quotientAutomorphism I αN hIα) ν ν :=
    splitStagesKernelQuotient_measurePreserving r s hrs P H hker
      α αL hPα hHα hrα hH hc hk (entrywiseParabolicAut_iterate σ C hσ)
  let e₀ (A : SmoothRep.{0, v, z} ℂ (B.Levi E)) :=
    splitStagesCompactEquiv r s hrs hr hs P H hker hHP hP hH hsH
      (c A.representation) (hsmooth A) ν hKernelBasis μN μI hc hN hBasis
  refine ⟨fun A => (e₀ A).trans
    (compactInducedEquiv Q (parabolicOrbitIntegratedCoefficientEquiv E B C w χ
      A.representation)), ?_⟩
  intro A A' a f f' hf m
  have he := splitStagesCompactEquiv_eval_mk_transport r s hrs P H hker hHP
    α αL hPα hHα hrα hr hs hP hH hsH (hsmooth A) (hsmooth A')
    ν hKernelBasis μN μI hc hN hBasis hνPreserving hsα
    (parabolicOrbitCoefficientIntertwiner σ B C w χ (T.leviHalfModulus_entrywise B σ) a)
    f f' hf m
  change
    eval (P.comap s) _ (e₀ A' (Representation.Coinvariants.mk _ f')).val (αL m) =
      parabolicOrbitNestedCoefficientTransport σ B C w χ
        (T.leviHalfModulus_entrywise B σ) a
        (eval (P.comap s) _ (e₀ A (Representation.Coinvariants.mk _ f)).val m)
  exact he

end Langlands.PadicField.TopologicalData
