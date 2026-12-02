import Langlands.Global.Arithmetic.HenniartCyclicCommonBaseRealizationEvenStatement

/-! # Common CM bases with the completion at the auxiliary place -/

set_option autoImplicit false

universe uK

namespace Langlands.Global

open NumberField Weil.Local Henniart.Numerical GeneralPosition LocalFactor.CommonClosure
open AdelicFunctoriality CompletionPadic

namespace Harris

/-- The common-base configurations over `F`, equipped with the completion of `E`
at its unique place above `Ps.v`. If the local extension `Taux` is in the inducing
field `B'`, the global extension `E` embeds in the inducing field `D` over `F`. -/
def HasCommonBaseConfigurationsWithAuxiliaryCompletion {p : ℕ} [Fact p.Prime]
    (K : PadicField.{uK} p) (B Taux : Extension K) {F E : Type}
    [Field F] [NumberField F] [IsCMField F] [Field E] [NumberField E] [Algebra F E]
    (v : FinitePlace F) (ι : FiniteCompletion F v ≃+* K.Carrier) : Prop :=
  letI := (fieldData K Taux).topology
  ∀ B' : Extension K, B'.field ≤ B.field →
    ∃ (D L : Type) (_ : Field D) (_ : Field L) (_ : NumberField D) (_ : NumberField L)
      (_ : IsCMField D) (_ : IsCMField L)
      (_ : Algebra F D) (_ : Algebra F L) (_ : Algebra D L)
      (K₀ : IntermediateField ℚ F) (P Ps : PlaceDatum K B' F D L)
      (φ : FiniteCompletion D P.v' ≃+* B'.field)
      (φs : FiniteCompletion D Ps.v' ≃+* B'.field)
      (θ : (L ≃ₐ[F] L) ≃* ((galoisClosure K B').field ≃ₐ[K.Carrier] (galoisClosure K B').field)),
      IsPairedPlaceConfiguration K₀ P Ps φ φs θ ∧ P.v = v ∧
      (∀ x : F, P.iso (algebraMap F (FiniteCompletion F P.v) x) =
        ι (algebraMap F (FiniteCompletion F v) x)) ∧
      (∃ (ws : FinitePlacesAbove E Ps.v)
        (κs : FiniteCompletion E ws.1 ≃+* Taux.field),
        (∀ ws' : FinitePlacesAbove E Ps.v, ws' = ws) ∧
        Continuous κs ∧ Continuous κs.symm ∧
        (∀ x : FiniteCompletion F Ps.v,
          κs (FiniteExtension.completionMap Ps.v ws.1 x) =
            algebraMap K.Carrier Taux.field (Ps.iso x))) ∧
      (Nonempty (E →ₐ[F] D) ∨ ¬ Taux.field ≤ B'.field)

theorem HasCommonBaseConfigurationsWithAuxiliaryCompletion.hasCommonBaseConfigurations
    {p : ℕ} [Fact p.Prime] {K : PadicField.{uK} p} {B Taux : Extension K} {F E : Type}
    [Field F] [NumberField F] [IsCMField F] [Field E] [NumberField E] [Algebra F E]
    {v : FinitePlace F} {ι : FiniteCompletion F v ≃+* K.Carrier}
    (h : HasCommonBaseConfigurationsWithAuxiliaryCompletion K B Taux (E := E) v ι) :
    HasCommonBaseConfigurations K B v ι := by
  intro B' hB'
  obtain ⟨D, L, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, i₉, K₀, P, Ps, φ, φs, θ,
    hconf, hPv, hPι, -, -⟩ := h B' hB'
  exact ⟨D, L, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, i₉, K₀, P, Ps, φ, φs, θ, hconf, hPv, hPι⟩

end Harris

/-- The simultaneous even-degree common-base realization, with a copy of the cyclic
local extension in the common algebraic closure and compatible completion data for
that extension at the auxiliary place of each lower configuration. -/
def HenniartCyclicCommonBaseRealizationAuxiliaryStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S : CyclicPrimeStep.{uK} p)
    (B : Extension S.base) (T : Extension S.top),
    letI := S.base.canonicalTopology
    letI := S.top.canonicalTopology
    ∃ (F E : Type) (_ : Field F) (_ : Field E) (_ : NumberField F) (_ : NumberField E)
      (_ : IsCMField F) (_ : IsCMField E) (_ : Algebra F E) (_ : IsGalois F E)
      (v : FinitePlace F) (w : FinitePlacesAbove E v)
      (ι : FiniteCompletion F v ≃+* S.base.Carrier)
      (κ : FiniteCompletion E w.1 ≃+* S.top.Carrier)
      (Taux : Extension S.base),
      Module.finrank F E = S.degree ∧
      (∀ w' : FinitePlacesAbove E v, w' = w) ∧
      residuePrime v = p ∧ residuePrime w.1 = p ∧
      Continuous ι ∧ Continuous ι.symm ∧ Continuous κ ∧ Continuous κ.symm ∧
      (∀ x : FiniteCompletion F v, κ (FiniteExtension.completionMap v w.1 x) = S.embedding (ι x)) ∧
      Harris.HasCommonBaseConfigurationsWithAuxiliaryCompletion S.base B Taux (E := E) v ι ∧
      Harris.HasCommonBaseConfigurations S.top T w.1 κ ∧
      Harris.HasEvenRealDegree F ∧
      IsGalois S.base.Carrier Taux.field ∧
      IsCyclic (Taux.field ≃ₐ[S.base.Carrier] Taux.field) ∧
      Module.finrank S.base.Carrier Taux.field = S.degree ∧
      (letI := S.algebra; Nonempty (S.top.Carrier ≃ₐ[S.base.Carrier] Taux.field))

theorem henniartCyclicCommonBaseRealizationEvenStatement_of_auxiliary
    (h : HenniartCyclicCommonBaseRealizationAuxiliaryStatement.{uK}) :
    HenniartCyclicCommonBaseRealizationEvenStatement.{uK} := by
  intro p hp S B T
  obtain ⟨F, E, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, v, w, ι, κ, Taux,
    hdeg, hw, hvp, hwp, hι, hιs, hκ, hκs, hsq, hlower, hupper, heven, -, -, -, -⟩ := h p S B T
  exact ⟨F, E, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, v, w, ι, κ, hdeg, hw, hvp, hwp,
    hι, hιs, hκ, hκs, hsq, hlower.hasCommonBaseConfigurations, hupper, heven⟩

end Langlands.Global
