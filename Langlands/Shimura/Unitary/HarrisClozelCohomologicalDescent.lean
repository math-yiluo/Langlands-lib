import Langlands.Shimura.Unitary.HarrisClozelCoefficientTransport
import Langlands.Shimura.Unitary.HarrisUnitaryCompactIntertwiner
import Langlands.Shimura.PEL.HarrisTaylorCMClozelRationalCoefficientProof
import Langlands.Automorphic.RegularHighestWeight

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

open MeasureTheory NumberField Langlands.Global Langlands.Automorphic
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme
open Langlands.Archimedean Langlands.Global.ArchimedeanGL
open scoped Classical CategoryTheory.MonObj TensorProduct

namespace Langlands.Shimura.HarrisClozel
open PEL.HarrisTaylorCMWeilLevel
attribute [local instance 100] LieRing.ofAssociativeRing

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {r : ℕ} {D : CentralSimpleUnitaryData E F A (r + 1)}
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1) Φ)
  [CompactSpace (AdeleQuotient F)] (S : CuspidalOperatorRealization F r)
  {hCST : CentralSplitTorusCharacterStatement.{0}} {hG₀ : IsConnectedReductive D.rationalUnitaryGroupScheme}
  (T₀ : Subrepresentation (canonicalL2RightAction ℚ D.rationalUnitaryGroupScheme hCST hG₀))

local notation "Gℝ" => (harrisArchimedeanInvolution (r + 1) (E →+* ℝ) C.distinguished).unitary
local notation "𝔤" => HarrisUnitaryLieAlgebra (r + 1) (E →+* ℝ)

/-- The archimedean occurrence condition for a fixed unitary subrepresentation. -/
def HasCohomologicalDescent : Prop :=
  ∀ (wt : ArchimedeanGL.EmbeddingIndex F → Fin (r + 1) → ℤ)
      (χInf : ArchimedeanGL.EnvelopingCenter F (r + 1) →ₐ[ℂ] ℂ),
    (∀ j, StrictAnti (wt j)) →
    ArchimedeanGL.IsHighestWeightCharacter F (r + 1) (fun j i => (wt j i : ℂ)) χInf →
    S.realization.HasInfinitesimalCharacter χInf →
    ∀ (W : Type) [AddCommGroup W] [Module ℂ W]
      (ξK : Representation ℂ
        (harrisArchimedeanInvolution (r + 1) (E →+* ℝ) C.distinguished).unitary W)
      (ξ : HarrisUnitaryLieAlgebra (r + 1) (E →+* ℝ) →ₗ⁅ℂ⁆ Module.End ℂ W),
      C.IsClozelCoefficient wt ξK ξ →
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
        (ρ : Representation ℂ (harrisUnitaryK (r + 1) (E →+* ℝ) C.distinguished) V)
        (π : HarrisUnitaryLieAlgebra (r + 1) (E →+* ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V)
        (emb : V →ₗ[ℂ] Lp ℂ 2 (canonicalMeasure ℚ D.rationalUnitaryGroupScheme)),
        (harrisUnitaryPair (r + 1) (E →+* ℝ) C.distinguished).IsGKModule ρ π ∧
        Langlands.Archimedean.IsIrreducibleGKModule ρ π ∧
        D.IsUnitaryArchimedeanEmbedding C hCST hG₀ T₀ ρ π emb ∧
        ∃ i : ℕ, Nontrivial (harrisUnitaryTensorCohomology ρ π ξK ξ i)

section Transport
private local instance {m : ℕ} : AddCommGroup (RationalInvariantFunctions F m) :=
  Submodule.addCommGroup _
private local instance {m : ℕ} : AddCommGroup (ContinuousRationalFunctions F m) :=
  Submodule.addCommGroup _
private local instance {m : ℕ} : AddCommGroup (FiniteSmoothRationalFunctions F m) :=
  Submodule.addCommGroup _
private local instance {m : ℕ} : AddCommGroup (AutomorphicForms F m) := Submodule.addCommGroup _
private local instance {m : ℕ} : AddCommGroup (StableAutomorphicFunctions F m) :=
  Submodule.addCommGroup _
private local instance {m : ℕ} (S : OperatorRealization F m) : AddCommGroup S.Space :=
  Submodule.addCommGroup _

theorem hasCohomologicalDescent_of_one
    {wt : EmbeddingIndex F → Fin (r + 1) → ℤ} {χ : EnvelopingCenter F (r + 1) →ₐ[ℂ] ℂ}
    (hwt : ∀ j, StrictAnti (wt j))
    (hχ : IsHighestWeightCharacter F (r + 1) (fun j i => (wt j i : ℂ)) χ)
    (hS : S.realization.HasInfinitesimalCharacter χ)
    {W : Type} [AddCommGroup W] [Module ℂ W] {ξK : Representation ℂ Gℝ W}
    {ξ : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ W} (hξ : C.IsClozelCoefficient wt ξK ξ)
    (h :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (ρ : Representation ℂ (harrisUnitaryK (r + 1) (E →+* ℝ) C.distinguished) V)
      (π : HarrisUnitaryLieAlgebra (r + 1) (E →+* ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V)
      (emb : V →ₗ[ℂ] Lp ℂ 2 (canonicalMeasure ℚ D.rationalUnitaryGroupScheme)),
      (harrisUnitaryPair (r + 1) (E →+* ℝ) C.distinguished).IsGKModule ρ π ∧
      Langlands.Archimedean.IsIrreducibleGKModule ρ π ∧
      D.IsUnitaryArchimedeanEmbedding C hCST hG₀ T₀ ρ π emb ∧
      ∃ i : ℕ, Nontrivial (harrisUnitaryTensorCohomology ρ π ξK ξ i)) :
    HasCohomologicalDescent C S T₀ := by
  intro wt' χ' hwt' hχ' hS' W' _ _ ξK' ξ' hξ'
  obtain ⟨f, hf⟩ := exists_ne (0 : S.Space)
  have he := (S.realization.highestWeight_unique hf hS hS' (fun j => (hwt j).antitone)
    (fun j => (hwt' j).antitone) hχ hχ').2
  subst wt'
  obtain ⟨u, hL, hK⟩ := C.exists_equiv_of_clozelCoefficient ξK ξ ξK' ξ' hξ hξ'
  obtain ⟨V, hV, hM, ρ, π, emb, h1, h2, h3, i, hi⟩ := h
  refine ⟨V, hV, hM, ρ, π, emb, h1, h2, h3, i, ?_⟩
  let U := (harrisUnitaryK (r + 1) (E →+* ℝ) C.distinguished).subtype
  let P := harrisUnitaryPair (r + 1) (E →+* ℝ) C.distinguished
  exact (P.tensorCohomologyCoefficientEquiv ρ π (ξK := ξK.comp U) (ξK' := ξK'.comp U)
    (ξ := ξ) (ξ' := ξ') u hK hL i).injective.nontrivial

end Transport

section Existence
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
  [Algebra.IsQuadraticExtension ℚ L] [Algebra L F] {τ₀ : L →+* ℂ}
  (C₀ : HarrisSignatureCharts D.toSecondKindInvolution (r + 1)
    (harrisCMSection E (algebraMap L F) τ₀))

omit [IsScalarTower ℚ F A] in
/-- Choose one coefficient system at the regular weight of the given realization. -/
theorem exists_regularCoefficient (hS : S.isoClass.HasRegularHighestWeight) :
    ∃ (wt : EmbeddingIndex F → Fin (r + 1) → ℤ) (χ : EnvelopingCenter F (r + 1) →ₐ[ℂ] ℂ),
      (∀ j, StrictAnti (wt j)) ∧
      IsHighestWeightCharacter F (r + 1) (fun j i => (wt j i : ℂ)) χ ∧
      S.realization.HasInfinitesimalCharacter χ ∧
      ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
        (ξK : Representation ℂ
          (harrisArchimedeanInvolution (r + 1) (E →+* ℝ) C₀.distinguished).unitary W)
        (ξ : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ W), C₀.IsClozelCoefficient wt ξK ξ := by
  obtain ⟨χ, ⟨wt, hwt, hχ⟩, h⟩ := S.isoClass_hasRegularHighestWeight_iff.mp hS
  obtain ⟨K, hF, hK, j, hρ⟩ := clozelRationalCoefficient D C₀ wt hwt
  obtain ⟨W, _, _, _, ρ, -, -, -, ξ, hξ⟩ := hρ K j (RingHom.id _) rfl
  exact ⟨wt, χ, hwt, hχ, h, _, _, _, _, ξ, hξ⟩

end Existence
end Langlands.Shimura.HarrisClozel
