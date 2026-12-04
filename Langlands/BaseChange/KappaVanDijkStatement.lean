import Langlands.BaseChange.CyclicInductionInducedIntertwiner
import Langlands.BaseChange.TwistedCharacter.Basic
import Langlands.Group.GL.IntegralSubgroup
import Langlands.Group.GL.LocalFieldTopology

/-! # Statement: the `κ`-twisted van Dijk formula for normalized product inductions

For a nonarchimedean local field `F`, a character `κ` of `Fˣ`, a block shape `B` of `n` and
admissible representations `π_i` of the blocks `GL_{n_i}(F)` with operators `A_i` satisfying
`π_i(g) A_i = κ(det g) A_i π_i(g)`, this module states the formula

`tr(π(φ) ∘ A) = tr((π₁ ⊗ ⋯ ⊗ π_r)(ψ) ∘ (A₁ ⊗ ⋯ ⊗ A_r))`,
`ψ(m) = δ_P(m)^{1/2} ∫_U ∫_K φ(k⁻¹ m u k) κ(det k) dk du`,

for the normalized product induction `π = i(π₁, …, π_r)` and the induced operator
`A(f)(g) = κ(det g) (A₁ ⊗ ⋯ ⊗ A_r)(f(g))` (`inducedKappaIntertwiner`). It is the formula behind
the twisted character formula of Henniart–Herb (1995), §4.6, Lemma 2, and Henniart–Lemaire
(2010), 3.7, formula (*). It supplies no proof. See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis GeneralLinear JacquetLanglands

universe u uV

/-- The `κ`-twisted van Dijk formula. Let `F` be a nonarchimedean local field, `κ` a continuous
character of `Fˣ`, `B` a block shape of `n` and `π i` admissible representations of the blocks
with operators `A i` such that `π_i(g) A_i = κ(det g) A_i π_i(g)` (`IsKappaIntertwiner`). Take
Haar measures on `G = GL_n(F)`, on the Levi `M = B.Levi F` and on the unipotent radical `U`
giving volume one to `K = GL_n(𝒪_F)`, `M(𝒪_F)` and `U(𝒪_F) = U ∩ K`, and the Haar
probability measure on `K`. If a test function `ψ` on `M` has the values
`ψ(m) = δ_P(m)^{1/2} ∫_U ∫_K φ(k⁻¹ m u k) κ(det k) dk du`, then the twisted distribution of the
normalized product induction at `φ`, for the induced operator `inducedKappaIntertwiner`, is the
twisted distribution of the Levi tensor representation at `ψ`, for `A₁ ⊗ ⋯ ⊗ A_r`. -/
def KappaVanDijkStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) (B : BlockShape n)
    (V : Fin B.length → Type uV) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (π : ∀ i, Representation ℂ (GeneralLinear (B.size i) F) (V i))
    (hπ : ∀ i, IsAdmissible (π i)) (κ : Fˣ →* Circle) (hκ : Continuous κ)
    (A : ∀ i, Module.End ℂ (V i)) (hA : ∀ i, IsKappaIntertwiner κ (π i) (A i)),
    letI : MeasurableSpace (GeneralLinear n F) := borel _
    haveI : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
    letI : MeasurableSpace (B.Levi F) := borel _
    haveI : BorelSpace (B.Levi F) := ⟨rfl⟩
    haveI := LocalFieldTopology.generalLinear_t2Space F n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
    haveI : ∀ i, T2Space (GeneralLinear (B.size i) F) := fun i =>
      LocalFieldTopology.generalLinear_t2Space F (B.size i)
    haveI : ∀ i, LocallyCompactSpace (GeneralLinear (B.size i) F) := fun i =>
      LocalFieldTopology.generalLinear_locallyCompactSpace F (B.size i)
    haveI : ∀ i, TotallyDisconnectedSpace (GeneralLinear (B.size i) F) := fun i =>
      LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (B.size i)
    ∀ (μG : Measure (GeneralLinear n F)) [μG.IsHaarMeasure]
      (μM : Measure (B.Levi F)) [μM.IsHaarMeasure]
      (μU : Measure (B.unipotentSubgroup F)) [μU.IsHaarMeasure]
      (μK : Measure (GeneralLinearGroup.integralSubgroup (Fin n)
        (ValuativeRel.valuation F).integer)) [μK.IsHaarMeasure] [IsProbabilityMeasure μK],
      μG (GeneralLinearGroup.integralSubgroup (Fin n) (ValuativeRel.valuation F).integer) = 1 →
      μM {x | ∀ i, x i ∈ GeneralLinearGroup.integralSubgroup (Fin (B.size i))
        (ValuativeRel.valuation F).integer} = 1 →
      μU {y | (y : GeneralLinear n F) ∈
        GeneralLinearGroup.integralSubgroup (Fin n) (ValuativeRel.valuation F).integer} = 1 →
      ∀ (φ : SchwartzBruhat (GeneralLinear n F)) (ψ : SchwartzBruhat (B.Levi F)),
        (∀ x : B.Levi F, ψ x = ((LocalFieldData.ofInstances F).leviHalfModulus B x : ℂ) *
          ∫ y, ∫ k, φ ((k : GeneralLinear n F)⁻¹ * B.leviEmbedding F x *
            (y : GeneralLinear n F) * (k : GeneralLinear n F)) *
              ((κ (determinant (k : GeneralLinear n F)) : Circle) : ℂ) ∂μK ∂μU) →
        twistedDistribution μG ((LocalFieldData.ofInstances F).normalizedProductInduced B π)
            (isAdmissible_normalizedProductInduced B π hπ)
            (inducedKappaIntertwiner B κ hκ π A hA) φ =
          twistedDistribution μM (B.blockTensor π) (FiniteTensor.isAdmissible_external π hπ)
            (leviTensorOperator B A) ψ

end Langlands.BaseChange
