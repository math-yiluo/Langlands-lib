import Langlands.BaseChange.CyclicInductionParabolicLiftStatement

/-!
# Statement: `κ`-lifts on a block Levi subgroup

For a cyclic extension `E/F` of degree `d` of nonarchimedean local fields and a block shape
`B = (m₁, …, m_r)` of `m`, let `π_a` be a `κ`-lift of `τ_a` (`IsKappaLift`) for the transfer
factor defined by `e_a`, with operator `A_a` and constant `c_a`. This module states that the
external tensor product `π₁ ⊗ ⋯ ⊗ π_r` of the Levi subgroup `M_G = ∏_a GL_{m_a d}(F)` is a
`κ`-lift of `τ₁ ⊗ ⋯ ⊗ τ_r` of `M_H = ∏_a GL_{m_a}(E)`, with operator `A₁ ⊗ ⋯ ⊗ A_r` and constant
`c₁ ⋯ c_r`, for the product `∏_a Δ_{e_a}(γ_a)` of the block transfer factors
(`CyclicInductionLeviLiftStatement`). This is the Levi step in the proof of Henniart–Herb (1995),
§4.6, Proposition, and of Henniart–Lemaire (2010), 3.7, Proposition.

The module defines the blockwise restriction `leviRestriction : M_H → M_G`, the character
`κ ∘ det` of a block Levi subgroup (`leviKappaCharacter`), the `κ`-orbital integrals of a block
Levi subgroup (`leviKappaOrbitalIntegral`) and the matching of orbital integrals between `M_G`
and `M_H` (`LeviKappaMatchAt`). It supplies no proof of the statement. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis Langlands.JacquetLanglands GeneralLinear
open Langlands.QuotientIntegration Langlands.TraceFormula

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u v uV uW

section Restriction

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E] {d m : ℕ}

/-- The blockwise restriction `M_H = ∏_a GL_{m_a}(E) → M_G = ∏_a GL_{m_a d}(F)`, which applies
`restrictionEmbedding b m_a` to each block. -/
def leviRestriction (b : Module.Basis (Fin d) F E) (B : BlockShape m) (hd : 0 < d) :
    B.Levi E →* (scaledBlockShape B d hd).Levi F :=
  MonoidHom.pi fun a => (restrictionEmbedding b (B.size a)).comp (Pi.evalMonoidHom _ a)

@[simp] theorem leviRestriction_apply (b : Module.Basis (Fin d) F E) (B : BlockShape m)
    (hd : 0 < d) (γ : B.Levi E) (a : Fin B.length) :
    leviRestriction b B hd γ a = restrictionEmbedding b (B.size a) (γ a) :=
  rfl

end Restriction

section KappaLevi

variable {F : Type u} [Field F] {n : ℕ}

/-- The character `x ↦ κ(det x)` of a block Levi subgroup, where `det x` is the determinant of
the block diagonal matrix `x`, the product of the determinants of the blocks. -/
def leviKappaCharacter (κ : Fˣ →* Circle) (B : BlockShape n) : B.Levi F →* Circle :=
  κ.comp (GeneralLinear.determinant.comp (B.leviEmbedding F))

variable [TopologicalSpace F] [IsTopologicalRing F]

open Classical in
/-- The `κ`-orbital integral on a block Levi subgroup `M`: for `x ∈ M` such that `κ ∘ det` is
trivial on the centralizer `M_x` of `x` in `M`,
`Λ^M_κ(ψ, x) = ∫_{M_x \ M} ψ(y⁻¹ x y) κ(det y) dν(y)` (`weightedOrbitalIntegral` for
`leviKappaCharacter`); otherwise `0`. The measure `ν` on `M_x \ M` is supplied. -/
def leviKappaOrbitalIntegral (κ : Fˣ →* Circle) (B : BlockShape n) (x : B.Levi F)
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id (B.Levi F)) x)))
    (ψ : B.Levi F → ℂ) : ℂ :=
  if h : ∀ c ∈ twistedCentralizer (MonoidHom.id (B.Levi F)) x, leviKappaCharacter κ B c = 1 then
    weightedOrbitalIntegral (leviKappaCharacter κ B) x h ν ψ
  else 0

end KappaLevi

section Matching

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable {E : Type v} [Field E] [Algebra F E] [TopologicalSpace E] [IsTopologicalRing E]
  {d m : ℕ}

/-- Matching of orbital integrals between the block Levi subgroups `M_G = ∏_a GL_{m_a d}(F)`
and `M_H = ∏_a GL_{m_a}(E)` at one `γ ∈ M_H`, for the measures `μG` on `M_G` and `μH` on `M_H`,
in the form of `KappaMatchAt`: for all right Haar measures `μTH` on the centralizer of `γ` in
`M_H` and `μTG` on the centralizer of its blockwise restriction in `M_G` that are the same
measure on `M_G`, and all quotient measures `νH`, `νG` compatible with `μH / μTH` and
`μG / μTG`,
`(∏_a Δ_{e_a}(γ_a)) Λ^{M_G}_κ(ψ, γ) = Λ^{M_H}(g, γ)`. -/
def LeviKappaMatchAt (b : Module.Basis (Fin d) F E) (κ : Fˣ →* Circle) (σ₀ : E ≃ₐ[F] E)
    (B : BlockShape m) (hd : 0 < d) (e : Fin B.length → E)
    [MeasurableSpace ((scaledBlockShape B d hd).Levi F)]
    [BorelSpace ((scaledBlockShape B d hd).Levi F)]
    [MeasurableSpace (B.Levi E)] [BorelSpace (B.Levi E)]
    (μG : Measure ((scaledBlockShape B d hd).Levi F)) (μH : Measure (B.Levi E))
    (ψ : (scaledBlockShape B d hd).Levi F → ℂ) (g : B.Levi E → ℂ) (γ : B.Levi E) : Prop :=
  ∀ (μTH : Measure (twistedCentralizer (MonoidHom.id (B.Levi E)) γ)) [μTH.IsHaarMeasure]
    [μTH.IsMulRightInvariant]
    (μTG : Measure (twistedCentralizer (MonoidHom.id ((scaledBlockShape B d hd).Levi F))
      (leviRestriction b B hd γ))) [μTG.IsHaarMeasure] [μTG.IsMulRightInvariant]
    (νH : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id (B.Levi E)) γ)))
    (νG : Measure (LeftQuotient (twistedCentralizer
      (MonoidHom.id ((scaledBlockShape B d hd).Levi F)) (leviRestriction b B hd γ)))),
    IsCompatible (twistedCentralizer (MonoidHom.id (B.Levi E)) γ) μH μTH νH →
    IsCompatible (twistedCentralizer (MonoidHom.id ((scaledBlockShape B d hd).Levi F))
      (leviRestriction b B hd γ)) μG μTG νG →
    Measure.map (fun t : twistedCentralizer (MonoidHom.id (B.Levi E)) γ =>
        leviRestriction b B hd (t : B.Levi E)) μTH =
      Measure.map (fun t : twistedCentralizer (MonoidHom.id ((scaledBlockShape B d hd).Levi F))
        (leviRestriction b B hd γ) => (t : (scaledBlockShape B d hd).Levi F)) μTG →
    (∏ a, inductionTransferFactor b κ σ₀ (e a) (γ a)) *
        leviKappaOrbitalIntegral κ (scaledBlockShape B d hd) (leviRestriction b B hd γ) νG ψ =
      orbitalIntegral γ νH g

end Matching

/-- **`κ`-lifts on a block Levi subgroup.** Let `E/F` be a cyclic extension of degree `d` of
nonarchimedean local fields, `F` of characteristic zero, `κ` a continuous character of `Fˣ` with
kernel the norm subgroup, `B = (m₁, …, m_r)` a block shape of `m` and, for each block `a`,
`π_a` a `κ`-lift of `τ_a` for the transfer factor defined by `e_a`, with operator `A_a` and
constant `c_a`. Let `ψ` be a Schwartz–Bruhat function on `M_G = ∏_a GL_{m_a d}(F)` supported in
the blockwise regular semisimple elements and `g` one on `M_H = ∏_a GL_{m_a}(E)` supported in the
elements whose blocks have regular semisimple restrictions. If they have matching orbital
integrals (`LeviKappaMatchAt`) at every such element of `M_H`, then
`tr((π₁ ⊗ ⋯ ⊗ π_r)(ψ) ∘ (A₁ ⊗ ⋯ ⊗ A_r)) = c₁ ⋯ c_r · tr (τ₁ ⊗ ⋯ ⊗ τ_r)(g)`, for every pair of
Haar measures on `M_G` and `M_H`. -/
def CyclicInductionLeviLiftStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (E : Type v) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E]
    (σ₀ : E ≃ₐ[F] E) (d m : ℕ) (hcyc : IsCyclicAlgebra σ₀ d)
    (κ : Fˣ →* Circle), Continuous κ → κ.ker = LocalClassField.normSubgroup F E →
    ∀ (b : Module.Basis (Fin d) F E) (B : BlockShape m) (e : Fin B.length → E),
      (∀ a, e a ≠ 0) → (∀ a, σ₀ (e a) = (-1) ^ (B.size a * (d - 1)) * e a) →
    ∀ (W : Fin B.length → Type uW) [∀ a, AddCommGroup (W a)] [∀ a, Module ℂ (W a)]
      (τ : ∀ a, Representation ℂ (GeneralLinear (B.size a) E) (W a))
      (hτ : ∀ a, IsAdmissible (τ a))
      (V : Fin B.length → Type uV) [∀ a, AddCommGroup (V a)] [∀ a, Module ℂ (V a)]
      (π : ∀ a, Representation ℂ (GeneralLinear (B.size a * d) F) (V a))
      (hπ : ∀ a, IsAdmissible (π a))
      (A : ∀ a, Module.End ℂ (V a)) (c : Fin B.length → ℂ),
    (∀ a,
        haveI := LocalFieldTopology.generalLinear_t2Space F (B.size a * d)
        haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (B.size a * d)
        haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (B.size a * d)
        haveI := LocalFieldTopology.generalLinear_t2Space E (B.size a)
        haveI := LocalFieldTopology.generalLinear_locallyCompactSpace E (B.size a)
        haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E (B.size a)
        IsKappaLift b κ σ₀ (e a) (τ a) (hτ a) (π a) (hπ a) (A a) (c a)) →
      letI : MeasurableSpace ((scaledBlockShape B d hcyc.pos).Levi F) := borel _
      haveI : BorelSpace ((scaledBlockShape B d hcyc.pos).Levi F) := ⟨rfl⟩
      letI : MeasurableSpace (B.Levi E) := borel _
      haveI : BorelSpace (B.Levi E) := ⟨rfl⟩
      haveI : ∀ a, T2Space (GeneralLinear (B.size a * d) F) := fun a =>
        LocalFieldTopology.generalLinear_t2Space F (B.size a * d)
      haveI : ∀ a, LocallyCompactSpace (GeneralLinear (B.size a * d) F) := fun a =>
        LocalFieldTopology.generalLinear_locallyCompactSpace F (B.size a * d)
      haveI : ∀ a, TotallyDisconnectedSpace (GeneralLinear (B.size a * d) F) := fun a =>
        LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (B.size a * d)
      haveI : ∀ a, T2Space (GeneralLinear (B.size a) E) := fun a =>
        LocalFieldTopology.generalLinear_t2Space E (B.size a)
      haveI : ∀ a, LocallyCompactSpace (GeneralLinear (B.size a) E) := fun a =>
        LocalFieldTopology.generalLinear_locallyCompactSpace E (B.size a)
      haveI : ∀ a, TotallyDisconnectedSpace (GeneralLinear (B.size a) E) := fun a =>
        LocalFieldTopology.generalLinear_totallyDisconnectedSpace E (B.size a)
      ∀ (μG : Measure ((scaledBlockShape B d hcyc.pos).Levi F)) [μG.IsHaarMeasure]
        (μH : Measure (B.Levi E)) [μH.IsHaarMeasure]
        (ψ : SchwartzBruhat ((scaledBlockShape B d hcyc.pos).Levi F))
        (g : SchwartzBruhat (B.Levi E)),
        (∀ x : (scaledBlockShape B d hcyc.pos).Levi F, ψ x ≠ 0 →
          ∀ a, IsRegularSemisimple (x a)) →
        (∀ γ : B.Levi E, g γ ≠ 0 →
          ∀ a, IsRegularSemisimple (restrictionEmbedding b (B.size a) (γ a))) →
        (∀ γ : B.Levi E, (∀ a, IsRegularSemisimple (restrictionEmbedding b (B.size a) (γ a))) →
          LeviKappaMatchAt b κ σ₀ B hcyc.pos e μG μH ψ g γ) →
        twistedDistribution μG ((scaledBlockShape B d hcyc.pos).blockTensor π)
            (FiniteTensor.isAdmissible_external π hπ)
            (leviTensorOperator (scaledBlockShape B d hcyc.pos) A) ψ =
          (∏ a, c a) * Character.distribution μH (B.blockTensor τ)
            (FiniteTensor.isAdmissible_external τ hτ) g

end Langlands.BaseChange
