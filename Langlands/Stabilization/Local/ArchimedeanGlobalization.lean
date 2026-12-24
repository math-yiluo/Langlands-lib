import Langlands.Stabilization.Local.ArchimedeanWeil
import Langlands.Stabilization.Local.LeviComparison

noncomputable section

namespace Langlands.Stabilization.Local.ArchimedeanGlobalization

open NumberField ClassFieldTheory.Global Weil.Archimedean WeilLocalization
open Endoscopy Endoscopy.Nonstandard Endoscopy.Weighted Endoscopy.MW
open LeviComparison TwistedTerms

/-- Extension of a Levi pair and its central cocycle using the action
at the specified Galois layer and its restriction to the local Weil group. -/
def Extends {c : FundamentalClass.ClassFamily.{0}} {B : Type} [Field B] [NumberField B]
    {Ω : Type} [Field Ω] [Algebra B Ω] {h : FundamentalClass.Restriction c}
    (S : WeilMapSystem c B Ω h) (N : FiniteGaloisIntermediateField B Ω)
    {W : Type} [Group W] [TopologicalSpace W] (j : W →ₜ* S.WeilGroup) : Prop :=
  let q := projection S N
  let r := q.comp j.toMonoidHom
  ∀ {D : BasedDatum.{0,0,0}} {θ : basedAutomorphisms D.datum D.base}
    (σ : (N ≃ₐ[B] N) →* D.datum.Aut) (hσ : ∀ g, Commute (σ g) θ.val)
    {I : Set D.I} (hM : LeviAction σ I)
    (y : Cocycle (leviTerms hσ hM) r) (a₀ : centralCocycles D (CentralImage.action D σ r)),
    Over hσ hM y a₀ →
    ∃ (z : Cocycle (terms D θ σ hσ) q) (a : centralCocycles D (CentralImage.action D σ q)),
      project hσ hM (z.pull j) = y ∧
      CentralImage.Image hσ (Quotient.mk _ z) (centralClass D _ a) ∧
      ∀ w, a.val (j w) = a₀.val w

/-- Change the global base while preserving the given archimedean completion,
then extend Levi pairs at the resulting real or complex place. -/
def Statement : Prop :=
  ∀ {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (φ : F →+* ℂ) (E : FiniteGaloisIntermediateField F Ω),
    ∃ (B : Type) (_ : Field B) (_ : NumberField B) (_ : Algebra F B) (_ : Algebra B Ω)
      (_ : IsScalarTower F B Ω) (_ : IsAlgClosure B Ω)
      (τ : B →+* ℂ) (N : FiniteGaloisIntermediateField B Ω),
      τ.comp (algebraMap F B) = φ ∧
      (ComplexEmbedding.IsReal τ ↔ ComplexEmbedding.IsReal φ) ∧
      (∀ a : Ω, a ∈ E.toIntermediateField → a ∈ N.toIntermediateField) ∧
      (∀ ψ : N →+* ℂ, ¬ ComplexEmbedding.IsReal ψ) ∧
      (ComplexEmbedding.IsReal φ → Module.finrank B N = 2) ∧
      (¬ ComplexEmbedding.IsReal φ → Module.finrank B N = 1) ∧
      ∀ {c : FundamentalClass.ClassFamily.{0}} {h : FundamentalClass.Restriction c}
        (S : WeilMapSystem c B Ω h),
        (ComplexEmbedding.IsReal φ → ∀ j : RealWeil →ₜ* S.WeilGroup,
          S.IsRealLocalWeilMap τ j → Extends S N j) ∧
        (¬ ComplexEmbedding.IsReal φ → ∀ j : ComplexWeil →ₜ* S.WeilGroup,
          S.IsComplexLocalWeilMap τ j → Extends S N j)

end Langlands.Stabilization.Local.ArchimedeanGlobalization
