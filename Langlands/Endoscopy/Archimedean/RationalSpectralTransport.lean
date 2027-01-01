import Langlands.Endoscopy.Archimedean.LeviCharacterConjugation
import Langlands.Endoscopy.Archimedean.EllipticCenterTransfer
import Langlands.Endoscopy.Archimedean.RationalWeylAction

/-! # The rational Weyl action preserves ambient spectral type -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.RealReductive
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Archimedean
open MW SimultaneousTransfer PW PW.Levi PW.Levi.Characters SpectralChamber InfinitesimalBlocks

universe u w d k y l i v t a b c r

namespace PW.Levi

variable {L : Type l} {J : L → Type k} {D D' : ∀ a, Data (J a)}

/-- Identify spaces given agreement of dimensions and size functions. -/
def changeData (h : D = D') : Families D ≃L[ℂ] Families D' := by
  subst D'
  exact ContinuousLinearEquiv.refl ℂ _

/-- Express the same action on the identified spaces. -/
def changeAction (h : D = D') {W : Type r} [Group W]
    (ρ : W →* (Families D ≃L[ℂ] Families D)) : W →* (Families D' ≃L[ℂ] Families D') :=
  h ▸ ρ

end PW.Levi

/-- Each pair of representatives related by rational transport up to
phase is witnessed by a nonzero coefficient of a center intertwiner. -/
def LeviEnumeration.CentralTransport
    {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} {α : G ≅ G}
    [TopologicalSpace (rationalPoints G)] [IsTopologicalGroup (rationalPoints G)]
    {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {R : RealReductiveGroup 𝔸 (rationalPoints G)} {ω : rationalPoints G →* ℂ}
    {A : LeviSpace α} {L : Type l} (E : LeviEnumeration A L)
    {I : Type i} {M : Type v} {N : Type t} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] {P : RootPairing I ℝ M N} {θ : P.Aut} {ν : M →ₗ[ℝ] ℂ}
    (B : L → InfinitesimalBlocks.{i,v,t,a,k,b,c} P θ ν)
    (C : ∀ m, LeviTraceData.{u,u,w,d,k,y} R (rationalTwist α) ω (B m).Index) : Prop :=
  ∀ m n g, A.Transports A g → (E.space m).Transports (E.space n) g →
    ∀ p q z, (C m).Takes (C n) g p q z → (B m).ConjugateEntry (B n) p q

/-- The rational action is uniquely determined by the chart formula. In
infinitesimal block coordinates, its rows lie in the corresponding eigenspan
and its fixed space is characterized on imaginary twists. -/
def RationalSpectralTransportStatement : Prop :=
  ∀ {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} {α : G ≅ G}
    [TopologicalSpace (rationalPoints G)] [IsTopologicalGroup (rationalPoints G)]
    {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {R : RealReductiveGroup 𝔸 (rationalPoints G)} {ω : rationalPoints G →* ℂ}
    {A : LeviSpace α} {L : Type l} (E : LeviEnumeration A L)
    {I : Type i} {M : Type v} {N : Type t} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] {P : RootPairing I ℝ M N} {θ : P.Aut} {ν : M →ₗ[ℝ] ℂ}
    (B : L → InfinitesimalBlocks.{i,v,t,a,k,b,c} P θ ν)
    (C : ∀ m, LeviTraceData.{u,u,w,d,k,y} R (rationalTwist α) ω (B m).Index)
    (H : E.WeylCharts C) (δ : M →ₗ[ℝ] ℂ) (j : ∀ m, (B m).LocalType → SpectralType P θ)
    (h : LeviTraceData.data C = data (family B j)),
    (∀ m, (B m).Labels δ (j m)) → E.CentralTransport B C →
    (∃! ρ, H.Formula ρ) ∧ ∀ ρ, H.Formula ρ →
      let D := data (family B j)
      let σ := changeAction h ρ
      (∀ s y, (fun f => values D (σ s f) y) ∈
        eigenSpan (family B j) LinearMap.id (label D (types (family B j)) y)) ∧
      ∀ f, changeData h f ∈ fixed D σ ↔ H.Compatible f

end Langlands.Endoscopy.Archimedean
