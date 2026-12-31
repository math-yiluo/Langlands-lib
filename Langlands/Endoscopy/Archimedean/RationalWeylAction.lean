import Langlands.Endoscopy.Archimedean.LeviEnumeration
import Langlands.Endoscopy.Archimedean.LeviParameterTransport
import Langlands.Endoscopy.Archimedean.LeviWeylAction

/-! # The rational normalizer action on the Levi Paley–Wiener sum -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.RealReductive
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Archimedean

open MW SimultaneousTransfer PW PW.Levi LeviTraceData

universe u w d k y l

namespace LeviEnumeration

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
  [TopologicalSpace (rationalPoints G)] [IsTopologicalGroup (rationalPoints G)]
  {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {R : RealReductiveGroup 𝔸 (rationalPoints G)} {ω : rationalPoints G →* ℂ}
  {A : LeviSpace θ} {L : Type l} {J : L → Type k} (M : LeviEnumeration A L)
  (C : ∀ a, LeviTraceData.{u,u,w,d,k,y} R (rationalTwist θ) ω (J a))

/-- Comparison of the inducing data with the rational Levis and their split centers.
The elliptic representatives must be closed under transport up to phase, with
unchanged infinitesimal size. -/
structure WeylCharts where
  subgroup : ∀ a, (C a).S.P.leviSubgroup = (M.space a).points
  chart : ∀ a, SplitChart (M.space a) (C a).dim
  orthogonal : ∀ a b g, A.Transports A g → (M.space a).Transports (M.space b) g →
    (chart a).Orthogonal (chart b) ((M.space a).coset g)
  total : ∀ a b g, A.Transports A g → (M.space a).Transports (M.space b) g →
    ∀ i, ∃ j c, (C a).Takes (C b) g i j c
  size_eq : ∀ a b g, A.Transports A g → (M.space a).Transports (M.space b) g →
    ∀ i j c, (C a).Takes (C b) g i j c → (data C b).size j = (data C a).size i

variable {M C} (H : M.WeylCharts C)

/-- The pullback formula holds for every representative of the inverse coset. -/
def WeylCharts.Formula (ρ : RationalLeviWeyl A →* (Families (data C) ≃L[ℂ] Families (data C))) :
    Prop :=
  ∀ s f g, (s⁻¹).cosets = A.coset g →
    ∀ a b, (M.space a).Transports (M.space b) g →
    ∀ u, (H.chart a).Induces (H.chart b) ((M.space a).coset g) u →
    ∀ i j c, (C a).Takes (C b) g i j c → ∀ z,
      (data C a).read (ρ s f a) i z = (c : ℂ) * (data C b).read (f b) j (u z)

/-- Imaginary-axis compatibility, stated without any choice of coset representatives. -/
def WeylCharts.Compatible (f : Families (data C)) : Prop :=
  ∀ g, A.Transports A g → ∀ a b, (M.space a).Transports (M.space b) g →
    ∀ u, (H.chart a).Induces (H.chart b) ((M.space a).coset g) u →
    ∀ i j c, (C a).Takes (C b) g i j c → ∀ z : imaginary (C a).dim,
      (data C a).read (f a) i z.val = (c : ℂ) * (data C b).read (f b) j (u z.val)

end LeviEnumeration

/-- Action of the finite rational Weyl group, characterized independently of a
section, and its fixed space tested on imaginary parameters. -/
def RationalWeylActionStatement : Prop :=
  ∀ {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
    [TopologicalSpace (rationalPoints G)] [IsTopologicalGroup (rationalPoints G)]
    {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {R : RealReductiveGroup 𝔸 (rationalPoints G)} {ω : rationalPoints G →* ℂ}
    {A : LeviSpace θ} {L : Type l} {J : L → Type k} (M : LeviEnumeration A L)
    (C : ∀ a, LeviTraceData.{u,u,w,d,k,y} R (rationalTwist θ) ω (J a)) (H : M.WeylCharts C),
    let Actions := RationalLeviWeyl A →* (Families (data C) ≃L[ℂ] Families (data C))
    (∃! ρ : Actions, H.Formula ρ) ∧ ∀ ρ : Actions, H.Formula ρ →
      ∀ f, f ∈ fixed (data C) ρ ↔ H.Compatible f

end Langlands.Endoscopy.Archimedean
