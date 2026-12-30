import Langlands.Endoscopy.Archimedean.LeviRepresentative
import Langlands.Endoscopy.Archimedean.PaleyWienerTranslation
import Langlands.Endoscopy.Archimedean.PaleyWienerChange

/-! # Action on the Paley–Wiener product from transport of Levi data -/

noncomputable section
open Langlands.RealReductive

namespace Langlands.Endoscopy.Archimedean

open PW PW.Levi

universe u v w d k y l z x

namespace LeviTraceData

variable {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {X : Type v}
  {R : RealReductiveGroup 𝔸 G} {B : TwistedSpace G X} {ω : G →* ℂ}
  {L : Type l} {J : L → Type k} (C : ∀ a, LeviTraceData.{u,v,w,d,k,y} R B ω (J a))

/-- The disjoint union of the complexified split duals in chosen coordinates. -/
abbrev SplitPoints := Σ a, Parameter (C a).dim

/-- Transport data in pullback order. The element `rep s` represents the
inverse Weyl element. The identity and product need only agree modulo
the final Levi. No action on spaces of functions is part of the data. -/
structure WeylTransport (W : Type z) [Group W] where
  rep : W → G
  move : W → L → L
  arg : ∀ s a, Parameter (C a).dim ≃ₗᵢ[ℂ] Parameter (C (move s a)).dim
  real_norm : ∀ s a t, ‖realPart (arg s a t)‖ = ‖realPart t‖
  one_point : ∀ a t, (⟨move 1 a, arg 1 a t⟩ : SplitPoints C) = ⟨a, t⟩
  mul_point : ∀ s r a t, (⟨move (s * r) a, arg (s * r) a t⟩ : SplitPoints C) =
    ⟨move r (move s a), arg r (move s a) (arg s a t)⟩
  one_mem : ∀ a, rep 1 ∈ (C a).S.P.leviSubgroup
  mul_mem : ∀ s r a, rep (s * r) * (rep r * rep s)⁻¹ ∈ (C (move r (move s a))).S.P.leviSubgroup
  moves : ∀ s a, (C a).MovesLevi (C (move s a)) (rep s)
  total : ∀ s a i, ∃ j c, (C a).Takes (C (move s a)) (rep s) i j c
  size_eq : ∀ s a i j c, (C a).Takes (C (move s a)) (rep s) i j c →
    (data C (move s a)).size j = (data C a).size i

variable {C} {W : Type z} [Group W] (A : WeylTransport C W)

/-- Pullback followed by the phase dictated by the lifted representative. -/
def WeylTransport.HasFormula (ρ : W →* (Families (data C) ≃L[ℂ] Families (data C))) : Prop :=
  ∀ s f a i j c, (C a).Takes (C (A.move s a)) (A.rep s) i j c →
    ∀ t, (data C a).read (ρ s f a) i t =
      (c : ℂ) * (data C (A.move s a)).read (f (A.move s a)) j (A.arg s a t)

end LeviTraceData

open LeviTraceData

/-- The pullback formula gives a unique continuous linear action. One can
test invariance on the imaginary axes. Labels respected by transport give
an action preserving the corresponding spectral types. -/
def LeviWeylActionStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {X : Type v}
    {R : RealReductiveGroup 𝔸 G} {B : TwistedSpace G X} {ω : G →* ℂ}
    {L : Type l} {J : L → Type k} (C : ∀ a, LeviTraceData.{u,v,w,d,k,y} R B ω (J a))
    {W : Type z} [Group W] (A : WeylTransport C W),
    let P := data C
    let Actions := W →* (Families P ≃L[ℂ] Families P)
    (∃! ρ : Actions, A.HasFormula ρ) ∧
    ∀ ρ : Actions, A.HasFormula ρ →
      (∀ f : Families P, f ∈ fixed P ρ ↔
        ∀ s a i j c, (C a).Takes (C (A.move s a)) (A.rep s) i j c →
        ∀ t : imaginary (C a).dim, (P a).read (f a) i t.val =
          (c : ℂ) * (P (A.move s a)).read (f (A.move s a)) j (A.arg s a t.val)) ∧
      ∀ {Y : Type x} (μ : ∀ a, J a → Y),
        (∀ s a i j c, (C a).Takes (C (A.move s a)) (A.rep s) i j c → μ (A.move s a) j = μ a i) →
        ∀ s, PreservesTypes P μ (ρ s)

end Langlands.Endoscopy.Archimedean
