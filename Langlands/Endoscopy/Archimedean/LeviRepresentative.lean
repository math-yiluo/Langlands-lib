import Langlands.Endoscopy.Archimedean.AmbientLift
import Langlands.Endoscopy.Archimedean.InducedTraceFamily

/-! # Weyl transport of normalized Levi representatives -/

noncomputable section
open Langlands.RealReductive

namespace Langlands.Endoscopy.Archimedean

universe u v w d k y

namespace LeviTraceData

variable {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {X : Type v}
  {R : RealReductiveGroup 𝔸 G} {B : TwistedSpace G X} {ω : G →* ℂ}
  {I J : Type k} (C : LeviTraceData.{u,v,w,d,k,y} R B ω I)
  (D : LeviTraceData.{u,v,w,d,k,y} R B ω J)

/-- Conjugation by `g` carries the first full Levi subgroup onto the second. -/
def MovesLevi (g : G) : Prop :=
  ∀ x : G, g * x * g⁻¹ ∈ D.S.P.leviSubgroup ↔ x ∈ C.S.P.leviSubgroup

/-- After conjugating by `g`, a conjugation internal to the target Levi
may be needed to reach its chosen representative with the specified phase. -/
def Takes (g : G) (i : I) (j : J) (z : Circle) : Prop :=
  ∃ t : D.S.P.leviSubgroup, NormalizerLift.Carries B ω C.embed D.embed (t.val * g)
    (C.S.sectionData.rep i).val ((D.S.sectionData.rep j).val.phase z)

end LeviTraceData

/-- The normalized index and the phase are forced by the transporter
modulo the target Levi. Transport in both directions gives a bijection. -/
def LeviRepresentativeStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {X : Type v}
    {R : RealReductiveGroup 𝔸 G} {B : TwistedSpace G X} {ω : G →* ℂ}
    {I : Type k} (C : LeviTraceData.{u,v,w,d,k,y} R B ω I),
    (∀ i, C.Takes C 1 i i 1) ∧
    ∀ {J : Type k} (D : LeviTraceData.{u,v,w,d,k,y} R B ω J) (g : G),
    (∀ i j z, C.Takes D g i j z →
      (∀ f, f * g⁻¹ ∈ D.S.P.leviSubgroup → C.Takes D f i j z) ∧
      (∀ j' z', C.Takes D g i j' z' → j = j' ∧ z = z') ∧
      ∀ {K : Type k} (E : LeviTraceData.{u,v,w,d,k,y} R B ω K) (h : G),
        D.MovesLevi E h → ∀ k t, D.Takes E h j k t → C.Takes E (h * g) i k (z * t)) ∧
    (C.MovesLevi D g → (∀ i, ∃ j z, C.Takes D g i j z) →
      (∀ j, ∃ i z, D.Takes C g⁻¹ j i z) →
      ∃ e : I ≃ J, ∃ c : I → Circle, ∀ i j z, C.Takes D g i j z ↔ e i = j ∧ c i = z)

end Langlands.Endoscopy.Archimedean
