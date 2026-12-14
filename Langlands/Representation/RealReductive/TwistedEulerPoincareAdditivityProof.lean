import Langlands.Representation.RealReductive.HilbertOrthogonalQuotientProof
import Langlands.Representation.RealReductive.LefschetzTraceTransfer
import Langlands.Representation.RealReductive.TwistedEulerPoincareAdditivityStatement
import Langlands.Representation.RealReductive.TwistedEulerPoincarePrincipleProof
import Langlands.Representation.RealReductive.TwistedTraceAdditivityProof

/-! # Additivity via the compact Lefschetz density -/

namespace Langlands.RealReductive

open Langlands.Analysis.OperatorIdeals
open scoped InnerProductSpace

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace
set_option autoImplicit false

universe u v w w₂

/-- The compact formula and additivity of twisted traces give the filtration step. -/
theorem twistedEulerPoincareAdditivity
    {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) : TwistedEulerPoincareAdditivityStatement.{u,v,w,w₂} R := by
  intro s hs θ hθ D hD F hdim ρF dF hF T hT hT₂ TK hTK
  dsimp only
  intro V hadm hlen I hI hI₂ S _ hS hIS hlenP hlenQ IK IP IQ hIK hIP hIQ
  let P := V.invariantSubspace S hS
  let Q := V.orthogonalQuotient S hS
  have hadmP := V.isAdmissibleLC_invariantSubspace S hS R.maximalCompact hadm
  have hadmQ := (hilbertOrthogonalQuotient R V S hS hadm).1
  obtain ⟨hp, hp₂⟩ := invariantSubspace_compression_twist V S hS θ I hI hI₂ hIS
  obtain ⟨hq, hq₂⟩ := orthogonalQuotient_compression_twist V S hS θ I hI hI₂ hIS
  have formula := twistedEulerPoincarePrinciple.{u,v,w,w₂} R s hs θ hθ D hD F hdim ρF dF hF
    T hT hT₂ TK hTK
  obtain ⟨c, hc, htc⟩ := formula V hadm _ _ (isHarishChandraModuleOf_harishChandra R _)
    hlen I (fun g => ContinuousLinearMap.ext (hI g)) (ContinuousLinearMap.ext hI₂) IK hIK
  obtain ⟨a, ha, hta⟩ := formula P hadmP _ _ (isHarishChandraModuleOf_harishChandra R _)
    hlenP (orthogonalCompression S I) (fun g => ContinuousLinearMap.ext (hp g))
    (ContinuousLinearMap.ext hp₂) IP hIP
  obtain ⟨b, hb, htb⟩ := formula Q hadmQ _ _ (isHarishChandraModuleOf_harishChandra R _)
    hlenQ (orthogonalCompression Sᗮ I) (fun g => ContinuousLinearMap.ext (hq g))
    (ContinuousLinearMap.ext hq₂) IQ hIQ
  obtain ⟨a', b', ha', hb', heq⟩ := twistedTraceAdditivity R.maximalCompact R.maximalCompactHaar
    (R.lefschetzDensity F T D) V.action I S (fun g x => hS g x x.property)
    (fun x => hIS x x.property) P.action Q.action (V.invariantSubspace_action_eq_compression S hS)
    (V.orthogonalQuotient_action S hS) c htc
  rw [HasTwistedTraceOn.unique (V := P) ha' hta, HasTwistedTraceOn.unique (V := Q) hb' htb] at heq
  exact ⟨a, b, ha, hb, heq ▸ hc⟩

end Langlands.RealReductive
