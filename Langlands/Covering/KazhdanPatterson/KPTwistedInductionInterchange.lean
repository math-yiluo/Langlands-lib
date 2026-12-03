import Langlands.Representation.Induction.SmoothSplitStages
import Langlands.Representation.Induction.CharacterTwistProof

/-! # Induction in stages with twisted covariance on an intermediate group -/

noncomputable section

namespace Langlands.Induction

universe uG uL uV

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {L : Type uL} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {Q P : Subgroup G} {H : Subgroup L} (hQP : Q ≤ P) (p : P →* L)
  (hQ : ∀ x : P, (x : G) ∈ Q ↔ p x ∈ H) (hp : Continuous p)
  (s : L →* P) (hs : Continuous s) (hps : ∀ l, p (s l) = l)
  (ρ : Representation ℂ H V)

local notation "I" => Q.subgroupOf P
local notation "ι" => MulEquiv.toMonoidHom (Subgroup.subgroupOfEquivOfLe hQP)
local notation "ρQ" => ρ.comp (splitStagesProjection hQP p hQ)
local notation "ρI" => MonoidHom.comp ρQ ι
local notation "ρP" => MonoidHom.comp (smoothInduced H ρ) p

private def inflatedInductionEquiv : (smoothInduced I ρI).Equiv ρP := by
  have hker : p.ker ≤ I := by
    intro x hx
    apply (hQ x).mpr
    rw [show p x = 1 from hx]
    exact H.one_mem
  have htriv (x : I) (hx : p (x : P) = 1) (v : V) : ρI x v = v := by
    change ρ (splitStagesProjection hQP p hQ (ι x)) v = v
    rw [show splitStagesProjection hQP p hQ (ι x) = 1 from Subtype.ext hx, map_one]
    rfl
  have hcomap : (I).comap s = H := by
    ext x
    exact (hQ (s x)).trans (by rw [hps x])
  let h := MulEquiv.subgroupCongr hcomap
  have he : (ρI).comp (s.subgroupComap I) = ρ.comp h.toMonoidHom := by
    apply MonoidHom.ext
    intro x
    change ρ (splitStagesProjection hQP p hQ (ι (s.subgroupComap I x))) = ρ (h x)
    exact congrArg ρ (Subtype.ext (hps (x : L)))
  let a := smoothSplitQuotientEquiv p hp s hs hps I hker ρI htriv
  let b := (smoothInducedEquiv ((I).comap s) (equivOfRepresentationEq he)).trans
    (Geometric.smoothInducedSubgroupCongr ((I).comap s) H hcomap ρ)
  exact a.trans (Representation.Equiv.mk b.toLinearEquiv (fun g => b.isIntertwining' (p g)))

variable (χ : SmoothCharacter ℂ P)

local notation "ρQχ" => twist (χ.toMonoidHom.comp (Subgroup.inclusion hQP)) ρQ

/-- Inflating an inner induction through a split projection and applying a smooth character to
its covariance gives the direct induction with the restricted character. -/
def smoothTwistedSplitStagesEquiv :
    (smoothInduced P (twist χ.toMonoidHom ρP)).Equiv (smoothInduced Q ρQχ) := by
  let a := inflatedInductionEquiv hQP p hQ hp s hs hps ρ
  let b := (Langlands.twistEquiv χ.toMonoidHom a.symm).trans
    (smoothInductionTwistEquiv I χ ρI)
  exact (smoothInducedEquiv P b).trans (smoothStagesEquiv Q P hQP ρQχ)

/-- The two intermediate inductions from the same intersection can be interchanged. On the
parabolic side the covariance is the inflation of smooth induction through the split projection
and the twist by the half character. -/
def smoothTwistedSplitStagesInterchange (K : Subgroup G) (hQK : Q ≤ K) :
    (smoothInduced P (twist χ.toMonoidHom ρP)).Equiv
      (smoothInduced K (smoothInduced (Q.subgroupOf K)
        ((ρQχ).comp (Subgroup.subgroupOfEquivOfLe hQK).toMonoidHom))) :=
  (smoothTwistedSplitStagesEquiv hQP p hQ hp s hs hps ρ χ).trans
    (smoothStagesEquiv Q K hQK ρQχ).symm

end Langlands.Induction
