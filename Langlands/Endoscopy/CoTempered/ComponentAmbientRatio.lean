import Langlands.Representation.Geometric.GeneralIntersections
import Langlands.Endoscopy.CoTempered.ComponentRadical
import Langlands.Representation.Induction.SplitStagesAmbientHaar

/-! # Ambient normalizer characters for the stable cell -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
namespace Langlands.Endoscopy.CoTempered.ComponentEuler.Support.StableCell
open Langlands.Aubert.Twisted Langlands.Aubert.General Induction Geometric MeasureTheory
open scoped NNReal
universe g i

section Ambient
variable {A : Type g} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [LocallyCompactSpace A] {P M U : Subgroup A} (d : IsSemidirectDecomposition P M U)
    (Z : Subgroup P) (hk : d.projection.ker ≤ Z)
    (F : Subgroup A) (hU : IsClosed (U : Set A)) (hF : IsClosed (F : Set A))
    (S : Subgroup P) (he : S = (P ⊓ F : Subgroup A).subgroupOf P)
    (hs : ∀ l : Z.comap (Subgroup.inclusion d.levi_le), Subgroup.inclusion d.levi_le l.val ∈ S)
    (hc : IsClosed (S.subgroupOf Z : Set Z))

local notation "j" => Subgroup.inclusion (IsSemidirectDecomposition.levi_le d)
local notation "r" => splitStagesRetraction (IsSemidirectDecomposition.projection d) j
  (fun l => IsSemidirectDecomposition.projection_levi d l) Z hk
local notation "N" => MonoidHom.ker r
local notation "I" => Subgroup.comap (Subgroup.subtype N) (Subgroup.subgroupOf S Z)

local instance : MeasurableSpace N := borel (N)
local instance : BorelSpace N := ⟨rfl⟩
local instance : MeasurableSpace I := borel (I)
local instance : BorelSpace I := ⟨rfl⟩

include he in
private theorem ambient_ratio [hN : LocallyCompactSpace N] (l : Z.comap j) (hl : l.val.val ∈ F) :
    Jacquet.complexCharacter (splitKernelHaarRatio r ((j).subgroupComap Z) (S.subgroupOf Z) hs hc) l =
      Jacquet.complexCharacter (HaarModulus.closedRestrictCharacter U hU M d.levi_le_normalizer) l.val /
      Jacquet.complexCharacter (HaarModulus.closedNormalizerCharacter (U ⊓ F) (hU.inter hF))
        ⟨l.val.val, splitStagesAmbient_normalizes d F ⟨l.val.property, hl⟩⟩ := by
  subst S
  apply Units.ext
  rw [Jacquet.complexCharacter_apply, splitStagesAmbientHaarRatio_apply d Z hk F hU hF hs hc l]
  simp only [Units.val_div_eq_div_val, Jacquet.complexCharacter_apply, NNReal.coe_div, Complex.ofReal_div]
end Ambient

variable {G : Type g} [Group G] [TopologicalSpace G] {H : Subgroup G}
    [LocallyCompactSpace H] [NonarchimedeanGroup H] [T2Space H] {ι : Type i} [LinearOrder ι]
    {D : IndexTwo H} {C : IndexTwo.TerminalData D ι} {s : Finset ι}
    {Q : Subgroup H} {w : H} (c : StableCell C s Q w)
    {R : Subgroup H} (hR : R ≤ C.P s)
    (hJ : ∀ x : C.P s, x.val ∈ R ↔ (C.dec s).projection x ∈ orbitStabilizer Q (C.M s) w)

/-- The inducing subgroup conjugated into the target coordinates. -/
abbrev conjugateSource (Q : Subgroup H) (w : H) : Subgroup H :=
  Geometric.General.conjugate Q w

include c in
omit [T2Space H] in
theorem closed_conjugateSource : IsClosed (conjugateSource Q w : Set H) :=
  Geometric.General.isClosed_conjugate Q w c.hcQ

local notation "F" => conjugateSource Q w
local notation "δ" => Jacquet.complexCharacter
  (HaarModulus.closedRestrictCharacter (C.U s) (C.closed s) (C.M s)
    (IsSemidirectDecomposition.levi_le_normalizer (C.dec s)))
local notation "ε" => Jacquet.complexCharacter
  (HaarModulus.closedNormalizerCharacter (C.U s ⊓ F) (IsClosed.inter (C.closed s) c.closed_conjugateSource))

private theorem character_eq_ambient [LocallyCompactSpace (C.P s)] (l : c.diagram.J)
    (hl : l.val.val ∈ F) :
    c.diagram.character l = δ l.val / ε
      ⟨l.val.val, splitStagesAmbient_normalizes (C.dec s) F ⟨l.val.property, hl⟩⟩ := by
  let : LocallyCompactSpace c.diagram.P := c.diagram.hP.locallyCompactSpace
  have hn : IsClosed (c.diagram.N : Set c.diagram.P) := isClosed_singleton.preimage
    (continuous_splitStagesRetraction c.diagram.r c.diagram.s c.diagram.rs
      c.diagram.P c.diagram.hker c.diagram.hr)
  have he : c.diagram.H = (C.P s ⊓ F : Subgroup H).subgroupOf (C.P s) :=
    Subgroup.ext fun x => ⟨fun h => ⟨x.property, h⟩, fun h => h.2⟩
  exact ambient_ratio (hN := hn.locallyCompactSpace) (C.dec s) c.diagram.P c.diagram.hker F (C.closed s)
    c.closed_conjugateSource c.diagram.H he c.diagram.hsH
    (c.diagram.hH.preimage (continuous_subtype_val : Continuous c.diagram.P.subtype)) l hl

/-- On the common Levi, the fibre factor is the modulus of the target radical
divided by the modulus of its intersection with the conjugated source. -/
theorem ratio_eq_ambient (x : R) (hm : x.val ∈ C.M s) (hx : x.val ∈ F) :
    c.ratio hR hJ x = δ ⟨x.val, hm⟩ / ε
      ⟨x.val, splitStagesAmbient_normalizes (C.dec s) F ⟨hm, hx⟩⟩ := by
  let : LocallyCompactSpace (C.P s) := c.hcP.locallyCompactSpace
  let l : c.diagram.J := splitStagesProjection hR (C.dec s).projection
    (fun y => (hJ y).trans (c.mem_J _).symm) x
  have e : l.val = ⟨x.val, hm⟩ := (C.dec s).projection_levi ⟨x.val, hm⟩
  have e' : l.val.val = x.val := congrArg (fun m : C.M s => m.val) e
  have hl : l.val.val ∈ F := by rw [e]; exact hx
  change c.diagram.character l = _
  exact (c.character_eq_ambient l hl).trans
    (congrArg₂ (· / ·) (congrArg δ e) (congrArg ε (Subtype.ext e')))

end Langlands.Endoscopy.CoTempered.ComponentEuler.Support.StableCell
