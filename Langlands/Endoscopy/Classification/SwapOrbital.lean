import Langlands.Endoscopy.Classification.LocalAubertInput
import Langlands.Endoscopy.SimultaneousTransfer.Centralizer
import Langlands.BaseChange.TwistedOrbitalEquiv
import Langlands.Analysis.Local.QuotientCompatibleScaling
import Langlands.TraceFormula.TwistedOrbitalConjugation

/-! # Haar normalization and orbital transport in twisted packet coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open MeasureTheory TraceFormula BaseChange QuotientIntegration SimultaneousTransfer
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace
universe u v w i g r o a b d h

namespace PrincipalCuts

/-- A single volume calibration on the receiving group. -/
def Calibrated {G : Type g} [TopologicalSpace G] [MeasurableSpace G]
    {H : Type h} [TopologicalSpace H] [MeasurableSpace H]
    (e : G → H) (μ : Measure G) (ν : Measure H) : Prop :=
  ∃ K : TopologicalSpace.PositiveCompacts H, μ (e ⁻¹' (K : Set H)) = ν K

theorem Calibrated.map_eq {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {e : G ≃ₜ* H} {μ : Measure G} [μ.IsHaarMeasure] {ν : Measure H} [ν.IsHaarMeasure]
    (h : Calibrated e μ ν) : Measure.map e μ = ν := by
  obtain ⟨K,hK⟩ := h
  have he := e.isHaarMeasure_map μ
  calc
    _ = (μ.map e) K • Measure.haarMeasure K := Measure.haarMeasure_unique _ K
    _ = ν K • Measure.haarMeasure K := by erw [Measure.map_apply e.continuous.measurable
      K.isCompact.measurableSet, hK]
    _ = ν := (Measure.haarMeasure_unique _ K).symm

variable {L : LocalGroup.{g}} {M : LocalGroup.{h}}
    {θ : MulAut L.X} {τ : MulAut M.X} {δ : L.X} {γ : M.X}

/-- The intrinsic unweighted orbit on the automorphism torsor is the twisted orbit. -/
theorem orbital_eq (m : OrbitMeasure L.haar (twistedCentralizer θ.toMonoidHom δ))
    (f : L.X → ℂ) : orbital (TwistedSpace.ofAut θ) δ
      (H := twistedCentralizer θ.toMonoidHom δ) (fun _ h => h) m 1 f =
      twistedOrbitalIntegral θ.toMonoidHom δ m.ν f := by
  have hw : twistedCentralizer θ.toMonoidHom δ ≤ (1 : L.X →* ℂˣ).ker := fun _ _ => rfl
  have eq : weightedOrbit (TwistedSpace.ofAut θ) δ
      (H := twistedCentralizer θ.toMonoidHom δ) (fun _ h => h) 1 f =
      twistedOrbitFunction θ.toMonoidHom δ f := by
    funext q
    induction q using Quotient.inductionOn with
    | h x =>
      unfold weightedOrbit
      rw [dite_eq_left hw, descend_mk, twistedOrbitFunction_mk]
      exact one_mul _
  unfold orbital twistedOrbitalIntegral
  rw [eq]

/-- Representatives can differ by conjugacy in the receiving coordinates.
The volume calibration is on the final centralizer, after both changes. -/
def SameOrbit (e : L.X ≃ₜ* M.X) (he : ∀ x, e (θ x) = τ (e x))
    (m : OrbitMeasure L.haar (twistedCentralizer θ.toMonoidHom δ))
    (n : OrbitMeasure M.haar (twistedCentralizer τ.toMonoidHom γ)) : Prop :=
  ∃ (x : M.X) (p : γ = twistedConj τ.toMonoidHom x (e δ)),
    Calibrated ((twistedCentralizerEquiv e θ.toMonoidHom τ.toMonoidHom he δ).trans
      (TraceFormula.twistedCentralizerConj τ.toMonoidHom x (e δ))) m.dh
      (p ▸ n : OrbitMeasure M.haar (twistedCentralizer τ.toMonoidHom
        (twistedConj τ.toMonoidHom x (e δ)))).dh

variable [SecondCountableTopology M.X]
variable {e : L.X ≃ₜ* M.X} {he : ∀ x, e (θ x) = τ (e x)}
    {m : OrbitMeasure L.haar (twistedCentralizer θ.toMonoidHom δ)}
    {n : OrbitMeasure M.haar (twistedCentralizer τ.toMonoidHom γ)}

theorem SameOrbit.integral (h : SameOrbit (L := L) (M := M) e he m n)
    (ha : Measure.map e L.haar = M.haar) (f : M.X → ℂ) :
    orbital (TwistedSpace.ofAut θ) δ (H := twistedCentralizer θ.toMonoidHom δ) (fun _ h => h) m 1 (f ∘ e) =
      orbital (TwistedSpace.ofAut τ) γ (H := twistedCentralizer τ.toMonoidHom γ) (fun _ h => h) n 1 f := by
  obtain ⟨x,rfl,hc⟩ := h
  let c := twistedCentralizerEquiv e θ.toMonoidHom τ.toMonoidHom he δ
  let q := twistedOrbitQuotientEquiv e θ.toMonoidHom τ.toMonoidHom he δ
  let d := TraceFormula.twistedCentralizerConj τ.toMonoidHom x (e δ)
  have := n.closed.locallyCompactSpace
  have : SecondCountableTopology (twistedCentralizer τ.toMonoidHom (twistedConj τ.toMonoidHom x (e δ))) :=
    inferInstanceAs (SecondCountableTopology (twistedCentralizer τ.toMonoidHom
      (twistedConj τ.toMonoidHom x (e δ)) : Set M.X))
  have hd : Measure.map d (Measure.map c m.dh) = n.dh := by
    erw [Measure.map_map d.continuous.measurable c.continuous.measurable]
    exact hc.map_eq
  let := isMulRightInvariant_map c m.dh
  have hq : IsCompatible _ M.haar (Measure.map c m.dh) (Measure.map q m.ν) := by
    rw [← ha]
    exact isCompatible_map_twistedOrbit e θ.toMonoidHom τ.toMonoidHom he δ
      L.haar m.dh m.ν m.compat
  have hr := isCompatible_twistedQuotientConj τ.toMonoidHom x (e δ)
    (Measure.map c m.dh) M.haar (Measure.map q m.ν) hq
  have hν := n.compat.smul_eq_smul n.closed hr (a := 1) (b := 1)
    (one_smul _ _).symm (hd.trans (one_smul _ _).symm)
  rw [one_smul, one_smul] at hν
  rw [orbital_eq (L := L), orbital_eq (L := M), ← hν]
  exact ((integrable_and_twistedOrbitalIntegral_map_equiv e θ.toMonoidHom τ.toMonoidHom
    he δ m.ν f).2).symm.trans (twistedOrbitalIntegral_twistedQuotientConj τ.toMonoidHom
      x (e δ) (Measure.map q m.ν) f).symm

end PrincipalCuts

namespace PacketTable.GLTransport
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x y : Key K} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p} {H : E.TopologicalData}
    (Y : GLTransport.{u,v,w,i,g,r,o,a,b,d} D y x H)

theorem sameHaar [SecondCountableTopology (D.gl y).glGroup.X]
    (h : PrincipalCuts.Calibrated Y.changeGL (D.gl x).glGroup.haar (D.gl y).glGroup.haar) :
    Y.SameHaar := h.map_eq

end PacketTable.GLTransport
end Langlands.Endoscopy.Classification
