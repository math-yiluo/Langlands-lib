import Langlands.Endoscopy.Tempered.ResidualSpectrumStatement
import Langlands.Representation.Character.FiniteFamilyProof
import Langlands.Representation.Smooth.Admissibility.EquivalenceProof
import Langlands.Representation.Twist.AdmissibilityProof
import Langlands.Representation.Twist.SubquotientProof

/-! # Distribution characters and the determinant twist of a local spectrum -/

noncomputable section
open scoped Classical

namespace Langlands.Endoscopy.Tempered

open Langlands.Endoscopy.Classification HarmonicAnalysis Packet

universe u v w i g r o

namespace ResidualSpectrum

variable (L : LocalGroup.{g})

private theorem independent [L.haar.Regular] :
    LinearIndependent ℂ (LocalGroup.theta.{g,r} L) := by
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin s
  apply (linearIndependent_equiv e.symm).mp
  let a : Fin n → LocalGroup.Irr.{g,r} L := fun j => (e.symm j).val
  have hirr (j) : (L.model (a j)).IsIrreducible := (a j).val.exists_eq.choose_spec.choose
  refine Character.finiteFamilyLinearIndependence L.X L.haar n (fun j => L.model (a j))
    (fun j => (a j).property) hirr ?_
  intro j k hjk ⟨E⟩
  apply hjk
  apply e.symm.injective
  apply Subtype.ext
  apply Subtype.ext
  exact (a j).val.exists_eq.choose_spec.choose_spec.symm.trans
    ((SmoothRep.irreducibleIsoClass_eq_of_equiv (hirr j) (hirr k) E).trans
      (a k).val.exists_eq.choose_spec.choose_spec)

private theorem component_locallyConstant :
    IsLocallyConstant (fun z : L.X => if z ∈ L.identity then (0 : ZMod 2) else 1) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro z
  by_cases hz : z ∈ L.identity
  · refine ⟨L.identity, L.identity.isOpen, hz, fun y hy => ?_⟩
    simp [hz, show y ∈ L.identity from hy]
  · refine ⟨(L.identity : Set L.X)ᶜ, L.identity.isClosed.isOpen_compl, hz, fun y hy => ?_⟩
    simp [hz, show y ∉ L.identity from hy]

private theorem twist_model (χ : L.X →* ℂˣ) (hopen : IsOpen (χ.ker : Set L.X))
    (a : LocalGroup.Irr.{g,r} L) :
    ∃ b : LocalGroup.Irr.{g,r} L, Nonempty ((L.model b).representation.Equiv
      (twist χ (L.model a).representation)) := by
  have ha := (isAdmissible_twist_iff χ (L.model a).representation hopen).mpr a.property
  let A := SmoothRep.of (twist χ (L.model a).representation) ha.1
  have hi : A.IsIrreducible := (isIrreducible_twist_iff χ (L.model a).representation).mpr
    a.val.exists_eq.choose_spec.choose
  let c := SmoothRep.irreducibleIsoClass A hi
  -- Transport admissibility back from the actual twist to the chosen model of its class.
  obtain ⟨E⟩ := (SmoothRep.irreducibleIsoClass_eq_iff_nonempty_equiv
    c.exists_eq.choose_spec.choose hi).mp c.exists_eq.choose_spec.choose_spec
  exact ⟨⟨c, isAdmissible_of_equiv E.symm ha⟩, ⟨E⟩⟩

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
  (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K)

private theorem componentTests : B.S.ComponentTests (B.P x).group := by
  have hc : IsLocallyConstant (B.S.component (B.P x).group) :=
    component_locallyConstant (B.group x)
  constructor
  · intro f d
    refine ⟨hc.comp₂ (SchwartzBruhat.locallyConstant f)
      (fun c y => if c = d then y else 0), (SchwartzBruhat.hasCompactSupport f).mono ?_⟩
    intro z hz hzero
    apply hz
    change f.val z = 0 at hzero
    simp [hzero]
  · intro f f₁ f₂ h a
    have he : (f : SchwartzBruhat (B.group x).X) =
        (f₁ : SchwartzBruhat (B.group x).X) + (f₂ : SchwartzBruhat (B.group x).X) :=
      Subtype.ext (funext h)
    exact (congrArg ((B.group x).theta a) he).trans (map_add _ _ _)

end ResidualSpectrum

open ResidualSpectrum

/-- Full character independence, component restrictions and the twist realized by
actual admissible irreducible representations. -/
theorem residualSpectrum : ResidualSpectrumStatement.{u,v,w,i,g,r,o} := by
  intro W _ _ K B x hreg
  let L := B.group x
  have hLI := independent.{g,r} L
  refine ⟨hLI.map' (LinearMap.ltoFun ℂ (SchwartzBruhat L.X) ℂ ℂ)
    (LinearMap.ker_eq_bot.mpr fun _ _ h => LinearMap.ext (congrFun h)),
    componentTests B x, ?_⟩
  intro χ hχ
  have hopen : IsOpen (χ.ker : Set L.X) := by
    apply χ.ker.isOpen_of_openSubgroup (U := L.identity)
    intro z hz
    exact Units.ext ((hχ z).trans (ite_eq_left hz))
  have hsign (z : L.X) : (χ z : ℂ) = parityCharacter (B.S.component (B.P x).group z) := by
    rw [hχ]
    change _ = parityCharacter (if z ∈ L.identity then 0 else 1)
    by_cases hz : z ∈ L.identity <;> simp [L, hz, parityCharacter]
  have hloc : IsLocallyConstant (fun z => (χ z : ℂ)) := by
    rw [funext hsign]
    exact (component_locallyConstant L).comp parityCharacter
  choose t ht using twist_model.{g,r} L χ hopen
  have hweight (a : LocalGroup.Irr.{g,r} L) (f : SchwartzBruhat L.X) :
      L.theta (t a) f = L.theta a (Character.weightedTest χ hloc f) := by
    obtain ⟨E⟩ := ht a
    have htw := (isAdmissible_twist_iff χ (L.model a).representation hopen).mpr a.property
    unfold LocalGroup.theta
    rw [Character.distribution_eq_of_equiv L.haar (t a).property htw E]
    exact Character.distribution_twist_weightedTest L.haar _ a.property χ hloc htw f
  -- Weighting twice fixes every test, so independence recovers the original class.
  have hinv : Function.Involutive t := by
    intro a
    apply hLI.injective
    apply LinearMap.ext
    intro f
    rw [hweight, hweight]
    apply congrArg (L.theta a)
    apply Subtype.ext
    funext z
    simp only [Character.weightedTest_apply, hχ]
    split <;> simp
  refine ⟨⟨hinv.toPerm, hinv, ?_⟩, ht⟩
  intro a d f hf
  change L.theta (t a) f = parityCharacter d * L.theta a f
  have he : Character.weightedTest χ hloc f = parityCharacter d • (f : SchwartzBruhat L.X) := by
    apply Subtype.ext
    funext z
    change (χ z : ℂ) * f.val z = parityCharacter d * f.val z
    by_cases hz : B.S.component (B.P x).group z = d
    · rw [hsign, hz]
    · rw [hf z hz, mul_zero, mul_zero]
  rw [hweight, he, map_smul, smul_eq_mul]

end Langlands.Endoscopy.Tempered
