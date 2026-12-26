import Langlands.Endoscopy.Generic.MatchedFrames
import Langlands.Endoscopy.Generic.EvenFiltrationProof
import Langlands.Endoscopy.Generic.UnitaryFiltrationProof
import Langlands.Endoscopy.Generic.ClassicalPatchProof
import Langlands.Endoscopy.Generic.ClassicalGermsProof
import Langlands.Endoscopy.Generic.EvenActionProof
import Langlands.Endoscopy.Generic.UnitaryActionProof

/-! # Matching the polar lattice and the orbital normalization -/
noncomputable section
open scoped Topology NNReal
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation MeasureTheory Tempered Whittaker

private theorem scale_one {F Y : Type} [Field F] [AddCommGroup Y] [Module F Y]
    (L : AddSubgroup Y) : scaledSubgroup L (1 : Fˣ) = L := by
  ext y
  change (1 : Fˣ)⁻¹ • y ∈ L ↔ y ∈ L
  rw [inv_one, one_smul]

open EvenOrthogonal EvenShift in
set_option maxHeartbeats 1400000 in
private theorem matchedEven : EvenMatchedFrames := by
  intro p _ K T F m d G Y U
  let _ := T.topology
  let _ := T.valuativeRel
  let _ := T.localField
  let _ : CharZero F := Algebra.charZero_of_charZero (Padic p) K.Carrier
  let _ : T2Space F := t2Space_of_finiteDimensional F F
  let _ := evenLinearAdjoint m d
  intro _ _ _ _ _ μ _ _ _ dY e he h₁ hexp
  obtain ⟨r, hr, hμ, hvol, hpatch⟩ := (classicalPatch F).1 m d μ dY.measure e he h₁ hexp
  have hun := (evenAction F m d).2.2.2.2.2 (r • μ)
  refine ⟨r, hμ, hr, hun, hvol, ?_⟩
  intro ψ c
  let β := (c : F) • lieTrace m d
  let χ := evenWhittaker m d ψ c
  obtain ⟨_, _, x, D, L, s, hs, hn, hx, hnil, hnz, hneg, hd, ho, hlc, hmatch, ht, hLat⟩ :=
    evenFiltration.{0} F m d ψ c e he h₁ hexp
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hq, _⟩ :=
    classicalGerms.{0,0,0,0}.1 T m d c (r • μ)
  obtain ⟨R, hR⟩ := hq x hnil
  obtain ⟨D', hD, hrank, hp⟩ := hpatch x hnil hnz
  have hDd : D' = D := LinearMap.ext fun z => Subtype.ext ((hD z).trans (hd z).symm)
  subst D'
  refine ⟨x, L, hs, hn, hx, hnil, hnz, hneg, ho, hlc, ?_, ?_⟩
  · intro E hE
    have eq : E = D := LinearMap.ext fun y => Subtype.ext ((hE y).trans (hd y).symm)
    subst E
    refine ⟨hrank, fun y => ?_⟩
    have h := hmatch 1 y
    rw [scale_one, scale_one] at h
    exact h
  intro J _ _ _ db _ C w hC hcentral
  obtain ⟨hpos, _, A, _, hAx, hw, _, hQR, hframe, hP⟩ :=
    hp L R db C w ho hlc hR hC hcentral
  let hB := isSelfDualBicharacter_pairingCharacter ψ hs hn
  let B := hB.annihilator (L : Set Y)
  have hW := hLat (r • μ) dY A.integral (2*m*(m+1)) hvol
    (hP B (fun k => s ^ k) (hB.isOpen_annihilator hlc)
      (hB.isCompact_annihilator_compactOpen L ho hlc) hmatch ht)
  exact ⟨hpos, A, hAx, hw, hframe, hQR, hW⟩

open UnitaryRegular QuasiSplitUnitary TraceCartan GeneralLinear in
set_option maxHeartbeats 1400000 in
private theorem matchedUnitary : UnitaryMatchedFrames := by
  intro F _ _ _ _ _ a _ n
  let := LocalGalois.localNormedField F
  let := LocalField.FiniteExtension.normedField F (Extension a)
  let := LocalField.FiniteExtension.normedAlgebra F (Extension a)
  let : IsModuleTopology F (Extension a) := isModuleTopologyOfFiniteDimensional
  intro G Y U
  let := unitaryLinearAdjoint a (n+1)
  intro _ _ _ _ _ μ _ _ _ dY e he h₁ hexp
  obtain ⟨r, hr, hμ, hvol, hpatch⟩ := (classicalPatch F).2 a n μ dY.measure e he h₁ hexp
  have hun := (unitaryAction F a (n+1)).2.2.2.2.2 (r • μ)
  refine ⟨r, hμ, hr, hun, hvol, ?_⟩
  intro ψ c
  let β := (c : F) • lieTrace a (n+1)
  let χ := unitaryWhittaker (conjugation a) n ψ c
  obtain ⟨_, _, x, d, L, s, hs, hn, hx, hnil, hnz, hd, ho, hlc, hmatch, ht, hLat⟩ :=
    unitaryFiltration F a n ψ c e he h₁ hexp
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hq, _⟩ :=
    classicalGerms.{0,0,0,0}.2 F a n c (r • μ)
  obtain ⟨R, hR⟩ := hq x hnil
  obtain ⟨D, hD, hrank, hp⟩ := hpatch x hnil hnz
  have hDd : D = d := LinearMap.ext fun z => Subtype.ext ((hD z).trans (hd z).symm)
  subst D
  refine ⟨x, L, hs, hn, hx, hnil, hnz, ho, hlc, ?_, ?_⟩
  · intro E hE
    have eq : E = d := LinearMap.ext fun y => Subtype.ext ((hE y).trans (hd y).symm)
    subst E
    refine ⟨hrank, fun y => ?_⟩
    have h := hmatch 1 y
    rw [scale_one, scale_one] at h
    exact h
  intro J _ _ _ db _ C w hC hcentral
  obtain ⟨hpos, _, T, _, hTx, hw, _, hQR, hframe, hP⟩ :=
    hp L R db C w ho hlc hR hC hcentral
  let hB := isSelfDualBicharacter_pairingCharacter ψ hs hn
  let B := hB.annihilator (L : Set Y)
  have hW := hLat (r • μ) dY T.integral ((n+1)*n) hvol
    (hP B (fun k => s ^ k) (hB.isOpen_annihilator hlc)
      (hB.isCompact_annihilator_compactOpen L ho hlc) hmatch ht)
  exact ⟨hpos, T, hTx, hw, hframe, hQR, hW⟩

/-- One polar lattice serves the commutator identity, the centralizer volume
ratio and the Whittaker lattices, for both classical series. -/
theorem matchedFrames : MatchedFramesStatement := ⟨matchedEven, matchedUnitary⟩

end Langlands.Endoscopy.Generic
