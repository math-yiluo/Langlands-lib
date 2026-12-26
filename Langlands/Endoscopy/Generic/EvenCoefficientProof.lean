import Langlands.Endoscopy.Generic.EvenCoefficient
import Langlands.Endoscopy.Generic.EvenFiltrationProof
import Langlands.Endoscopy.Generic.ClassicalPatchProof
import Langlands.Endoscopy.Generic.ClassicalGermsProof
import Langlands.Endoscopy.Tempered.EvenHoweProof
import Langlands.Endoscopy.Generic.EvenActionProof

/-! # Normalizing the regular coefficient at the even orthogonal half-shift -/

noncomputable section
open scoped Topology NNReal
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation MeasureTheory Tempered Whittaker
open EvenOrthogonal EvenShift
universe i v

set_option maxHeartbeats 2000000 in
theorem evenCoefficient : EvenCoefficientStatement.{i,v} := by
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
  obtain ⟨_, _, _, _, _, hact, hcomm, _, _, _, _, hi, _, hq, hprep⟩ :=
    classicalGerms.{i,v,0,0}.1 T m d c (r • μ)
  obtain ⟨R, hR⟩ := hq x hnil
  obtain ⟨D', hD, _, hp⟩ := hpatch x hnil hnz
  have hDd : D' = D := LinearMap.ext fun z => Subtype.ext ((hD z).trans (hd z).symm)
  subst D'
  refine ⟨x, L, hx, ho, hlc, ?_⟩
  intro J _ _ _ db _ C w hC hcentral
  obtain ⟨hpos, _, A, _, hAx, hw, _, hQR, hframe, hP⟩ :=
    hp L R db C w ho hlc hR hC hcentral
  let hB := isSelfDualBicharacter_pairingCharacter ψ hs hn
  let B := hB.annihilator (L : Set Y)
  have hW := hLat (r • μ) dY A.integral (2*m*(m+1)) hvol
    (hP B (fun k => s ^ k) (hB.isOpen_annihilator hlc)
      (hB.isCompact_annihilator_compactOpen L ho hlc) hmatch ht)
  refine ⟨hpos, A, hAx, hw, hframe, hs, hn, he, h₁, hW, ?_⟩
  intro I π
  obtain ⟨O, hO, a₀, X, b, f, D₀, hX, _, hf, hdim, hreg, _, hexpansion⟩ :=
    hprep x A.integral ⟨hnil, hnz, hneg⟩ hQR I
  obtain ⟨c₀, c', hc, hr, hl, hfbr, horb, hinv, ha⟩ :=
    hexpansion ψ dY π e he h₁ (fun k => s ^ k) hexp ht
      (fun j Q hQ => evenHowe F m d e β he h₁ hexp hi (r • μ) ψ hs hn dY
        (fun k => s ^ k) (π.rep j) (π.adm j) Q ht (π.irr j) hQ)
  refine ⟨O, hO, a₀, X, b, f, D₀.withCoefficients c₀ c', hc, hr, hl, hX, hreg, hdim, hf,
    hfbr, horb, hinv, ?_⟩
  intro hmult
  refine ha a₀ U χ ⟨?_, hmult⟩
  change WhittakerLattices.{0,0,0,0} (r • μ) U χ ψ hs hn dY e (X a₀) (D₀.regular a₀) D₀.dim
  rw [hX, hreg, hdim]
  exact hW

end Langlands.Endoscopy.Generic
