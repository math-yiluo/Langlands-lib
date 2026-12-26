import Langlands.Endoscopy.Generic.UnitaryCoefficient
import Langlands.Endoscopy.Generic.UnitaryFiltrationProof
import Langlands.Endoscopy.Generic.ClassicalPatchProof
import Langlands.Endoscopy.Generic.ClassicalGermsProof
import Langlands.Endoscopy.Tempered.UnitaryHoweProof
import Langlands.Endoscopy.Generic.UnitaryActionProof

/-! # Regular coefficients from the unitary exponential chart -/

noncomputable section
open scoped Topology NNReal
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation MeasureTheory Tempered Whittaker
open UnitaryRegular QuasiSplitUnitary TraceCartan GeneralLinear
universe i v

set_option maxHeartbeats 2000000 in
theorem unitaryCoefficient : UnitaryCoefficientStatement.{i,v} := by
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
  obtain ⟨_, _, _, _, _, hact, hcomm, _, _, _, _, hi, _, hq, hprep⟩ :=
    classicalGerms.{i,v,0,0}.2 F a n c (r • μ)
  obtain ⟨R, hR⟩ := hq x hnil
  obtain ⟨D, hD, _, hp⟩ := hpatch x hnil hnz
  have hDd : D = d := LinearMap.ext fun z => Subtype.ext ((hD z).trans (hd z).symm)
  subst D
  refine ⟨x, L, hx, ho, hlc, ?_⟩
  intro J _ _ _ db _ C w hC hcentral
  obtain ⟨hpos, _, T, _, hTx, hw, _, hQR, hframe, hP⟩ :=
    hp L R db C w ho hlc hR hC hcentral
  let hB := isSelfDualBicharacter_pairingCharacter ψ hs hn
  let B := hB.annihilator (L : Set Y)
  have hW := hLat (r • μ) dY T.integral ((n+1)*n) hvol
    (hP B (fun k => s ^ k) (hB.isOpen_annihilator hlc)
      (hB.isCompact_annihilator_compactOpen L ho hlc) hmatch ht)
  refine ⟨hpos, T, hTx, hw, hframe, hs, hn, he, h₁, hW, ?_⟩
  intro I π
  obtain ⟨O, hO, a₀, X, b, f, D, hX, _, hf, hdim, hreg, _, hexpansion⟩ :=
    hprep x T.integral ⟨hnil, hnz, fun _ => 1, fun _ => one_ne_zero, hx⟩ hQR I
  obtain ⟨c₀, c', hc, hr, hl, hfbr, horb, hinv, ha⟩ :=
    hexpansion ψ dY π e he h₁ (fun k => s ^ k) hexp ht
      (fun j Q hQ => unitaryHowe F a (n+1) e β he h₁ hexp hi (r • μ) ψ hs hn dY
        (fun k => s ^ k) (π.rep j) (π.adm j) Q ht (π.irr j) hQ)
  refine ⟨O, hO, a₀, X, b, f, D.withCoefficients c₀ c', hc, hr, hl, hX, hreg, hdim, hf,
    hfbr, horb, hinv, ?_⟩
  intro hmult
  refine ha a₀ U χ ⟨?_, hmult⟩
  change WhittakerLattices.{0,0,0,0} (r • μ) U χ ψ hs hn dY e (X a₀) (D.regular a₀) D.dim
  rw [hX, hreg, hdim]
  exact hW

end Langlands.Endoscopy.Generic
