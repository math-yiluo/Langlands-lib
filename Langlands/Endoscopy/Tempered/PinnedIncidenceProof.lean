import Langlands.Endoscopy.Tempered.PinnedIncidenceStatement
import Langlands.Endoscopy.Tempered.GradedIncidenceProof
import Langlands.Endoscopy.Generic.EvenActionProof
import Langlands.Endoscopy.Generic.UnitaryActionProof
import Langlands.Endoscopy.Generic.AdjointChartProof
import Langlands.Endoscopy.Generic.EvenDirectionsProof
import Langlands.Endoscopy.Generic.EvenProjectionProof
import Langlands.Endoscopy.Generic.SignedDirectionsProof
import Langlands.Endoscopy.Generic.UnitaryProjectionProof

/-! # Applying the triangular test to the opposite shifts -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Generic EvenShift HarmonicAnalysis QuasiSplitUnitary TraceCartan GeneralLinear
open scoped Matrix.Norms.Elementwise

set_option maxHeartbeats 2300000 in
theorem pinnedIncidence : PinnedIncidenceStatement := by
  constructor
  · intro F _ _ _ _ _ _ m d G
    let _ := evenAdjoint m d
    intro x X s hx hs
    obtain ⟨_, _, _, _, hcomm, _⟩ := evenAction F m d
    obtain ⟨hsym, hnd, hinv, ⟨e, he, he0, hexp⟩, _⟩ := (adjointChart F 1).1 m d
    obtain ⟨z, _, D, q, hz, _, _, _, _, hd, hq, _, _, _, hsk, _, hk, _⟩ :=
      evenProjection.{0} F m d 1
    obtain ⟨u, hu, _, _, _, hl, _⟩ := evenShift.{0} F m d
    obtain ⟨a, ha, _⟩ := evenDirections F m d
    have hzx : z = x := Subtype.ext (hz.trans hx.symm)
    have hux : u = x := Subtype.ext (hu.trans hx.symm)
    subst z u
    refine gradedIncidence G (EvenOrthogonal.lieSpace m d) e x D
      ((1 : Fˣ).val • EvenOrthogonal.lieTrace m d) level a s he he0 hexp (fun _ _ => rfl)
      hd hnd.1 hinv ?_ (fun t y i j => ha t y.val i j) hl ?_ hs X
    · intro y w
      rw [hsym.eq y (D w), hsk w y]
    · intro y hy i j hij
      have H := hq y i j
      rw [hk y hy, ite_eq_left hij] at H
      exact H.symm
  · intro F _ _ _ _ _ a _ n
    let := LocalGalois.localNormedField F
    let := LocalGalois.localNormedField_complete F
    let := LocalGalois.localNormedField_ultrametric F
    let E := Extension a
    let := LocalField.FiniteExtension.normedField F E
    let := LocalField.FiniteExtension.normedAlgebra F E
    let := LocalField.FiniteExtension.ultrametric F E
    let := LocalField.FiniteExtension.valuativeRel F E
    let := LocalField.FiniteExtension.isLocalField F E
    let : CompleteSpace E := FiniteDimensional.complete F E
    let : IsModuleTopology F E := isModuleTopologyOfFiniteDimensional
    intro G
    let := unitaryAdjoint a (n+1)
    intro x X s hx hs
    obtain ⟨_, _, _, _, hcomm, _⟩ := unitaryAction F a (n+1)
    obtain ⟨hsym, hnd, hinv, ⟨e, he, he0, hexp⟩, _⟩ := (adjointChart F 1).2 a (n+1)
    obtain ⟨_, z, _, D, q, hz, hu, _, _, _, hd, hq, _, _, _, hsk, _, hk, _⟩ :=
      unitaryProjection F a n 1
    have hzx : z = x := Subtype.ext (hz.trans hx.symm)
    subst z
    let σ := UnitaryRegular.conjugation a
    have hσ : σ * σ = 1 := by
      ext z : 1
      exact star_star z
    obtain ⟨ψ⟩ := nonempty_unitaryAdditiveCharacter F
    obtain ⟨_, _, _, _, _, A, hA, ha, _⟩ := signedDirections σ hσ n ψ
    let α : Fˣ →* G := A.codRestrict G (fun t => (mem_groupOf_iff_fixed σ hσ _).mpr (hA t))
    refine gradedIncidence G (UnitaryRegular.lieSpace a (n+1)) e x D
      ((1 : Fˣ).val • UnitaryRegular.lieTrace a (n+1)) Fin.val α s he he0 hexp (fun _ _ => rfl)
      hd hnd.1 hinv ?_ (fun t y i j => ha t y.val i j) ?_ ?_ hs X
    · intro y w
      rw [hsym.eq y (D w), hsk w y]
    · intro i j hij
      by_contra h
      exact hij (by simp [hu, oppositeUnitShift, h])
    · intro y hy i j hij
      have H := congrArg (fun v => v i j) (hq y)
      rw [hk y hy] at H
      change (0 : E) = if i < j then y.val i j else 0 at H
      rw [ite_eq_left (show i < j from hij)] at H
      exact H.symm

end Langlands.Endoscopy.Tempered
