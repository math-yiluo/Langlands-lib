import Langlands.Stabilization.Global.HeckeOrigin

/-! # Proof of the ambient comparison for a discrete model with zero fixed height -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme
open Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.Stabilization.Global
open HeckeSpectrum Spectral HeckeOrigin
universe v w

/-- When the twist inverts the canonical split centre, the height space of the
discrete model is trivial, the joint coefficient on each displayed pair is the
unshifted virtual trace, and the fixed-radius inputs at cofinally many levels
give the cofinal ambient comparison. -/
theorem heckeOrigin : HeckeOriginStatement.{v,w} := by
  intro F _ _ X _ _ D K ram SpecIndex C M r S N d hθ hR
  -- The origin of the model acts as the stage involution, hence by inversion.
  have hA : Subsingleton M.A :=
    height_zero M fun z hz => (M.theta z).trans ((C.theta z).symm.trans (hθ z hz))
  have pair : ∀ V (U : Display (X := X) S d V) (f : X.Level V) (φ : D.Test),
      φ.val = f.val →
      (∀ a : U.pairs, (levi C M r).joint (joint C N U) f a =
        M.value K V a.val.1 a.val.2 φ 0) ∧
      (IsUnitOff K.L V φ.val →
        Nonempty ((levi C M r).PairTrace (joint C N U) S d f φ)) := by
    intro V U f φ hφ
    have value : ∀ a : U.pairs, (levi C M r).joint (joint C N U) f a =
        M.value K V a.val.1 a.val.2 φ 0 := by
      intro a
      have hf := (levi C M r).test (includeLevel f)
      rw [← coefficient_value M r K V a.val.1 a.val.2 φ hf hφ]
      -- Only the level changes, from `X.U.K` to `K.L`; the label does not involve it.
      exact congrArg (fun L => coefficient (heckeLabel D.smooth V (K.away V) (a.val.1, a.val.2))
        L V M.B (M.family.terms M.inputs r L V) hf 0) C.level.symm
    refine ⟨value, fun hu => ⟨{
      test := hφ
      good := U.contains
      level := C.level
      unit := hu
      character := fun a => a.val.2
      label := fun a => rfl
      joint := fun a => ?_
      outside := fun ν c hn => ?_ }⟩⟩
    · rw [value a]
      exact (hR.2 V U.contains a.val.1 a.val.2 φ).2.symm
    · have hz : S.part d V ν c = 0 := by
        by_contra h
        exact hn ⟨⟨(ν, c), U.complete ν c h⟩, rfl, rfl⟩
      change S.trace (S.part d V ν c) φ = 0
      rw [hz]
      simp [AdelicSpectrum.trace, AdelicSpectrum.traceAt, AdelicSpectrum.infinitesimalPart]
  refine ⟨hA, pair, fun I hI f φ hφ => ?_⟩
  refine Filter.Frequently.mono hI fun V hV a ha hu => ?_
  obtain ⟨U, hU⟩ := hV
  have hφa : φ.val = a.val := hφ.trans (congrArg Subtype.val ha.symm)
  exact HeckeLevi.AtTest.joint (joint C N U) S φ ((pair V U a φ hφa).2 hu).some hU

end Langlands.Stabilization.Global
