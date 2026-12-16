import Langlands.GroupScheme.Loop.LatticeFrame
import Langlands.GroupScheme.Loop.LatticeBoundsProof
import Mathlib.RingTheory.Localization.BaseChange

/-! # Localizing a GL lattice and determining its rank -/

noncomputable section

universe u

namespace Langlands.GroupScheme.Loop

variable {r : ℕ} {A : Type u} [CommRing A]

lemma Lattice.isBaseChange (L : Lattice r A) :
    IsBaseChange (LaurentSeries A) L.val.subtype := by
  apply (isLocalizedModule_iff_isBaseChange
    (Submonoid.powers (PowerSeries.X : PowerSeries A)) _ _).mp
  constructor
  · intro s
    rw [← (Algebra.lsmul (PowerSeries A) (A := LaurentSeries A) (PowerSeries A)
      (Columns r A)).commutes]
    exact (IsLocalization.map_units (LaurentSeries A) s).map _
  · intro x
    obtain ⟨n, hn⟩ := Lattice.exists_pow_smul_mem L.property.full x
    exact ⟨⟨⟨_, hn⟩, ⟨_, n, rfl⟩⟩, rfl⟩
  · intro x y h
    exact ⟨1, congrArg (fun t => _ • t) (Subtype.ext h)⟩

/-- The frame induced by the lattice inclusion determines its rank on the whole disc. -/
theorem latticeFrame : LatticeFrameStatement.{u} := by
  intro r A _ L
  have h := Lattice.isBaseChange L
  refine ⟨?_, h.equiv, fun x => by rw [h.equiv_tmul, one_smul]; rfl⟩
  have := L.property.finite
  have := L.property.projective
  have := Module.finitePresentation_of_projective (PowerSeries A) L.val
  have hd : DenseRange (PrimeSpectrum.comap (algebraMap (PowerSeries A) (LaurentSeries A))) := by
    have hinj : Function.Injective (algebraMap (PowerSeries A) (LaurentSeries A)) :=
      HahnSeries.ofPowerSeries_injective
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
      (RingHom.injective_iff_ker_eq_bot _).mp hinj]
    exact bot_le
  have e : Module.rankAtStalk (R := PowerSeries A) L.val = fun _ => r := by
    apply hd.equalizer Module.isLocallyConstant_rankAtStalk.continuous continuous_const
    funext p
    change Module.rankAtStalk L.val (p.comap (algebraMap (PowerSeries A) (LaurentSeries A))) = r
    rw [← Module.rankAtStalk_isBaseChange h p]
    have := p.nontrivial
    simp [Columns, Module.rankAtStalk_pi, finsum_eq_sum_of_fintype]
  exact congrFun e

end Langlands.GroupScheme.Loop
