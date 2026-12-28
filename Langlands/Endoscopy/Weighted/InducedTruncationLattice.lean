import Langlands.Endoscopy.Weighted.PairedCovolumes
import Langlands.Endoscopy.Weighted.InducedBlocks
import Langlands.Endoscopy.Weighted.FullPairedInterval
import Langlands.Endoscopy.Weighted.PairedInvariantFrameProof

/-! # Transport of truncation lattices to induced rows -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open GMFamily.RootRestriction Nonstandard CentralProjection RootInduction InvariantCut Submodule MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 14000

namespace HasLatticeBasis
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {Λ : Submodule ℤ E} (h : HasLatticeBasis Λ)
  (f : F ≃ₗᵢ[ℝ] E)

include h in
theorem pull : HasLatticeBasis (ZLattice.comap ℝ Λ f.toLinearEquiv.toLinearMap) := by
  obtain ⟨n, b, rfl⟩ := h
  refine ⟨n, b.map f.symm.toLinearEquiv, ?_⟩
  let g := f.toLinearEquiv.toLinearMap.restrictScalars ℤ
  apply map_injective_of_injective (f := g) f.injective
  rw [ZLattice.comap, Submodule.map_comap_eq_of_surjective (f := g) f.surjective,
    map_span, ← Set.range_comp]
  exact congrArg (fun v : Fin n → E => span ℤ (Set.range v)) (funext fun i => f.apply_symm_apply (b i))

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

include h in
theorem covolume_pull : ZLattice.covolume (ZLattice.comap ℝ Λ f.toLinearEquiv.toLinearMap) =
    ZLattice.covolume Λ := by
  obtain ⟨n, b, rfl⟩ := h
  exact ZLattice.covolume_comap _ volume volume (e := f.toContinuousLinearEquiv) f.measurePreserving

end HasLatticeBasis

variable {Γ : Type*} [Group Γ] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

namespace CenterPresentation.Realization
variable {ι X W F : Type*} [PartialOrder ι] [OrderBot ι] [AddCommGroup X] [AddCommGroup W]
  [Module ℚ W] {G : LeviSpaces ι V} {P : CenterPresentation ι X W}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (R : P.Realization G) (L : ι) (f : F ≃ₗᵢ[ℝ] (G.relative L))

/-- Pull an embedded lattice back to the coordinates of an induced row. -/
def inRow (A : AddSubgroup W) : Submodule ℤ F :=
  ZLattice.comap ℝ (R.inFace L A) f.toLinearEquiv.toLinearMap

variable {K A : AddSubgroup W} [Module.Finite ℤ A]

omit [FiniteDimensional ℝ V] in
theorem inRow_basis (ha : A.Commensurable (P.lattice L)) :
    HasLatticeBasis (R.inRow L f A) :=
  (R.basis L A ha).pull f

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [MeasurableSpace V] [BorelSpace V]

theorem inRow_scale (hk : K.Commensurable (P.lattice L))
    (ha : A.Commensurable (P.lattice L)) (h : K ≤ A) (c : ℂ) :
    c * (ZLattice.covolume (R.inFace L K) : ℂ) / (ZLattice.covolume (R.inRow L f A) : ℂ) =
      c * (K.relIndex A : ℂ) := by
  rw [inRow, (R.basis L A ha).covolume_pull f, mul_div_assoc, ← Complex.ofReal_div,
    R.covolume_ratio L hk ha h, Complex.ofReal_natCast]

end CenterPresentation.Realization

namespace InvariantCut
variable {D : BasedDatum} {σ : Γ →* D.datum.Aut} {M : Set D.I} (h : InvariantCut σ M)
  (e : V ≃ₗ[ℝ] RealCocharacters D)

/-- Include the relative space of the fixed row into the original coordinates. -/
def relativeIsometry (L : h.Interval) :
    (h.fixedSpaces e).relative L ≃ₗᵢ[ℝ] (h.spaces e).relative L :=
  (mapIsometry (ambient e σ).subtypeₗᵢ ((h.fixedSpaces e).relative L)).trans
    (LinearIsometryEquiv.ofEq _ _ (by
      symm
      rw [LeviSpaces.relative, LeviSpaces.relative]
      change fixedFlat e σ (⊥ : h.Interval).roots ⊓ (fixedFlat e σ L.roots)ᗮ = _
      rw [← map_inside e σ, ← map_inside e σ L.roots]
      exact mapSub_inf_orthogonal (φ := (ambient e σ).subtypeₗᵢ) _ _))

end InvariantCut

namespace InducedBlocks
variable {D : BasedDatum} {σ : Γ →* D.datum.Aut} {M : Set D.I} {R : Node M}
  {e : V ≃ₗ[ℝ] RealCocharacters D} {m : IsLevi D σ M} {h : InvariantCut σ M}
  {L : h.Interval} (I : InducedBlocks σ R e)

/-- The top relative space of an admitted induced row is the relative space of its Levi. -/
def topIsometry (he : InvariantFrame σ e) (hr : (h.cuts (trivial m)).Admits L R) :
    (I.directions.cut.fixedSpaces (I.datum.frame e)).relative ⊤ ≃ₗᵢ[ℝ] (h.spaces e).relative L :=
  (I.directions.cut.relativeIsometry (I.datum.frame e) ⊤).trans
    (LinearIsometryEquiv.ofEq _ _ (by
      have hb : (I.directions.cut.spaces (I.datum.frame e)).flat ⊥ = (h.spaces e).flat ⊥ := by
        rw [InvariantCut.flat, InvariantCut.flat, Interval.roots_bot, Interval.roots_bot,
          I.datum.flat_push, I.datum.push_base]
      rw [LeviSpaces.relative, LeviSpaces.relative, hb, ← I.datum.flat_liftCut h (trivial m) he,
        I.datum.liftCut_top h (trivial m) he hr]))

end InducedBlocks

namespace PairedCut
variable [Finite Γ] {A B : BasedDatum} {ψ : Isogeny A B} {ρ : CommonAction ψ Γ} {M : LeviPair ρ}
  {e : V ≃ₗ[ℝ] RealCocharacters A} (hd : LeviDirections ρ.first M.first) (he : InvariantFrame ρ.first e)

/-- Coordinates for the reference and both saturated lattices. -/
def latticeFrame : (interval M hd).first.Realization (hd.cut.spaces e) :=
  (interval M hd).realization he (fun _ => rfl)

/-- On the second side the paired flats identify the target with the first relative space. -/
def secondIsometry {R : Node M.second} {L : hd.cut.Interval}
    (I : InducedBlocks ρ.second R (e.trans (realPush ψ)))
    (hr : ((cut₂ M hd.cut).cuts (trivial M.levi₂)).Admits (iso M hd.cut L) R) :
    (I.directions.cut.fixedSpaces (I.datum.frame (e.trans (realPush ψ)))).relative ⊤ ≃ₗᵢ[ℝ]
      (hd.cut.spaces e).relative L :=
  (I.topIsometry ((invariantFrame_realPush_iff ρ e).mp he) hr).trans
    (LinearIsometryEquiv.ofEq _ _ (by
      rw [LeviSpaces.relative, LeviSpaces.relative, flat₂ M hd e, flat₂ M hd e, OrderIso.map_bot]))

end PairedCut
end Langlands.Endoscopy.Weighted
