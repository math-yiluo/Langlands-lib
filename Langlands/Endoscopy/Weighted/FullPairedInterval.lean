import Langlands.Endoscopy.Weighted.LeviCutInterval
import Langlands.Endoscopy.Weighted.PairedLeviCuts

/-! # The two full Levi intervals of a paired datum -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard

variable {Γ : Type*} [Group Γ] {D : BasedDatum} {σ : Γ →* D.datum.Aut} {R : Set D.I}

/-- A regular direction in the Levi extends to the ambient root system. -/
theorem LeviDirections.iff_cuts : LeviDirections σ R ↔ InvariantCut σ R ∧ InvariantCut σ ∅ := by
  constructor
  · intro h
    obtain ⟨y, hy, hr⟩ := ((InvariantCut.univ σ).directions h).2
    exact ⟨h.cut, y, hy, fun i => iff_of_false (Set.notMem_empty i) (hr i (Set.mem_univ i))⟩
  · rintro ⟨h, y, hy, hr⟩
    exact ⟨h, y, hy, fun i _ he => (Set.notMem_empty i) ((hr i).mpr he)⟩

namespace PairedCut

variable [Finite Γ] {A B : BasedDatum} {ψ : Isogeny A B} {ρ : CommonAction ψ Γ}
  (M : LeviPair ρ)

theorem cut₂ (h : InvariantCut ρ.first M.first) : InvariantCut ρ.second M.second :=
  (second M).symm ▸ (cut_iff ρ).mpr h

theorem directions_iff : LeviDirections ρ.second M.second ↔ LeviDirections ρ.first M.first := by
  rw [LeviDirections.iff_cuts, LeviDirections.iff_cuts, second M, cut_iff]
  exact and_congr_right' (cut_iff (R := ∅) ρ)

/-- The entire interval on the second side is indexed, without repetitions,
by the entire interval on the first side. -/
def iso (h : InvariantCut ρ.first M.first) : h.Interval ≃o (cut₂ M h).Interval where
  toFun L := ⟨index ψ ⁻¹' L.roots, by rw [second]; exact Set.preimage_mono L.contains,
    (cut_iff ρ).mpr L.cut⟩
  invFun L := ⟨index ψ '' L.roots, by
    intro i hi
    obtain ⟨j, rfl⟩ := (index ψ).surjective i
    exact ⟨j, L.contains (by rw [second]; exact hi), rfl⟩, by
    rw [← cut_iff ρ, Set.preimage_image_eq _ (index ψ).injective]
    exact L.cut⟩
  left_inv L := InvariantCut.Interval.injective h (Set.image_preimage_eq L.roots (index ψ).surjective)
  right_inv L := InvariantCut.Interval.injective _ (Set.preimage_image_eq L.roots (index ψ).injective)
  map_rel_iff' := by
    intro L H
    change index ψ ⁻¹' L.roots ⊆ index ψ ⁻¹' H.roots ↔ L.roots ⊆ H.roots
    refine ⟨fun h i hi => ?_, Set.preimage_mono⟩
    obtain ⟨j, rfl⟩ := (index ψ).surjective i
    exact h (show j ∈ index ψ ⁻¹' L.roots from hi)

variable (hd : LeviDirections ρ.first M.first)

/-- All paired root sets and their adapted integral bases, starting from the
specified Levi pair. -/
def interval : PairedInterval M hd.cut.Interval :=
  PairedInterval.ofDirections hd (fun L : hd.cut.Interval => pair ρ L.cut)
    (pair_base M hd.cut) (fun _ _ h => h) (fun _ _ h => Set.preimage_mono h) rfl rfl

theorem first_roots (L : hd.cut.Interval) : ((interval M hd).pair L).first = L.roots := rfl

theorem second_roots (L : hd.cut.Interval) :
    ((interval M hd).pair L).second = (iso M hd.cut L).roots := rfl

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters A}

/-- The same Euclidean space realizes corresponding flats under the order isomorphism. -/
theorem flat₂ (e : V ≃ₗ[ℝ] RealCocharacters A) (L : hd.cut.Interval) :
    (hd.cut.spaces e).flat L =
      ((cut₂ M hd.cut).spaces (e.trans (realPush ψ))).flat (iso M hd.cut L) :=
  ((pairedWeightSpaces.{0} ρ e).2.2 ((interval M hd).pair L)).2.1

/-- Stable splitting coefficients on the two full rational intervals, expressed
in the same indices. This includes all zero coefficients. -/
theorem compare (he : InvariantFrame ρ.first e) (L U W : hd.cut.Interval) :
    let I := interval M hd
    let G := hd.cut.spaces e
    G.e I.cuts₁.Z L U W * (pairedScalar M (I.pair U) : ℝ) * (pairedScalar M (I.pair W) : ℝ) =
      (pairedScalar M (I.pair L) : ℝ) * G.e I.cuts₂.Z L U W :=
  (interval M hd).compare_fixed (G := hd.cut.spaces e) (G' := hd.cut.spaces e)
    he (fun _ => rfl) (flat₂ M hd e) L U W

end PairedCut
end Langlands.Endoscopy.Weighted
