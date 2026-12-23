import Langlands.Endoscopy.Classical.EvenOrthogonalBinaryParabolics
import Langlands.GroupScheme.Rational.MinimalStandardDynamicComparison

/-! # The split binary special orthogonal group has no proper rational parabolic -/

noncomputable section
set_option maxHeartbeats 1400000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical Langlands.PadicField.CanonicalLocalField
namespace Langlands.Endoscopy.EvenOrthogonal.MatrixModel.SplitPlane
open Aubert.General.RepresentedParabolic
open Comparison Cuts CoTempered GroupScheme OuterDiagonal EpsilonHermitianForm
open scoped PadicPoints
universe u v
attribute [local instance] SplitBC.padic_charZero
variable {p : ℕ} [Fact p.Prime] (K : PadicField.{u} p) {d : K.Carrierˣ}
local notation "𝕂" => K.Carrier
variable (z : {w : K.Carrier // w ^ 2 = d.val})

theorem flag_top (s : StandardFlag 0 d) : (standardParabolic K s).P = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨g, rfl⟩ := (specialEquiv 0 d).surjective x
  rw [flag_mem_iff]
  constructor
  · intro k hk
    obtain ⟨h,h'⟩ := s.cuts.bounds k hk
    omega
  · intro w _
    apply stabilizes_completion g.property _ w.property
    rw [show flag 0 𝕂 0 = ⊥ by simp [flag], mem_siegelParabolic_iff, Submodule.map_bot]

/-- In the two-dimensional split plane the sole pair has exponents `1` and `-1`. -/
theorem generic_eq : (Frame.wing 0 z).genericHom = flagHom (terminalFlag 0 z) := by
  have e : exponent (SplitBC.size .sp (0+1)) (0+1) = -flagLabel (terminalFlag 0 z) := by
    funext j
    rw [Pi.neg_apply]
    change Fin 2 at j
    fin_cases j <;> norm_num [exponent, Fin.rev, flagLabel, SplitBC.cutLabel, cells,
      terminalFlag, emptyCuts, finish, last, SplitBC.size, Finset.filter_singleton]
  unfold Frame.genericHom
  rw [e]
  rfl

theorem generic_top : Dynamic.parabolic (Frame.wing 0 z).genericHom = ⊤ := by
  rw [generic_eq]
  have red := reductive 0 d
  obtain ⟨A, _, _, a, _, _, ha, _, _, _, he, _, _⟩ :=
    exists_dynamicParabolicDatum red (flagHom (terminalFlag 0 z))
  have := red.isAffineHom
  have := red.smooth
  have := red.connectedSpace
  rw [← he]
  refine le_antisymm (fun _ _ _ => Subgroup.mem_top _) ?_
  refine le_trans (b := SubgroupFunctor.range (𝟙 (scheme 0 d))) ?_ ?_
  · intro T x _
    exact SubgroupFunctor.mem_range.mpr ⟨x, Category.comp_id x⟩
  apply SubgroupFunctor.range_le_of_localField_points ha.isClosedSubgroup
  rw [he]
  intro y _
  rw [(flag_membership K (terminalFlag 0 z) y).1, flag_top]
  exact Subgroup.mem_top _

theorem no_roots : IsEmpty (wingRealization 0 K d z).chart.Roots := by
  let C := (wingRealization 0 K d z).chart
  have := C.reductive.isAffineHom
  have := C.maximal.isSplitSubtorus.mono
  have h := ((standardParabolicOrder 𝕂 C.G C.reductive C.T C.i C.maximal C.ν C.generic).1
    _ ∅ (Set.Subset.refl _) (Set.empty_subset _)).1.mpr
  have htop : GroupScheme.standardParabolic C.i C.ν ∅ = ⊤ := by
    rw [standardParabolic_empty_eq_dynamic_of_generic C.i C.ν C.reductive C.maximal C.generic]
    exact generic_top K z
  exact ⟨fun a => h (by rw [htop]; exact fun _ _ _ => Subgroup.mem_top _) a.property⟩

def standardFlags : (wingRealization 0 K d z).StandardFlags 𝕂 (Fin 0) where
  P i := Fin.elim0 i
  L i := Fin.elim0 i
  model i := Fin.elim0 i
  weight i := Fin.elim0 i
  factor i := Fin.elim0 i
  contains i := Fin.elim0 i
  separate i := Fin.elim0 i
  bound := by
    let := no_roots K z
    simp

def parabolics : ClassicalParabolics 𝕂 (points 0 d) := (standardFlags K z).coatomModels.system

def rationalParabolics : (parabolics K z).RationalRealization 𝕂 :=
  (standardFlags K z).coatomModels.realization

def normalizedComparison : (rationalParabolics K z).NormalizedComparison.{u,v} :=
  (rationalParabolics K z).normalizedComparison

theorem parabolic_iff (P : Subgroup (points 0 d)) : P ∈ (parabolics K z).parabolic ↔ P = ⊤ := by
  constructor
  · intro hP
    obtain ⟨I, x, rfl⟩ := ((wingRealization 0 K d z).mem_parabolics_iff P).mp hP
    let := no_roots K z
    rw [Subsingleton.elim I ⊤, CoTempered.RationalRealization.standardAt_top]
  · rintro rfl
    exact (wingRealization 0 K d z).standardAt_top 1 ▸ (wingRealization 0 K d z).standardAt_mem ⊤ 1

end Langlands.Endoscopy.EvenOrthogonal.MatrixModel.SplitPlane
