import Langlands.Endoscopy.Weighted.RootFaceCharts
import Langlands.Endoscopy.Weighted.IntegralToralClasses
import Langlands.Endoscopy.Weighted.TransverseMoment

/-! # Radical representatives and weights at a transverse root face -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open GroupScheme Plancherel Nonstandard InvariantCut InvariantFrame GMFamily ChamberWeight
open RationalLie Matrix Langlands.GroupScheme.SplitExistence
open scoped CategoryTheory.MonObj ValuativeRel GroupScheme.Lie.FieldLie RationalLie RealInnerProductSpace

universe u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 150000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D} {i : D.I}

local notation "p" i:arg => Submodule.starProjection (fixedFlat e ρ S) (vector e (D.datum.coroot i))

namespace LocalLevi.RootFace
variable (P : C.RootFace i)

theorem finrank_one (he : InvariantFrame ρ e) (hi : i ∉ S) :
    Module.finrank ℝ (relativeFlat e ρ S (C.direction P.ν).zeros) = 1 := by
  rw [P.zeros, relativeFlat_eq_map, Submodule.finrank_map_subtype_eq,
    relativeSpace, centralSpace_relativeRoots]
  exact C.invariantCut.finrank_rootLevi he hi

theorem ne_bot (he : InvariantFrame ρ e) (hi : i ∉ S) :
    relativeFlat e ρ S (C.direction P.ν).zeros ≠ ⊥ := by
  intro h
  have hr := P.finrank_one he hi
  rw [h, finrank_bot] at hr
  contradiction

end LocalLevi.RootFace

namespace LocalLieFamily
variable (U : LocalLieFamily C e) (P : C.RootFace i)

theorem faceWeight_of_oppositePole (he : InvariantFrame ρ e) (hi : i ∉ S)
    {g : rationalPoints C.G} (hg : g ∈ C.radical (C.chartVector P.pos.val))
    (ho : C.OppositePole P.neg.val i g) : U.faceWeight P.ν g = ‖p i‖ := by
  let W := relativeFlat e ρ S (C.direction P.ν).zeros
  let Y := fun c : C.refinements P.ν =>
    (LeviHeight.lift C.P C.L ρ e U.height (-(C.parabolics.chart c.val).height g)).val
  have ha : Y P.pos = 0 := by
    simp only [Y, C.height_radical P.pos.val hg, neg_zero, map_zero, Submodule.coe_zero]
  have hb : Y P.neg = -(p i) := by
    obtain ⟨n, hn, m, hm, k, hk, hg'⟩ := ho
    dsimp only [Y]
    rw [hg', C.height_radical_mul P.neg.val hn, LocalParabolic.height_mul,
      show (C.parabolics.chart P.neg.val).height k = 0 by
        simpa only [one_mul, LocalParabolic.height_one] using
          (C.parabolics.chart P.neg.val).height_mul_of_mem_integralPoints 1 hk,
      add_zero, map_neg, Submodule.coe_neg, U.lift_of_corootPole he hm]
  have hY : Set.range Y = Set.range (ends (fun _ : Unit => (0 : V)) (-(p i)) 1) := by
    ext x
    constructor
    · rintro ⟨c, rfl⟩
      rcases P.dichotomy hi c with h | h
      · exact ⟨((), false), by rw [h, ha]; rfl⟩
      · exact ⟨((), true), by simp [ends, h, hb]⟩
    · rintro ⟨⟨_, t⟩, rfl⟩
      cases t
      · exact ⟨P.pos, ha⟩
      · exact ⟨P.neg, by simp [ends, hb]⟩
  have hp : p i ∈ W := by
    dsimp only [W]
    rw [P.zeros]
    exact PairedInterval.projectedCoroot_mem (G := C.invariantCut.spaces e)
      (L := C.invariantCut.rootLevi i) he rfl (C.invariantCut.mem_rootLevi i)
  rw [faceWeight, ← projectedWeight_eq_paired,
    projectedWeight_endpoints (P.ne_bot he hi) Y (W.neg_mem hp) zero_le_one hY,
    ite_eq_left (P.finrank_one he hi), one_mul, norm_neg]

theorem rootFaceWeight_integral (he : InvariantFrame ρ e) (hi : i ∉ S)
    {k : rationalPoints C.G} (hk : k ∈ C.B.integralPoints) : U.faceWeight P.ν k = 0 := by
  let : Nonempty (C.refinements P.ν) := ⟨P.pos⟩
  rw [← one_mul k, U.faceWeight_mul_integral P.ν _ _ hk]
  simp only [faceWeight, LocalParabolic.height_one, neg_zero, map_zero, Submodule.coe_zero,
    ← projectedWeight_eq_paired, projectedWeight_const (P.ne_bot he hi)]

end LocalLieFamily

namespace LocalLevi.RootHom
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem upper_difference (s t : F) : (sl2Upper t)⁻¹ * sl2Upper s = sl2Upper (s - t) := by
  rw [inv_mul_eq_iff_eq_mul]
  apply Subtype.ext
  change !![1, s; (0 : F), 1] = !![1, t; 0, 1] * !![1, s - t; 0, 1]
  simp only [Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem faceRepresentatives (U : LocalLieFamily C e) (P : C.RootFace i)
    (R : C.RootHom P.pos.val P.neg.val i) (he : InvariantFrame ρ e) (hi : i ∉ S)
    {z : Space C.G} (hz : z ∈ RationalLie.lattice C.B) (ht : R.TransverseAction z) :
    Nonempty (C.RadicalRepresentatives P.pos.val P.neg.val i z) := by
  obtain ⟨X, hX, hact⟩ := ht
  refine ⟨⟨fun j => R.map (sl2Upper (poleLift j)), fun j => R.upper _, ?_, ?_, ?_⟩⟩
  · intro j
    rw [hact, poleLift, div_mul_cancel₀ _ (LocalField.uniformizer_ne_zero F)]
    exact C.B.lieLattice.add_mem (x := (GenericLie.equiv ↥𝒪[F] C.G).symm z) hz
      (C.B.lieLattice.smul_mem (residueLift j)
        (show (GenericLie.equiv ↥𝒪[F] C.G).symm X ∈ C.B.lieLattice from hX))
  · intro j k h
    by_contra hjk
    obtain ⟨s, hs, hval⟩ := poleLift_sub (Ne.symm hjk)
    rw [← map_inv, ← map_mul, upper_difference, ← hs] at h
    have hw := U.rootFaceWeight_integral P he hi h
    rw [U.faceWeight_of_oppositePole P he hi (R.upper _) (R.oppositePole hval), norm_eq_zero] at hw
    exact C.invariantCut.corootPoint_ne_zero he hi (Subtype.ext hw)
  · intro j h
    by_cases hj : j = 0
    · rw [hj, poleLift_zero] at h
      exact (h (R.upper_mem 0 (𝒪[F]).zero_mem)).elim
    obtain ⟨s, hs, hval⟩ := poleLift_ne_zero hj
    rw [← hs]
    exact R.oppositePole hval

end LocalLevi.RootHom

namespace LocalLieFamily
variable (U : LocalLieFamily C e)

theorem rootFaceRepresentatives (P : C.RootFace i) (he : InvariantFrame ρ e) (hc : C.Integral)
    {b : RegularParameter π ρ S} {Z : ToralPoint D (SeparableClosure F)}
    (hz : toralOrbit S Z = b.val) (ht : ToralPoint.Transverse F Z S i)
    (hs : ∀ j ∈ S, LocalField.algebraicExtensionAddValuation F (SeparableClosure F)
      (Z (D.datum.root j)) = 0) {d : F} (hd : algebraMap F (SeparableClosure F) d = Z (D.datum.root i)) :
    U.HasRadicalRepresentatives b P.pos.val P.neg.val i := by
  intro c m z hy
  obtain ⟨A⟩ := (U.integralToralConjugates hc hz hs c m hy).geometricRoot hc ht hs hd
    P.positive P.negative
  obtain ⟨R, hR⟩ := A.exists_rootHom (C.two_ne_zero_of_root i)
    (U.stabilizerInLevi hc P.pos.val b c m) (U.stabilizerInLevi hc P.neg.val b c m)
  exact R.faceRepresentatives U P he ht.outside hy hR

end LocalLieFamily
end Langlands.Endoscopy.Weighted
