import Langlands.Endoscopy.Weighted.HyperspecialExponential.Matrix
import Langlands.Endoscopy.Weighted.LocalExponential
import Langlands.GroupScheme.Torus.ExistenceProof
import Langlands.GroupScheme.Lie.ScalarExtensionCoordinates
import Langlands.LocalField.RingEquivTransport

/-! # Residue characteristic and nilpotence in the special fibre -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.IntegralExponential

open GroupScheme CharZeroLocalField FML

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom]

local notation "dim" => Module.finrank F (Additive (lieKernel G F))
local notation "κ" => IsLocalRing.ResidueField 𝒪[F]

omit [CharZero F] in
/-- The dimension part of the bound follows from the empty split torus. -/
theorem dimension_bound (h : WaldspurgerGroupBound F G) :
    ∃ e : ℕ, 0 < e ∧ ord F (residueChar F : F) = ((e : ℤ) : WithTop ℤ) ∧
      dim * e + 1 < residueChar F := by
  let H := (GroupScheme.baseChange (toAlgebraicClosure F)).obj G
  let : IsAffineHom H.X.hom := TorusExistence.isAffineHom_baseChange (AlgebraicClosure F) G
  obtain ⟨e, hpos, he, hp, -⟩ := h PEmpty (TorusExistence.trivialTorusHom H)
    (TorusExistence.isClosedSubgroup_trivialTorusHom H)
  exact ⟨e, hpos, he, hp⟩

omit [CharZero F] in
/-- A nonzero tangent forces odd residue characteristic under the dimension bound. -/
theorem two_ne_zero (hG : IsConnectedReductive G) (hb : WaldspurgerGroupBound F G)
    {X : Additive (lieKernel G F)} (hX : X ≠ 0) : (2 : AlgebraicClosure κ) ≠ 0 := by
  let : Smooth G.X.hom := hG.smooth
  have hd : 0 < dim := by
    by_contra! h
    apply hX
    apply ((Lie.finiteCoordinates G).equiv (.of (CommRingCat.of F) F)).injective
    funext i
    exact False.elim (by have := i.isLt; omega)
  obtain ⟨e, hpos, -, hp⟩ := dimension_bound hb
  have h2 : 2 < residueChar F := by have := Nat.mul_pos hd hpos; omega
  have hk : (2 : κ) ≠ 0 := by
    rw [← Nat.cast_two, ne_eq, ringChar.spec]
    exact Nat.not_dvd_of_pos_of_lt (by decide) h2
  simpa only [map_ofNat] using ((map_ne_zero (algebraMap κ (AlgebraicClosure κ))).mpr hk)

omit [CharZero F] in
/-- Clearing denominators by a nonunit gives a nilpotent geometric reduction. -/
theorem nilpotent_of_tendsto {n : ℕ} (A : Matrix (Fin n) (Fin n) ↥𝒪[F])
    (B : Matrix (Fin n) (Fin n) F) (r : ↥𝒪[F]) (hr : ¬ IsUnit r)
    (he : (algebraMap ↥𝒪[F] F).mapMatrix A = (r : F) • B)
    (ht : Tendsto (fun m : ℕ => B ^ m) atTop (𝓝 0)) :
    IsNilpotent ((algebraMap ↥𝒪[F] (AlgebraicClosure κ)).mapMatrix A) := by
  have hr' := (LocalField.valuation_lt_one_iff_tendsto_pow (r : F)).mp
    (Valuation.Integer.not_isUnit_iff_valuation_lt_one.mp hr)
  have ha : Tendsto (fun m : ℕ => ((algebraMap ↥𝒪[F] F).mapMatrix A) ^ m) atTop (𝓝 0) := by
    simpa only [he, smul_pow, zero_smul] using hr'.smul ht
  exact (reduction_nilpotent ha).map (algebraMap κ (AlgebraicClosure κ)).mapMatrix

end Langlands.Endoscopy.Weighted.IntegralExponential
