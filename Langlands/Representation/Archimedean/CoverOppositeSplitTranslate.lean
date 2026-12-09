import Langlands.Representation.Archimedean.CoverOppositeCoordinates

/-!
# Split translates in the lifted opposite chart

For a minimal parabolic pair on a finite central cover, split conjugation
and right covariance of the lifted Iwasawa coordinates determine the compact
and logarithmic split coordinates of a translated chart point.
-/

set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

open Langlands.Archimedean

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  (hp : IsFiniteCentralCover p) (hP : IsMinimalParabolicPair P)

local notation "W" => P.oppositePair.nilradicalLieSpace
local notation "κ" => P.coverCompactCoordinate p hp hP
local notation "X" => P.coverSplitCoordinate p hp hP
local notation "n" => fun Y : W => R.coverExp p (Y : R.lieAlgebra)
local notation "a" => fun s : ℝ => P.coverA p (s • P.regularElement)

/-- Inverse split translation takes the compact coordinate at the dilated
opposite logarithm back to the original compact coordinate. The split logarithm
is the difference of the original and dilated split logarithms, shifted by
the inverse translation. -/
theorem coverKANCoordinates_inv_split_mul_oppositeDilation (s : ℝ) (Y : W) :
    κ ((a s)⁻¹ * (κ (n (P.oppositeDilation s Y)) : E)) = κ (n Y) ∧
    X ((a s)⁻¹ * (κ (n (P.oppositeDilation s Y)) : E)) =
      X (n Y) - s • P.regularElement - X (n (P.oppositeDilation s Y)) := by
  have ha : (a s)⁻¹ = P.coverA p (-(s • P.regularElement)) := by
    have hprod : a s * P.coverA p (-(s • P.regularElement)) = 1 := by
      rw [← P.coverA_add p hp, add_neg_cancel, P.coverA_zero p hp]
    calc
      _ = (a s)⁻¹ * (a s * P.coverA p (-(s • P.regularElement))) := by rw [hprod, mul_one]
      _ = _ := inv_mul_cancel_left _ _
  obtain ⟨k, B, u, hZ⟩ := P.exists_coverKAN p hp hP (n (P.oppositeDilation s Y))
  have hcZ : κ (n (P.oppositeDilation s Y)) = k :=
    (congrArg κ hZ).trans (P.coverCompactCoordinate_coverKAN p hp hP k B u)
  have hXZ : X (n (P.oppositeDilation s Y)) = B :=
    (congrArg X hZ).trans (P.coverSplitCoordinate_coverKAN p hp hP k B u)
  have htranslate : (a s)⁻¹ * (k : E) * P.coverA p B * (u : E) = n Y * (a s)⁻¹ := by
    calc
      _ = (a s)⁻¹ * n (P.oppositeDilation s Y) := by rw [hZ]; simp only [mul_assoc]
      _ = _ := by
        have hD : n (P.oppositeDilation s Y) = a s * n Y * (a s)⁻¹ :=
          P.coverExp_oppositeDilation p hp s Y
        rw [hD, mul_assoc (a s), inv_mul_cancel_left]
  have hleft := P.coverKANCoordinates_mul p hp hP ((a s)⁻¹ * (k : E)) 1 B u
  have hright := P.coverKANCoordinates_mul p hp hP (n Y) 1 (-(s • P.regularElement)) 1
  simp only [Subgroup.coe_one, mul_one, map_one, ← ha] at hleft hright
  rw [htranslate] at hleft
  rw [hcZ, hXZ]
  exact ⟨hleft.1.symm.trans hright.1,
    eq_sub_iff_add_eq.mpr (hleft.2.symm.trans (by simpa only [sub_eq_add_neg] using hright.2))⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {σ : P.coverM p →* (V →L[ℂ] V)} {ν : P.ComplexDual}

/-- The parameter of the split character including the half sum of the
positive roots with multiplicities. -/
noncomputable def normalizedSplitParameter (ν : P.ComplexDual) : P.ComplexDual :=
  ν + ParabolicPair.ComplexDual.ofReal (P := P) P.rho

local notation "ℓ" => P.normalizedSplitParameter ν

/-- A normalized induced section is its compact restriction multiplied by
the inverse normalized split character. -/
theorem inducedSmooth_apply_coverKANCoordinates (F : P.inducedSmooth p σ ν) (g : E) :
    F.val g = Complex.exp (-(ℓ (X g))) • F.val (κ g : E) := by
  obtain ⟨k, B, u, hg⟩ := P.exists_coverKAN p hp hP g
  have hc : κ g = k := (congrArg κ hg).trans
    (P.coverCompactCoordinate_coverKAN p hp hP k B u)
  have hx : X g = B := (congrArg X hg).trans (P.coverSplitCoordinate_coverKAN p hp hP k B u)
  rw [hc, hx, hg]
  change F.val ((k : E) * P.coverA p B * (u : E)) =
    Complex.exp (-(ν B + (P.rho B : ℂ))) • F.val (k : E)
  simpa only [Subgroup.coe_one, mul_one, inv_one, map_one, one_apply_eq_self] using
    F.property.2 (k : E) 1 B u

/-- Inverse split translation of a normalized induced section at the
dilated compact chart point. -/
theorem inducedSmooth_apply_inv_split_mul_oppositeDilation
    (F : P.inducedSmooth p σ ν) (s : ℝ) (Y : W) :
    F.val ((a s)⁻¹ * (κ (n (P.oppositeDilation s Y)) : E)) =
      Complex.exp (ℓ (s • P.regularElement) + ℓ (X (n (P.oppositeDilation s Y))) -
        ℓ (X (n Y))) • F.val (κ (n Y) : E) := by
  obtain ⟨hc, hx⟩ := P.coverKANCoordinates_inv_split_mul_oppositeDilation p hp hP s Y
  rw [P.inducedSmooth_apply_coverKANCoordinates p hp hP, hc, hx]
  congr 2
  simp only [map_sub]
  abel

end Langlands.RealReductive.ParabolicPair
