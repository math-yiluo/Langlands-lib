import Langlands.Endoscopy.Weighted.TwistedHeight
import Langlands.Endoscopy.Weighted.CentralizerWeight

/-! # Iwasawa heights of a twisted Levi and of a centralizer -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily Langlands.AlgebraicGeometry.PointTopology
open scoped RealInnerProductSpace
open Classical

universe u v v' v'' w

attribute [local instance] twistedHeightTopology

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M D L MD : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
  [IsAffine D.X.left] [IsAffine L.X.left] [IsAffine MD.X.left]
  {X : Type v} {Y : Type v'} {Z : Type v''}
  {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The twisted weight depends only on the heights of the chambers. -/
theorem twistedWeight_congr {R : Finset E} {a : Submodule ℝ E} {H H' : Finset E → a}
    (h : ∀ P ∈ parabolics R a, H P = H' P) : twistedWeight R a H = twistedWeight R a H' := by
  unfold twistedWeight
  congr 1
  funext Λ
  unfold cM
  refine Finset.sum_congr rfl fun S hS => ?_
  simp only [heightFamily, h S hS]

/-- Positivity depends only on the values at the chambers. -/
theorem isPositiveOrthogonalSet_congr {R : Finset E} {a : Submodule ℝ E} {Y Y' : Finset E → a}
    (hY : IsPositiveOrthogonalSet R a Y) (h : ∀ P ∈ parabolics R a, Y P = Y' P) :
    IsPositiveOrthogonalSet R a Y' := by
  intro S hS S' hS' v hadj
  rw [← h S hS, ← h S' hS']
  exact hY S hS S' hS' v hadj

/-- Heights on a twisted group and on the connected centralizer `D` of an element, as in
Waldspurger §4.3. The twisted data have roots `R'` and space `b = 𝔞_M̃`; the centralizer data
have roots `R` and space `a = 𝔞_R` of a Levi subgroup `MD` of `D`. The fields record the
inclusions `D(F) → G(F)` and `MD(F) → M(F)`, the hyperspecial levels, the projection of Levi
heights, and the splitting `u = u₁u₂` of the proof on p. 144 for `S ⊂ P_η`. -/
structure CentralizerHeightData (B : TwistedSpace (rationalPoints G) X) (U : TwistedUnit B)
    (M : GroupScheme (Spec (CommRingCat.of F))) (R' : Finset E) (b : Submodule ℝ E)
    (BD : TwistedSpace (rationalPoints D) Y) (UD : TwistedUnit BD)
    (MD : GroupScheme (Spec (CommRingCat.of F))) (R : Finset E) (a : Submodule ℝ E) where
  twisted : TwistedHeightData B U M R' b
  centralizer : TwistedHeightData BD UD MD R a
  j : rationalPoints D →* rationalPoints G
  level : ∀ k ∈ UD.K, j k ∈ U.K
  leviMap : rationalPoints MD →* rationalPoints M
  embed : ∀ r, j (centralizer.embedM r) = twisted.embedM (leviMap r)
  project : ∀ r, (twisted.leviHeight (leviMap r) : E) = b.starProjection (centralizer.leviHeight r : E)
  split : ∀ h : E, IsRegular R' b h → ∀ S ∈ parabolics R a, posSet R h ⊆ S →
    ∀ u ∈ centralizer.N S, ∃ u₁ u₂ : rationalPoints D, u = u₁ * u₂ ∧
      j u₂ ∈ twisted.N (posSet R' h) ∧
      ∃ m : rationalPoints M, j u₁ = twisted.embedM m ∧ twisted.leviHeight m = 0

namespace CentralizerHeightData

variable {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B} {R' : Finset E}
  {b : Submodule ℝ E} {BD : TwistedSpace (rationalPoints D) Y} {UD : TwistedUnit BD}
  {R : Finset E} {a : Submodule ℝ E} (C : CentralizerHeightData B U M R' b BD UD MD R a)

/-- The twisted heights of `x ∈ D(F)` lie under its centralizer heights. -/
theorem heightsUnder (x : rationalPoints D) :
    HeightsUnder R' R b a (C.twisted.height (C.j x)) (C.centralizer.height x) := by
  intro h hh S hS hsub
  obtain ⟨r, u, hu, k, hk, rfl⟩ := C.centralizer.factor S hS x
  have hu' := C.centralizer.normalizes S hS r⁻¹ u hu
  obtain ⟨u₁, u₂, he, hu₂, m₁, hm₁, hm₁0⟩ := C.split h hh S hS hsub _ hu'
  have hP : posSet R' h ∈ parabolics R' b := posSet_mem_parabolics hh
  set m := C.leviMap r * m₁ with hm
  have hur : u * C.centralizer.embedM r = C.centralizer.embedM r * (u₁ * u₂) := by
    rw [← he, map_inv, inv_inv]
    group
  have hx : C.j (u * C.centralizer.embedM r * k) =
      (C.twisted.embedM m * C.j u₂ * (C.twisted.embedM m)⁻¹) * C.twisted.embedM m * C.j k := by
    rw [map_mul, hur, map_mul, map_mul, C.embed, hm₁, hm, map_mul]
    group
  rw [C.centralizer.height_eq hS hu r hk, hx,
    C.twisted.height_eq hP (C.twisted.normalizes _ hP m _ hu₂) m (C.level k hk), hm,
    C.twisted.leviHeight_mul, hm₁0, add_zero, C.project]

/-- **Restriction of the twisted weight at a point of the centralizer.** -/
theorem twistedWeight_eq_projectedWeight (hW : WeightHullStatement.{w}) (hR' : IsRootSet R')
    (hb : IsLeviSpace R' b) (hR : IsRootSet R) (ha : IsLeviSpace R a) (hba : b ≤ a)
    (x : rationalPoints D)
    (hH' : IsPositiveOrthogonalSet R' b (-C.twisted.height (C.j x)))
    (hH : IsPositiveOrthogonalSet R a (-C.centralizer.height x)) :
    twistedWeight R' b (C.twisted.height (C.j x)) =
      (projectedWeight (relativeSpace R' b)
        (fun S : parabolics R a => (↑(-C.centralizer.height x S.val) : E)) : ℂ) :=
  twistedWeight_eq_projectedWeight_of_heightsUnder hW hR' hb hR ha hba hH' hH (C.heightsUnder x)

end CentralizerHeightData

/-- Heights on a Levi subgroup `L` of `D` containing `MD`, the Levi component of a face `Q` of
`a`. The fields record the inclusion `L(F) → D(F)`, the levels, the common Levi `MD` with equal
Levi heights, and the unipotent radical `N` of `Q`, normalized by `L(F)`, such that the
unipotent radical of a chamber `S` of `L` times `N` lies in that of `Q ∪ S`. -/
structure LeviFaceHeightData {BD : TwistedSpace (rationalPoints D) Y} {UD : TwistedUnit BD}
    {R : Finset E} {a : Submodule ℝ E} (HD : TwistedHeightData BD UD MD R a) (Q : Finset E)
    (BL : TwistedSpace (rationalPoints L) Z) (UL : TwistedUnit BL) where
  levi : TwistedHeightData BL UL MD (leviRoots R Q) a
  j : rationalPoints L →* rationalPoints D
  level : ∀ k ∈ UL.K, j k ∈ UD.K
  embed : ∀ r, j (levi.embedM r) = HD.embedM r
  leviHeight_eq : ∀ r, levi.leviHeight r = HD.leviHeight r
  N : Subgroup (rationalPoints D)
  normalizes : ∀ l, ∀ u ∈ N, j l * u * (j l)⁻¹ ∈ N
  unipotent : ∀ S ∈ parabolics (leviRoots R Q) a, ∀ v ∈ levi.N S, ∀ u ∈ N, j v * u ∈ HD.N (Q ∪ S)

namespace LeviFaceHeightData

variable {BD : TwistedSpace (rationalPoints D) Y} {UD : TwistedUnit BD} {R : Finset E}
  {a : Submodule ℝ E} {HD : TwistedHeightData BD UD MD R a} {Q : Finset E}
  {BL : TwistedSpace (rationalPoints L) Z} {UL : TwistedUnit BL}
  (FL : LeviFaceHeightData HD Q BL UL)

/-- **Face identity for heights.** At `l u k`, the height of the chamber `Q ∪ S` is the Levi
height of `l` at `S`. -/
theorem height_face (hR : IsRootSet R) (hQ : Q ∈ faces R a) {S : Finset E}
    (hS : S ∈ parabolics (leviRoots R Q) a) (l : rationalPoints L) {u : rationalPoints D}
    (hu : u ∈ FL.N) {k : rationalPoints D} (hk : k ∈ UD.K) :
    HD.height (FL.j l * u * k) (Q ∪ S) = FL.levi.height l S := by
  obtain ⟨r, v, hv, kL, hkL, rfl⟩ := FL.levi.factor S hS l
  have hu₁ := FL.normalizes kL u hu
  have hu₂ := FL.normalizes (FL.levi.embedM r) _ hu₁
  rw [FL.embed] at hu₂
  have hx : FL.j (v * FL.levi.embedM r * kL) * u * k =
      (FL.j v * (HD.embedM r * (FL.j kL * u * (FL.j kL)⁻¹) * (HD.embedM r)⁻¹)) * HD.embedM r *
        (FL.j kL * k) := by
    rw [map_mul, map_mul, FL.embed]
    group
  rw [hx, HD.height_eq (union_mem_parabolics hR hQ hS) (FL.unipotent S hS v hv _ hu₂) r
    (UD.K.mul_mem (FL.level kL hkL) hk), FL.levi.height_eq hS hv r hkL, FL.leviHeight_eq]

/-- **Face identity for weights.** The projected weight of the negative heights of `l u k` on
the chambers containing `Q` is the weight of the Levi heights of `l`. -/
theorem faceWeight_eq_leviWeight (hW : WeightHullStatement.{w}) (hR : IsRootSet R)
    (ha : IsLeviSpace R a) (hQ : Q ∈ faces R a) (l : rationalPoints L) {u : rationalPoints D}
    (hu : u ∈ FL.N) {k : rationalPoints D} (hk : k ∈ UD.K)
    (hH : IsPositiveOrthogonalSet R a (-HD.height (FL.j l * u * k))) :
    (projectedWeight (a ⊓ (faceSpace R a Q)ᗮ)
        (fun S : {S : parabolics R a // Q ⊆ S.val} =>
          ((-HD.height (FL.j l * u * k)) S.val.val : E)) : ℂ) =
      twistedWeight (leviRoots R Q) a (FL.levi.height l) := by
  rw [faceWeight_eq_twistedWeight hW hR ha hQ hH]
  exact twistedWeight_congr fun S hS => FL.height_face hR hQ hS l hu hk

end LeviFaceHeightData

end Langlands.Endoscopy.Weighted
