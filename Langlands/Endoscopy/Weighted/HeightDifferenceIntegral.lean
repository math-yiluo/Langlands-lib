import Langlands.Endoscopy.Weighted.LeadingHeight
import Langlands.Endoscopy.Weighted.FacetHeightMass

/-! # Integrating a function of the height difference over a compact open subgroup -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Plancherel MeasureTheory
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj

universe u v
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G G' L L' : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local instance heightPointTop : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
local instance heightPointGroup : IsTopologicalGroup (rationalPoints G) :=
  rationalPoint_isTopologicalGroup F G
local instance heightPointMeas : MeasurableSpace (rationalPoints G) := borel _
local instance heightPointBorel : BorelSpace (rationalPoints G) := ⟨rfl⟩
local instance heightPointLocal : LocallyCompactSpace (rationalPoints G) :=
  rationalPoint_locallyCompactSpace F G

namespace ParabolicPair

variable {B : IntegralModel ↥𝒪[F] F G} {B' : IntegralModel ↥𝒪[F] F G'} {ψ : G' ⟶ G}
  {j : L ⟶ G} {j' : L' ⟶ G'} (E : ParabolicPair B B' ψ j j')

/-- Waldspurger's function `χ` (Waldspurger 2009, §6.9, p. 1809): the sum over the heights `H`
for `Q` of `u (H - H'∘res)`, weighted by the probability that `H_Q(m x) = H` for `x` in `K`. -/
def heightCharacter (K : Subgroup (rationalPoints G)) (m : rationalPoints G) {V : Type v}
    [AddCommGroup V] [Module ℝ V] (u : (rationalCharacters L →+ ℝ) → V)
    (H' : rationalCharacters L' →+ ℝ) : V :=
  ∑ᶠ H, E.Q.heightMass K m H • u (H - H'.comp (characterRestrict E.levi))

omit [IsAffineHom G.X.hom] in
/-- The function `χ` depends only on the coset `m K`. -/
theorem heightCharacter_mul_mem (K : Subgroup (rationalPoints G)) (m k : rationalPoints G)
    (hk : k ∈ K) {V : Type v} [AddCommGroup V] [Module ℝ V]
    (u : (rationalCharacters L →+ ℝ) → V) (H' : rationalCharacters L' →+ ℝ) :
    E.heightCharacter K (m * k) u H' = E.heightCharacter K m u H' := by
  have h : ∀ H, E.Q.heightMass K (m * k) H = E.Q.heightMass K m H := by
    intro H
    unfold LocalParabolic.heightMass
    congr 1
    have hs : {x | x ∈ K ∧ E.Q.height (m * k * x) = H} =
        (fun x => k * x) ⁻¹' {y | y ∈ K ∧ E.Q.height (m * y) = H} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, mul_assoc]
      constructor
      · rintro ⟨hx, he⟩
        exact ⟨K.mul_mem hk hx, he⟩
      · rintro ⟨hx, he⟩
        exact ⟨by simpa using K.mul_mem (K.inv_mem hk) hx, he⟩
    rw [hs, measureReal_def, measureReal_def, measure_preimage_mul]
  unfold heightCharacter
  simp_rw [h]

/-- The integral `(15)` of Waldspurger 2009, §6.9, p. 1807, evaluated on p. 1809: if
`ψ(g') s = t s x₁` with `x₁ ∈ K`, the integral over `K` of a function `u` of the height
difference at `(b g', s x)`, `b ∈ Q'(F)`, is the mass of `K` times `χ(H_{Q'}(g'))`, where `χ`
is `heightCharacter` for the translate `t s`. -/
theorem integral_heightDifference [IsAffineHom G'.X.hom]
    (hInv : HeightDifferenceInvariantStatement.{u}) (hG' : IsConnectedReductive G') {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (K : Subgroup (rationalPoints G)) (ho : IsOpen (K : Set (rationalPoints G)))
    (hc : IsCompact (K : Set (rationalPoints G))) (b : rationalPoints E.Q'.P)
    (g' : rationalPoints G') (s t x₁ : rationalPoints G) (hx₁ : x₁ ∈ K)
    (hpos : rationalPoints.map ψ g' * s = t * s * x₁) (u : (rationalCharacters L →+ ℝ) → V) :
    ∫ x in (K : Set (rationalPoints G)),
        u (E.heightDifference (rationalPoints.map E.Q'.p b * g') (s * x))
          ∂(RationalLie.groupHaar B) =
      (RationalLie.groupHaar B).real K • E.heightCharacter K (t * s) u (E.Q'.height g') := by
  set c := (E.Q'.height g').comp (characterRestrict E.levi) with hc'
  set f : rationalPoints G → V := fun y => u (E.Q.height (t * s * y) - c) with hf
  have hint : ∀ x, u (E.heightDifference (rationalPoints.map E.Q'.p b * g') (s * x)) =
      f (x₁ * x) := by
    intro x
    rw [hInv E hG' b g' (s * x), heightDifference, ← mul_assoc, hpos, hf, hc']
    simp only [mul_assoc]
  simp_rw [hint]
  have hshift : ∫ x in (K : Set (rationalPoints G)), f (x₁ * x) ∂(RationalLie.groupHaar B) =
      ∫ x in (K : Set (rationalPoints G)), f x ∂(RationalLie.groupHaar B) := by
    rw [← integral_indicator (ho.measurableSet), ← integral_indicator (ho.measurableSet)]
    have hind : (K : Set (rationalPoints G)).indicator (fun x => f (x₁ * x)) =
        fun x => (K : Set (rationalPoints G)).indicator f (x₁ * x) := by
      funext x
      by_cases hx : x ∈ K
      · rw [Set.indicator_of_mem (SetLike.mem_coe.mpr hx),
          Set.indicator_of_mem (SetLike.mem_coe.mpr (K.mul_mem hx₁ hx))]
      · have hx' : x₁ * x ∉ K := fun h => hx (by simpa using K.mul_mem (K.inv_mem hx₁) h)
        rw [Set.indicator_of_notMem (by simpa using hx),
          Set.indicator_of_notMem (by simpa using hx')]
    rw [hind, integral_mul_left_eq_self]
  rw [hshift]
  have hfin := E.Q.height_range_finite K (t * s) hc
  have hs : ∀ x : K, E.Q.height (t * s * x.val) ∈ hfin.toFinset := fun x =>
    hfin.mem_toFinset.mpr ⟨x, rfl⟩
  rw [show (fun x => f x) = fun x => (fun H => u (H - c)) (E.Q.height (t * s * x)) from rfl,
    E.Q.integral_heightMass K (t * s) ho hc hfin.toFinset hs (fun H => u (H - c))]
  congr 1
  unfold heightCharacter
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset)]
  intro H hH
  by_contra hn
  apply hH
  simp only
  rw [E.Q.heightMass_zero K (t * s) H (fun h => hn (hfin.mem_toFinset.mpr h)), zero_smul]

end ParabolicPair

end Langlands.Endoscopy.Weighted
