import Langlands.Endoscopy.Real.ProductRealRotationSubgroups
import Langlands.Endoscopy.Real.ProductRealRotationMixedDet

/-! # Character comparison with the ordinary invariant and mixed discriminant -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open EllipticPlanes EllipticCohomology TorusCocycle RotationDatum
open RealReductive RealReductive.RealReductiveGroup CM Parameter Weil.Archimedean MeasureTheory
open scoped RealReductive

attribute [local instance] RotationDatum.galoisAction
open SignBlock
variable {s : Shape} {m : ℕ} {z : PairSigns m} {hn : s.NO = 2 * (m + 1)} {a : Move s}
  {k : s.I → ℕ} {C : Chamber s k} {l : Torus s}
variable {d : ℝˣ} {e : Chart d z} {E : ComplexChart e} {δ : EvenOrthogonal.full m d}
  {b : Points m}

/-- Coefficient for an assignment of the two blocks, expressed using the
ordinary invariant of a conjugator and the mixed determinant. -/
def IsRotationInvariant.assignmentFactor (h : IsRotationInvariant hn E l δ b)
    (u v : PairSigns m) : ℂ :=
  (Ordinary.pairing m h.ordinaryClass v : ℂ) *
    (((signLabel m z v / signLabel m z u : ℂˣ) : ℂ) * shuffle (chamberSigns hn u) *
      mixedFactor (chamberSigns hn v) (coords l) (mixedDisc (chamberSigns hn v) (coords l)))

theorem IsRotationInvariant.assignmentFactor_eq (h : IsRotationInvariant hn E l δ b)
    (hl : StrongRotation (coords l)) {r : PairSigns m} (hr : RotationMark hn E l δ r)
    (u v : PairSigns m) :
    h.assignmentFactor u v = blockScalar hn u v (⟨r,hr.signature⟩ : RotationSigns z) (coords l) := by
  rw [blockScalar_marking,blockScalar_mixed _ _ _ _ hl.1,assignmentFactor,h.pairing_eq hl hr]
  have he : coords l = Circle.toUnits ∘ l := rfl
  rw [he,mixedDisc_circle]

private theorem norm_signLabel (u v : PairSigns m) : ‖(signLabel m u v : ℂ)‖ = 1 := by
  have hv : v * v = 1 := funext fun i => Int.units_mul_self (v i)
  have hs : (signLabel m u v : ℂ) ^ 2 = 1 := by
    rw [sq,← Units.val_mul,← map_mul,hv,map_one,Units.val_one]
  exact Complex.norm_eq_one_of_pow_eq_one hs (by decide)

theorem IsRotationInvariant.norm_assignmentFactor (h : IsRotationInvariant hn E l δ b)
    (hl : StrongRotation (coords l)) (u v : PairSigns m) :
    ‖h.assignmentFactor u v‖ = ‖cross (chamberSigns hn v) (coords l)‖⁻¹ := by
  obtain ⟨r,hr⟩ := rotationMark_of_geometric hn E hl h.geometric
  have hs : ‖shuffle (chamberSigns hn u)‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one (by rw [sq,shuffle_sq]) (by decide : 2 ≠ 0)
  rw [h.assignmentFactor_eq hl hr,blockScalar,norm_div,norm_mul,hs,mul_one,div_eq_mul_inv, div_eq_mul_inv,
    Units.val_mul,Units.val_inv_eq_inv_val,norm_mul,norm_inv,norm_signLabel,norm_signLabel]
  simp

theorem IsRotationInvariant.assignmentFactor_congr {b' : Points m}
    (h : IsRotationInvariant hn E l δ b) (h' : IsRotationInvariant hn E l δ b')
    (hl : StrongRotation (coords l)) (u v : PairSigns m) :
    h.assignmentFactor u v = h'.assignmentFactor u v := by
  obtain ⟨r,hr⟩ := rotationMark_of_geometric hn E hl h.geometric
  rw [h.assignmentFactor_eq hl hr,h'.assignmentFactor_eq hl hr]

/-- The paired class sums on the two blocks of an assignment. -/
def assignedTrace (hn : s.NO = 2 * (m + 1)) (a : Move s) (u : PairSigns m)
    (L : (Pos (chamberSigns hn u) → Circle) → ℂ → ℂ)
    (J : (Neg (chamberSigns hn u) → Circle) → ℂ → ℂ) (l : Torus s) (v : RotationSigns u) : ℂ :=
  pairedTrace (chamberSigns hn u) L J (l ∘ (exists_matching_permutations hn u).choose v) (flips a)

theorem assignedTrace_eq (hn : s.NO = 2 * (m + 1)) (a : Move s) (u : PairSigns m)
    {L : (Pos (chamberSigns hn u) → Circle) → ℂ → ℂ}
    {J : (Neg (chamberSigns hn u) → Circle) → ℂ → ℂ}
    (hL : IsClassTrace (fun i : Pos (chamberSigns hn u) => C.weight i) L)
    (hJ : IsClassTrace (fun i : Neg (chamberSigns hn u) => C.weight i) J)
    (hl : denominator (coords l) ≠ 0) (v : RotationSigns u) (p : Equiv.Perm (Index s))
    (hp : chamberSigns hn v.val ∘ p = chamberSigns hn u) :
    assignedTrace hn a u L J l v = pairedTrace (chamberSigns hn u) L J (l ∘ p) (flips a) := by
  rw [assignedTrace,← C.blockValue_eq_pairedTrace hn a u _ hL hJ hl,
    ← C.blockValue_eq_pairedTrace hn a u p hL hJ hl]
  exact C.blockValue_eq hn a u v.val _ p ((exists_matching_permutations hn u).choose_spec v) hp hl

namespace Frame

universe u v w r
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P) [PreconnectedSpace (R.cartanSubgroup 𝔥)]
  {F : Frame R 𝔥 P s} (hind : LinearIndependent ℝ F.form)
  {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ}
  {D : RealData.{r} s} {x : RealSum}
  (h : MatchesOrthogonal x φ) (hx : Discrete D x k) (ha : OrientedSpectrum φ (C.exponent a))
  (M : F.RotationModel hc ht hn e)

local notation "H" => R.cartanSubgroup 𝔥
local notation "q" => identityComponentCartanNumeratorSign P P hc

theorem weightedCharacter_transfer (u : PairSigns m)
    {L : (Pos (chamberSigns hn u) → Circle) → ℂ → ℂ}
    {J : (Neg (chamberSigns hn u) → Circle) → ℂ → ℂ}
    (hL : IsClassTrace (fun i : Pos (chamberSigns hn u) => C.weight i) L)
    (hJ : IsClassTrace (fun i : Neg (chamberSigns hn u) => C.weight i) J)
    (hl : StrongRotation (coords l)) (hb : IsRotationInvariant hn E l δ b)
    {t : H} (ht' : t ∈ F.rotationLifts hc ht hn e δ) :
    weightedCharacter ((fun y => (rotationLabel y (toRotationDual m u) : ℂ)) ∘
      spectralSigns.{u,v,w,r} (μ := μ) hc ht hP hind h hx ha M E) t.val =
      q * ∑ v : RotationSigns u, hb.assignmentFactor u v.val * assignedTrace hn a u L J l v := by
  obtain ⟨r,hr⟩ := rotationMark_of_geometric hn E hl hb.geometric
  obtain ⟨p,hp⟩ := exists_matching_permutations hn u
  rw [weightedCharacter_subgroups hc ht hP hind h hx ha M E u hL hJ p hp hl.1
    ⟨r,hr.signature⟩ hr ht']
  congr 1
  exact Finset.sum_congr rfl fun v _ => congrArg₂ (· * ·)
    (hb.assignmentFactor_eq hl hr u v.val).symm (assignedTrace_eq hn a u hL hJ hl.1 v _ (hp v)).symm

end Frame
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
