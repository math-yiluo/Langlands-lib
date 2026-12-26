import Langlands.Endoscopy.Real.ProductRealRotationCross

/-! # Block quotients in the weighted character on marked elliptic rotations -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open EllipticPlanes EllipticCohomology TorusCocycle RotationDatum
open RealReductive RealReductive.RealReductiveGroup CM Parameter Weil.Archimedean MeasureTheory
open scoped RealReductive

attribute [local instance] RotationDatum.galoisAction

variable {s : Shape} {m : ℕ} {z : PairSigns m} {hn : s.NO = 2 * (m + 1)} {a : Move s}

theorem SignBlock.cross_permute {ι : Type*} [Fintype ι] {u v : ι → ℤˣ}
    (p : Equiv.Perm ι) (hp : v ∘ p = u) (t : ι → ℂˣ) :
    cross u (t ∘ p) = cross v t := by
  subst u
  apply Fintype.prod_equiv (p.subtypeEquiv (p := fun i => (v ∘ p) i = 1)
    (q := fun i => v i = 1) fun _ => Iff.rfl)
  intro i
  apply Fintype.prod_equiv (p.subtypeEquiv (p := fun i => (v ∘ p) i ≠ 1)
    (q := fun i => v i ≠ 1) fun _ => Iff.rfl)
  intro j
  rfl

/-- The coefficient of a block assignment, including the marking and reference signs. -/
def blockScalar (hn : s.NO = 2 * (m + 1)) (u v : PairSigns m)
    (r : RotationSigns z) (t : Coordinates s) : ℂ :=
  ((signLabel m r.val v / signLabel m z u : ℂˣ) : ℂ) *
    SignBlock.shuffle (chamberSigns hn u) / SignBlock.cross (chamberSigns hn v) t

theorem blockScalar_ne_zero (hn : s.NO = 2 * (m + 1)) (u v : PairSigns m)
    (r : RotationSigns z) {t : Coordinates s} (ht : denominator t ≠ 0) :
    blockScalar hn u v r t ≠ 0 := by
  have hs := SignBlock.shuffle_sq (chamberSigns hn u)
  have he : s.NO % 2 = 0 := by omega
  have hc := (block_denominators_ne he 1 (chamberSigns hn v) ht).2.2
  exact div_ne_zero (mul_ne_zero (Units.ne_zero _) (left_ne_zero_of_mul_eq_one hs)) hc

theorem blockScalar_marking (hn : s.NO = 2 * (m + 1)) (u v : PairSigns m)
    (r : RotationSigns z) (t : Coordinates s) :
    blockScalar hn u v r t = (rotationLabel r (toRotationDual m v) : ℂ) *
      blockScalar hn u v (⟨z,rfl⟩ : RotationSigns z) t := by
  have h : rotationLabel r (toRotationDual m v) * (signLabel m z v / signLabel m z u) =
      signLabel m r.val v / signLabel m z u := by
    rw [rotationLabel_apply,map_div,MonoidHom.div_apply,div_mul_div_cancel]
  unfold blockScalar
  rw [← h,Units.val_mul,mul_assoc,mul_div_assoc]

namespace Chamber
variable {k : s.I → ℕ} (C : Chamber s k)

/-- The sum of products of parity quotients for a placement of the two blocks. -/
def blockValue (hn : s.NO = 2 * (m + 1)) (a : Move s) (u : PairSigns m)
    (p : Equiv.Perm (Index s)) (t : Coordinates s) : ℂ :=
  SignBlock.ratioSum (chamberSigns hn u) C.weight (t ∘ p) (flips a)

theorem signFibre_quotient (hn : s.NO = 2 * (m + 1)) (a : Move s) (u v : PairSigns m)
    (p : Equiv.Perm (Index s)) (hp : chamberSigns hn v ∘ p = chamberSigns hn u)
    (t : Coordinates s) :
    C.signFibre hn a u v t / denominator t =
      SignBlock.shuffle (chamberSigns hn u) * C.blockValue hn a u p t /
        SignBlock.cross (chamberSigns hn v) t := by
  rw [C.signFibre_blocks hn a u v p hp,C.placedBlocks_div,SignBlock.cross_permute p hp]
  rfl

theorem blockValue_eq (hn : s.NO = 2 * (m + 1)) (a : Move s) (u v : PairSigns m)
    (p p' : Equiv.Perm (Index s)) (hp : chamberSigns hn v ∘ p = chamberSigns hn u)
    (hp' : chamberSigns hn v ∘ p' = chamberSigns hn u)
    {t : Coordinates s} (ht : denominator t ≠ 0) :
    C.blockValue hn a u p t = C.blockValue hn a u p' t := by
  have he : s.NO % 2 = 0 := by omega
  have hc : SignBlock.cross (chamberSigns hn v) t ≠ 0 :=
    (block_denominators_ne he 1 (chamberSigns hn v) ht).2.2
  have h := (C.signFibre_quotient hn a u v p hp t).symm.trans
    (C.signFibre_quotient hn a u v p' hp' t)
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (SignBlock.shuffle_sq _))
    ((div_left_inj' hc).mp h)

theorem markedQuotient_blocks (hn : s.NO = 2 * (m + 1)) (a : Move s) (u : PairSigns m)
    (p : RotationSigns u → Equiv.Perm (Index s))
    (hp : ∀ v, chamberSigns hn v.val ∘ p v = chamberSigns hn u)
    (r : RotationSigns z) (t : Coordinates s) :
    C.markedAlternant hn a (fun y => (rotationLabel y (toRotationDual m u) : ℂ)) r t /
      denominator t = ∑ v : RotationSigns u, blockScalar hn u v.val r t * C.blockValue hn a u (p v) t := by
  rw [C.markedAlternant_blocks hn a u p hp,Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [mul_div_assoc,C.placedBlocks_div,SignBlock.cross_permute (p v) (hp v),blockScalar,blockValue]
  ring

end Chamber
namespace Frame

universe u v w r
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P) [PreconnectedSpace (R.cartanSubgroup 𝔥)]
  {F : Frame R 𝔥 P s} (hind : LinearIndependent ℝ F.form)
  {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ}
  {k : s.I → ℕ} {C : Chamber s k} {D : RealData.{r} s} {x : RealSum}
  (h : MatchesOrthogonal x φ) (hx : Discrete D x k) (ha : OrientedSpectrum φ (C.exponent a))
  {d : ℝˣ} {e : Chart d z} (M : F.RotationModel hc ht hn e) (E : ComplexChart e)

local notation "H" => R.cartanSubgroup 𝔥
local notation "q" => identityComponentCartanNumeratorSign P P hc
variable {l : Torus s}

/-- Sign-weighted character values as products of lower rank parity quotients. -/
theorem weightedCharacter_blocks (u : PairSigns m)
    (p : RotationSigns u → Equiv.Perm (Index s))
    (hp : ∀ v, chamberSigns hn v.val ∘ p v = chamberSigns hn u)
    (hl : denominator (coords l) ≠ 0)
    {δ : EvenOrthogonal.full m d} (b : RotationSigns z) (hb : RotationMark hn E l δ b.val)
    {t : H} (ht' : t ∈ F.rotationLifts hc ht hn e δ) :
    weightedCharacter ((fun y => (rotationLabel y (toRotationDual m u) : ℂ)) ∘
      spectralSigns.{u,v,w,r} (μ := μ) hc ht hP hind h hx ha M E) t.val =
      q * ∑ v : RotationSigns u, blockScalar hn u v.val b (coords l) *
        C.blockValue hn a u (p v) (coords l) := by
  rw [weightedCharacter_of_rotationLift hc ht hP hind h hx ha M E _ hl b hb ht',
    mul_div_assoc,C.markedQuotient_blocks hn a u p hp]

/-- In the transform of the sign-weighted character each assignment contributes
its reference scalar times a character sum over the real signature. -/
theorem RotationSection.transform_blocks {hl : StrongRotation (coords l)}
    (L : F.RotationSection hc ht hn E hl) (u : PairSigns m)
    (p : RotationSigns u → Equiv.Perm (Index s))
    (hp : ∀ v, chamberSigns hn v.val ∘ p v = chamberSigns hn u) (w' : RotationDual m) :
    L.transform ((fun y => (rotationLabel y (toRotationDual m u) : ℂ)) ∘
      spectralSigns.{u,v,w,r} (μ := μ) hc ht hP hind h hx ha M E) w' =
      q * ∑ v : RotationSigns u, rotationTransform (z := z) 1 (w' * toRotationDual m v.val) *
        blockScalar hn u v.val (⟨z,rfl⟩ : RotationSigns z) (coords l) *
          C.blockValue hn a u (p v) (coords l) := by
  rw [RotationSection.transform_marked hc ht hP hind h hx ha M E]
  simp only [rotationTransform,mul_div_assoc,C.markedQuotient_blocks hn a u p hp,
    Pi.one_apply,map_mul,Units.val_mul,mul_one,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun b _ => ?_
  rw [blockScalar_marking hn u v.val b]
  ring

end Frame
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
