import Langlands.Endoscopy.Real.ProductRealRotationSpectrum

/-! # The weighted character formula on marked elliptic rotations -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open EllipticPlanes EllipticCohomology TorusCocycle RotationDatum
open RealReductive RealReductive.RealReductiveGroup CM Parameter Weil.Archimedean MeasureTheory
open scoped RealReductive

attribute [local instance] RotationDatum.galoisAction

variable {s : Shape} {m : ℕ} {z : PairSigns m} {hn : s.NO = 2 * (m + 1)} {a : Move s}

/-- Pull a marking back along the plane permutation, retaining the signature. -/
def reorderSigns (hn : s.NO = 2 * (m + 1)) (p : Move s) (r : RotationSigns z) : RotationSigns z :=
  ⟨planeSigns hn p r.val,(placementSigns hn r.val p).property.trans r.property⟩

theorem reorderSigns_moveSubstitution (hn : s.NO = 2 * (m + 1)) (p b : Move s)
    (r : RotationSigns z) : reorderSigns hn (moveSubstitution p b) r =
      reorderSigns hn b (reorderSigns hn p r) :=
  Subtype.ext (planeSigns_moveSubstitution hn p b r.val)

namespace Chamber
variable {k : s.I → ℕ} (C : Chamber s k)

/-- The type D alternant with a spectral weight determined by the marked planes. -/
def markedAlternant (hn : s.NO = 2 * (m + 1)) (a : Move s) (f : RotationSigns z → ℂ)
    (r : RotationSigns z) (t : Coordinates s) : ℂ :=
  ∑ b : ParityMoves a, f (reorderSigns hn b.val r) * ((b.val.1.sign : ℤ) : ℂ) *
    ∏ j, (act b.val t j : ℂ) ^ C.weight j

theorem markedAlternant_one (hn : s.NO = 2 * (m + 1)) (a : Move s) (r : RotationSigns z)
    (t : Coordinates s) : C.markedAlternant hn a 1 r t = C.parityAlternant a t := by
  simp [markedAlternant,parityAlternant]

theorem markedAlternant_act (hn : s.NO = 2 * (m + 1)) (a : Move s) (f : RotationSigns z → ℂ)
    (r : RotationSigns z) (t : Coordinates s) (p : Move s) (hp : flips p = 1) :
    C.markedAlternant hn a f (reorderSigns hn p r) (act p t) =
      ((p.1.sign : ℤ) : ℂ) * C.markedAlternant hn a f r t := by
  let e : Equiv.Perm (ParityMoves a) := (moveSubstitution p).subtypeEquiv fun b => by
    change flips a = flips b ↔ flips a = flips (moveSubstitution p b)
    rw [flips_moveSubstitution,hp,one_mul]
  rw [markedAlternant,markedAlternant,Finset.mul_sum]
  apply Fintype.sum_equiv e
  intro b
  change _ = ((p.1.sign : ℤ) : ℂ) * (f (reorderSigns hn (moveSubstitution p b.val) r) *
    (((p.1 * b.val.1).sign : ℤ) : ℂ) * ∏ j, (act (moveSubstitution p b.val) t j : ℂ) ^ C.weight j)
  rw [reorderSigns_moveSubstitution,act_moveSubstitution,Equiv.Perm.sign_mul,Units.val_mul,Int.cast_mul]
  rcases Int.units_eq_one_or p.1.sign with h|h <;> simp [h]

theorem markedQuotient_act (hn : s.NO = 2 * (m + 1)) (a : Move s) (f : RotationSigns z → ℂ)
    (r : RotationSigns z) (t : Coordinates s) (p : Move s) (hp : flips p = 1) (q : ℂ) :
    q * C.markedAlternant hn a f (reorderSigns hn p r) (act p t) / denominator (act p t) =
      q * C.markedAlternant hn a f r t / denominator t := by
  rw [C.markedAlternant_act hn a f r t p hp,denominator_act,orientation,hp,one_pow,one_mul,mul_left_comm]
  exact mul_div_mul_left _ _ (by exact_mod_cast p.1.sign.ne_zero)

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

local notation "B" => R.rhoCover 𝔥 P
local notation "H" => R.cartanSubgroup 𝔥
local notation "hh" => IsCompactCartan.isThetaStableCartan R ht
local notation "q" => identityComponentCartanNumeratorSign P P hc

variable (f : RotationSigns z → ℂ)

theorem orientedSum_eq_markedAlternant (y : B) :
    F.orientedSum (exponentWeights hc ht hP (f ∘ spectralSigns.{u,v,w,r} (μ := μ) hc ht hP hind h hx ha M E)) y =
      (F.coverFactor y : ℂ) * (q * C.markedAlternant hn a f ⟨z,rfl⟩ (F.values y.val.1)) := by
  let _ := finite_orientedSpectrum h hx
  let _ := Fintype.ofFinite {e : Index s → ℤ // OrientedSpectrum φ e}
  rw [orientedSum,finsum_eq_sum_of_fintype,← Equiv.sum_comp (ha.moveEquiv h hx),
    Chamber.markedAlternant,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [exponentWeights_eq hc ht hP hind h hx,Function.comp_apply]
  rw [show (classPartition.{u,v,w,r} (μ := μ) hc ht hP hind h hx (ha.moveEquiv h hx b)).1 =
    placementClass hc ht hP hind h hx ha b from rfl,spectralSigns_placementClass]
  change f (reorderSigns hn b.val ⟨z,rfl⟩) * parameterSign hc P (F.weightForm (C.exponent b.val)) *
    (F.weightLift (C.exponent b.val) y : ℂ) = _
  have hev : s.NO % 2 = 0 := by omega
  rw [parameterSign_exponent hc ht hP hind,orientation,hev,pow_zero,one_mul,
    weightLift_values,C.exponent_values]
  ring

theorem weightedCharacter_eq_markedAlternant (t : H) (hr : R.IsRegular (t.val : G)) :
    weightedCharacter (f ∘ spectralSigns.{u,v,w,r} (μ := μ) hc ht hP hind h hx ha M E) t.val =
      q * C.markedAlternant hn a f ⟨z,rfl⟩ (F.values t) / denominator (F.values t) := by
  apply (eq_div_iff (F.denominator_values_ne hc ht hP t hr)).mpr
  rw [mul_comm]
  obtain ⟨y,rfl⟩ := R.rhoCoverProjection_surjective 𝔥 P t
  have hy : y ∈ R.rhoCoverRegularSet 𝔥 P := fun α hα =>
    cartanRootCharacter_ne_one_of_regular hc hh (hP.isCartanRoot hα) _ hr
  have he := exponentWeights_spec hc ht hP hind h hx
    (f ∘ spectralSigns.{u,v,w,r} (μ := μ) hc ht hP hind h hx ha M E) y hy
  rw [F.weylDenominator_values hc ht hP,orientedSum_eq_markedAlternant,mul_assoc] at he
  exact mul_left_cancel₀ (F.coverFactor y).ne_zero he

variable {l : Torus s}

theorem weightedCharacter_of_rotationLift (hl : denominator (coords l) ≠ 0)
    {δ : EvenOrthogonal.full m d} (b : RotationSigns z) (hb : RotationMark hn E l δ b.val)
    {t : H} (ht' : t ∈ F.rotationLifts hc ht hn e δ) :
    weightedCharacter (f ∘ spectralSigns.{u,v,w,r} (μ := μ) hc ht hP hind h hx ha M E) t.val =
      q * C.markedAlternant hn a f b (coords l) / denominator (coords l) := by
  have hr := F.regular_of_mem_rotationLifts hc ht hP hl hb.mem ht'
  obtain ⟨p,hp,he,hs⟩ := (F.mem_rotationLifts_iff hc ht hl hb t).mp ht'
  have hsign : reorderSigns hn p (⟨z,rfl⟩ : RotationSigns z) = b := Subtype.ext hs
  rw [weightedCharacter_eq_markedAlternant hc ht hP hind h hx ha M E f t hr,he,← hsign,
    C.markedQuotient_act hn a f _ _ p hp]

/-- The displayed function of the dual signs uses only the marked alternants,
so it is independent of all choices in the section. -/
theorem RotationSection.transform_marked {hl : StrongRotation (coords l)}
    (L : F.RotationSection hc ht hn E hl) :
    L.transform (f ∘ spectralSigns.{u,v,w,r} (μ := μ) hc ht hP hind h hx ha M E) =
      rotationTransform (fun b => q * C.markedAlternant hn a f b (coords l) / denominator (coords l)) := by
  unfold transform
  rw [classTransform_eq]
  apply congrArg (rotationTransform (z := z))
  funext b
  have hb := L.mark ((rationalSigns hn E hl).symm b)
  rw [Equiv.apply_symm_apply] at hb
  exact weightedCharacter_of_rotationLift hc ht hP hind h hx ha M E f hl.1 b hb
    ⟨1,(one_mul _).trans (mul_one _).symm⟩

end Frame
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
