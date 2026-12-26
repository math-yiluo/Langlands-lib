import Langlands.Endoscopy.Real.ProductRealRotationAlternant

/-! # Transport of dual signs in the marked alternant -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open EllipticPlanes EllipticCohomology TorusCocycle RotationDatum
open RealReductive RealReductive.RealReductiveGroup CM Parameter Weil.Archimedean MeasureTheory
open scoped RealReductive

attribute [local instance] RotationDatum.galoisAction

variable {s : Shape} {m : ℕ} {z : PairSigns m} {hn : s.NO = 2 * (m + 1)} {a : Move s}

/-- Push the signs on the weight planes forward to the planes in the chart. -/
def pushSigns (hn : s.NO = 2 * (m + 1)) (b : Move s) : PairSigns m →* PairSigns m where
  toFun t := t ∘ (planeOrder hn b).symm
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Transport on the dual of the relative sign group. -/
def pushDual (hn : s.NO = 2 * (m + 1)) (b : Move s) : RotationDual m →* RotationDual m :=
  QuotientGroup.lift _ ((toRotationDual m).comp (pushSigns hn b)) (by
    rintro _ ⟨u,rfl⟩
    rw [MonoidHom.mem_ker]
    exact QuotientGroup.eq_one_iff _ |>.mpr ⟨u,rfl⟩)

theorem pushDual_apply (hn : s.NO = 2 * (m + 1)) (b : Move s) (t : PairSigns m) :
    pushDual hn b (toRotationDual m t) = toRotationDual m (pushSigns hn b t) := rfl

theorem signLabel_planeSigns (hn : s.NO = 2 * (m + 1)) (b : Move s) (g t : PairSigns m) :
    signLabel m (planeSigns hn b g) t = signLabel m g (pushSigns hn b t) := by
  change (∏ i, if g (planeOrder hn b i) = 1 then 1 else ellipticSigns m t i) =
    ∏ i, if g i = 1 then 1 else ellipticSigns m t ((planeOrder hn b).symm i)
  apply Fintype.prod_equiv (planeOrder hn b)
  intro i
  rw [Equiv.symm_apply_apply]

/-- The translation term measures the change of reference marking. -/
theorem rotationLabel_reorderSigns (hn : s.NO = 2 * (m + 1)) (b : Move s)
    (r : RotationSigns z) (u : RotationDual m) :
    rotationLabel (reorderSigns hn b r) u =
      rotationLabel (placementSigns hn z b) u * rotationLabel r (pushDual hn b u) := by
  obtain ⟨t,rfl⟩ := QuotientGroup.mk'_surjective (diagonalSigns m).range u
  change rotationLabel _ (toRotationDual m t) =
    rotationLabel _ (toRotationDual m t) * rotationLabel _ (pushDual hn b (toRotationDual m t))
  rw [pushDual_apply,rotationLabel_apply,rotationLabel_apply,rotationLabel_apply,
    ← signLabel_planeSigns hn b,← MonoidHom.mul_apply,← map_mul]
  have he : (reorderSigns hn b r).val / z =
      (placementSigns hn z b).val / z * planeSigns hn b (r.val / z) := by
    funext i
    change r.val (planeOrder hn b i) / z i =
      z (planeOrder hn b i) / z i * (r.val (planeOrder hn b i) / z (planeOrder hn b i))
    rw [mul_comm,div_mul_div_cancel]
  rw [he]

namespace Chamber
variable {k : s.I → ℕ} (C : Chamber s k)

/-- The contribution of the placements taking the spectral sign class `u` to `v`. -/
def dualAlternant (hn : s.NO = 2 * (m + 1)) (a : Move s) (z : PairSigns m)
    (u v : RotationDual m) (t : Coordinates s) : ℂ :=
  ∑ b : ParityMoves a with pushDual hn b.val u = v,
    (rotationLabel (placementSigns hn z b.val) u : ℂ) * ((b.val.1.sign : ℤ) : ℂ) *
      ∏ j, (act b.val t j : ℂ) ^ C.weight j

theorem markedAlternant_label (hn : s.NO = 2 * (m + 1)) (a : Move s) (u : RotationDual m)
    (r : RotationSigns z) (t : Coordinates s) :
    C.markedAlternant hn a (fun y => (rotationLabel y u : ℂ)) r t =
      ∑ v, (rotationLabel r v : ℂ) * C.dualAlternant hn a z u v t := by
  unfold markedAlternant dualAlternant
  simp only [Finset.mul_sum,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    rotationLabel_reorderSigns,Units.val_mul]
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

local notation "B" => R.rhoCover 𝔥 P
local notation "H" => R.cartanSubgroup 𝔥
local notation "hh" => IsCompactCartan.isThetaStableCartan R ht
local notation "q" => identityComponentCartanNumeratorSign P P hc
variable {l : Torus s}

/-- Character values at a marked lift grouped by the transported dual class. -/
theorem weightedCharacter_label (u : RotationDual m) (hl : denominator (coords l) ≠ 0)
    {δ : EvenOrthogonal.full m d} (b : RotationSigns z) (hb : RotationMark hn E l δ b.val)
    {t : H} (ht' : t ∈ F.rotationLifts hc ht hn e δ) :
    weightedCharacter ((fun y => (rotationLabel y u : ℂ)) ∘
      spectralSigns.{u,v,w,r} (μ := μ) hc ht hP hind h hx ha M E) t.val =
      q * (∑ v, (rotationLabel b v : ℂ) * C.dualAlternant hn a z u v (coords l)) /
        denominator (coords l) := by
  rw [weightedCharacter_of_rotationLift hc ht hP hind h hx ha M E _ hl b hb ht',
    C.markedAlternant_label]

/-- The transform involves the character sum of the signature slice at `w * v`. -/
theorem RotationSection.transform_label {hl : StrongRotation (coords l)}
    (L : F.RotationSection hc ht hn E hl) (u w' : RotationDual m) :
    L.transform ((fun y => (rotationLabel y u : ℂ)) ∘
      spectralSigns.{u,v,w,r} (μ := μ) hc ht hP hind h hx ha M E) w' =
      q * (∑ v, rotationTransform (z := z) 1 (w' * v) * C.dualAlternant hn a z u v (coords l)) /
        denominator (coords l) := by
  rw [RotationSection.transform_marked hc ht hP hind h hx ha M E]
  simp only [rotationTransform,C.markedAlternant_label,Pi.one_apply,map_mul,Units.val_mul,
    mul_one,Finset.sum_mul,Finset.mul_sum,Finset.sum_div]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro b _
  ring

end Frame
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
