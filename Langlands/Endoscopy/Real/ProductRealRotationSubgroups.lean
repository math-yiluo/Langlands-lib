import Langlands.Endoscopy.Real.ProductRealRotationBlockPoint

/-! # Two smaller Cartan character sums for sign-weighted characters -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open EllipticPlanes EllipticCohomology TorusCocycle RotationDatum
open RealReductive RealReductive.RealReductiveGroup CM Parameter Weil.Archimedean MeasureTheory
open scoped RealReductive

attribute [local instance] RotationDatum.galoisAction

namespace SignBlock

universe u v w r
variable {ι : Type} [LinearOrder ι]

/-- A smaller group with ordered weights `n`, evaluated on circle coordinates at
both parities. An empty list instead uses the projection of the empty determinant. -/
inductive IsClassTrace (n : ι → ℕ) : ((ι → Circle) → ℂ → ℂ) → Prop where
  | empty [IsEmpty ι] : IsClassTrace n (fun _ d => (1 + d) / 2)
  | cartan {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
      [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
      [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
      {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
      (hP : R.IsCartanPositiveSystem 𝔥 P) [PreconnectedSpace (R.cartanSubgroup 𝔥)]
      {s : Shape} {F : Frame R 𝔥 P s} (hind : LinearIndependent ℝ F.form)
      {m : ℕ} {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ}
      {k : s.I → ℕ} {D : RealData.{r} s} {x : RealSum}
      (h : MatchesOrthogonal x φ) (hx : Discrete D x k)
      (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] (C : Chamber s k)
      (e : ι ≃o Index s) (hk : n = C.weight ∘ e) :
      IsClassTrace n (Frame.blockTrace.{u,v,w,r} hc ht hind h hx μ C e)

theorem IsClassTrace.ratio_eq [Fintype ι] {n : ι → ℕ} {T : (ι → Circle) → ℂ → ℂ}
    (hT : IsClassTrace n T) (t : ι → Circle) (ht : delta (Circle.toUnits ∘ t) ≠ 0)
    {d : ℂ} (hd : d = 1 ∨ d = -1) : ratio n (Circle.toUnits ∘ t) d = T t d := by
  cases hT with
  | empty => simp [ratio,alternant,Matrix.det_isEmpty,delta]
  | cartan hc ht' hP hind h hx μ C e hk =>
    exact Frame.ratio_eq_blockTrace hc ht' hP hind h hx μ e hk t ht hd

/-- Pair the left parity with the complementary right parity for a total sign `d`. -/
def pairedTrace (z : ι → ℤˣ) (L : (Pos z → Circle) → ℂ → ℂ)
    (R : (Neg z → Circle) → ℂ → ℂ) (l : ι → Circle) (d : ℂ) : ℂ :=
  let a := L (fun i => l i)
  let b := R (fun i => l i)
  a 1 * b d + a (-1) * b (-d)

theorem ratioSum_eq_pairedTrace [Fintype ι] {z : ι → ℤˣ} (n : ι → ℕ)
    {L : (Pos z → Circle) → ℂ → ℂ} {R : (Neg z → Circle) → ℂ → ℂ}
    (hL : IsClassTrace (fun i : Pos z => n i) L) (hR : IsClassTrace (fun i : Neg z => n i) R)
    (l : ι → Circle) (h₁ : delta (fun i : Pos z => Circle.toUnits (l i)) ≠ 0)
    (h₂ : delta (fun i : Neg z => Circle.toUnits (l i)) ≠ 0) {d : ℂ} (hd : d = 1 ∨ d = -1) :
    ratioSum z n (Circle.toUnits ∘ l) d = pairedTrace z L R l d := by
  have hn : -d = 1 ∨ -d = -1 := by rcases hd with rfl | rfl <;> simp
  exact congrArg₂ (· + ·)
    (congrArg₂ (· * ·) (hL.ratio_eq (fun i => l i) h₁ (.inl rfl))
      (hR.ratio_eq (fun i => l i) h₂ hd))
    (congrArg₂ (· * ·) (hL.ratio_eq (fun i => l i) h₁ (.inr rfl))
      (hR.ratio_eq (fun i => l i) h₂ hn))

end SignBlock

open SignBlock
variable {s : Shape} {m : ℕ} {z : PairSigns m} {hn : s.NO = 2 * (m + 1)} {a : Move s}
  {k : s.I → ℕ} {C : Chamber s k} {l : Torus s}

theorem Chamber.blockValue_eq_pairedTrace (C : Chamber s k) (hn : s.NO = 2 * (m + 1))
    (a : Move s) (u : PairSigns m) (p : Equiv.Perm (Index s))
    {L : (Pos (chamberSigns hn u) → Circle) → ℂ → ℂ}
    {J : (Neg (chamberSigns hn u) → Circle) → ℂ → ℂ}
    (hL : IsClassTrace (fun i : Pos (chamberSigns hn u) => C.weight i) L)
    (hJ : IsClassTrace (fun i : Neg (chamberSigns hn u) => C.weight i) J)
    (hl : denominator (coords l) ≠ 0) :
    C.blockValue hn a u p (coords l) = pairedTrace (chamberSigns hn u) L J (l ∘ p) (flips a) := by
  have he : s.NO % 2 = 0 := by omega
  obtain ⟨h₁,h₂,_⟩ := block_denominators_ne he p (chamberSigns hn u) hl
  exact ratioSum_eq_pairedTrace C.weight hL hJ (l ∘ p) h₁ h₂ (flips_sign a)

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
  {d : ℝˣ} {e : Chart d z} (M : F.RotationModel hc ht hn e) (E : ComplexChart e)

local notation "H" => R.cartanSubgroup 𝔥
local notation "q" => identityComponentCartanNumeratorSign P P hc

theorem weightedCharacter_subgroups (u : PairSigns m)
    {L : (Pos (chamberSigns hn u) → Circle) → ℂ → ℂ}
    {J : (Neg (chamberSigns hn u) → Circle) → ℂ → ℂ}
    (hL : IsClassTrace (fun i : Pos (chamberSigns hn u) => C.weight i) L)
    (hJ : IsClassTrace (fun i : Neg (chamberSigns hn u) => C.weight i) J)
    (p : RotationSigns u → Equiv.Perm (Index s))
    (hp : ∀ v, chamberSigns hn v.val ∘ p v = chamberSigns hn u)
    (hl : denominator (coords l) ≠ 0)
    {δ : EvenOrthogonal.full m d} (b : RotationSigns z) (hb : RotationMark hn E l δ b.val)
    {t : H} (ht' : t ∈ F.rotationLifts hc ht hn e δ) :
    weightedCharacter ((fun y => (rotationLabel y (toRotationDual m u) : ℂ)) ∘
      spectralSigns.{u,v,w,r} (μ := μ) hc ht hP hind h hx ha M E) t.val =
      q * ∑ v : RotationSigns u, blockScalar hn u v.val b (coords l) *
        pairedTrace (chamberSigns hn u) L J (l ∘ p v) (flips a) := by
  rw [weightedCharacter_blocks hc ht hP hind h hx ha M E u p hp hl b hb ht']
  simp_rw [fun p' => C.blockValue_eq_pairedTrace hn a u p' hL hJ hl]

theorem RotationSection.transform_subgroups {hl : StrongRotation (coords l)}
    (S : F.RotationSection hc ht hn E hl) (u : PairSigns m)
    {L : (Pos (chamberSigns hn u) → Circle) → ℂ → ℂ}
    {J : (Neg (chamberSigns hn u) → Circle) → ℂ → ℂ}
    (hL : IsClassTrace (fun i : Pos (chamberSigns hn u) => C.weight i) L)
    (hJ : IsClassTrace (fun i : Neg (chamberSigns hn u) => C.weight i) J)
    (p : RotationSigns u → Equiv.Perm (Index s))
    (hp : ∀ v, chamberSigns hn v.val ∘ p v = chamberSigns hn u) (w' : RotationDual m) :
    S.transform ((fun y => (rotationLabel y (toRotationDual m u) : ℂ)) ∘
      spectralSigns.{u,v,w,r} (μ := μ) hc ht hP hind h hx ha M E) w' =
      q * ∑ v : RotationSigns u, rotationTransform (z := z) 1 (w' * toRotationDual m v.val) *
        blockScalar hn u v.val (⟨z,rfl⟩ : RotationSigns z) (coords l) *
          pairedTrace (chamberSigns hn u) L J (l ∘ p v) (flips a) := by
  rw [RotationSection.transform_blocks hc ht hP hind h hx ha M E S u p hp w']
  simp_rw [fun p' => C.blockValue_eq_pairedTrace hn a u p' hL hJ hl.1]

end Frame
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
