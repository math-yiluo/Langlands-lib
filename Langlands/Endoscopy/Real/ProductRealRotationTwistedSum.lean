import Langlands.Endoscopy.Real.ProductRealRotationStablePacket

/-! # The twisted elliptic sum as a transform on the same occurrence quotient -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open EllipticPlanes EllipticCohomology TorusCocycle SignBlock
open RealReductive RealReductive.RealReductiveGroup CM Parameter Weil.Archimedean MeasureTheory
open scoped RealReductive
open EllipticCorner (alternating alternating_signature)
open EllipticSum (Stabilizer)
open EllipticConnected (halfDim)
open EllipticSliced (characterTerm expand_real)
open EvenOrthogonal (Half)

variable {m : ℕ} {z t : PairSigns m} {d : ℝˣ} {e : Chart d z} {b : Half m → ℕ}
  {u : CompactElliptic m}

/-- The portion of the signed Weyl sum with a given assignment of plane signs,
including the common sign and without a coefficient from the dual group. -/
def twistedEntry (t : PairSigns m) (b : Half m → ℕ) (u : CompactElliptic m) (y : PairSigns m) : ℂ :=
  (-1 : ℂ) ^ halfDim m * ∑ w : SignedOrder m,
    if w.pullSigns t = y then characterTerm b w u else 0

theorem twistedEntry_zero {y : PairSigns m} (hy : y none ≠ t none) : twistedEntry t b u y = 0 := by
  have h (w : SignedOrder m) : w.pullSigns t ≠ y := fun he =>
    hy (((realEllipticWeylSum m t).1 y).mp ⟨w,he⟩).1
  simp [twistedEntry,h]

theorem twistedEntry_transform (ht : positivePlanes t = positivePlanes z)
    (r : PairSigns m) (hb : b none = 0) (c : EllipticSum.Section t)
    (x : Stabilizer t → CompactElliptic m)
    (hx : ∀ v i, x v (some i) = v.val.pullCircle u (some i)) :
    rotationTransform (fun y : RotationSigns z => twistedEntry t b u y.val) (toRotationDual m r) =
      EllipticSliced.realSum c z r b x := by
  rw [expand_real realEllipticWeylSum c z r b hb x hx]
  simp only [rotationTransform,rotationLabel_apply,twistedEntry, mul_left_comm _ ((-1 : ℂ) ^ halfDim m),
    ← Finset.mul_sum]
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hw := (((realEllipticWeylSum m t).1 (w.pullSigns t)).mp ⟨w,rfl⟩).2
  let y : RotationSigns z := ⟨w.pullSigns t,hw.trans ht⟩
  rw [Finset.sum_eq_single y]
  · simp [y]
  · intro y' _ hn
    have he : w.pullSigns t ≠ y'.val := fun he => hn (Subtype.ext he.symm)
    simp [he]
  · simp

variable {s : Shape} {hn : s.NO = 2 * (m + 1)} {χ : RealWeil →* ℤˣ}
  {φ : OrthogonalSection m χ} {n : ℕ} (B : OrthogonalBlocks φ.toFull (Fin n))
  (ho : Nonempty (OrderedPresentation hn φ))
local notation "Ω" => B.family.SOEven (And.left (orthogonalBlockCentralizer φ.toFull B))

/-- Occurrence coordinates from absolute weight order, independent of a chosen presentation. -/
def supportComponent : RotationDual m ≃ Ω :=
  let T := Classical.choice ho
  (componentEquiv T.isLift B T.data.E T.data.signs).toEquiv.trans Multiplicative.toAdd

universe v w r p
variable {k : s.I → ℕ} {C : Chamber s k} {a : Move s}
  {D : RealData.{r} s} {x : RealSum} (h : MatchesOrthogonal x φ) (hx : Discrete D x k)
  (ha : OrientedSpectrum φ (C.exponent a)) {f : EllipticLift m χ} {hf : IsEllipticLift f}
  (S : Presentation hn hf φ (C.exponent (unpermuted a)))

include h hx ha in
theorem supportComponent_apply (r : PairSigns m) :
    supportComponent B ho (toRotationDual m r) = (componentMap B (specialEquiv φ (S.E r))).toAdd := by
  let T := Classical.choice ho
  change (componentMap B (specialEquiv φ (T.data.E r))).toAdd = _
  rw [T.signs_eq h hx ha S]

namespace Frame

variable {A : Type p} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {F : Frame R 𝔥 P s} {μ : Measure R.zeroGroup}
  (hs : Function.Bijective (fun X : F.OrientedClasses.{p,v,w} μ φ => supportSigns hn z X))

/-- Transform any scalar array using the pairing of `alternatingPacket`. -/
def alternatingTransform (e : Chart d z) (B : OrthogonalBlocks φ.toFull (Fin n))
    (ho : Nonempty (OrderedPresentation hn φ)) (f : F.OrientedClasses.{p,v,w} μ φ → ℂ)
    (i : B.family.SOEven (And.left (orthogonalBlockCentralizer φ.toFull B))) : ℂ :=
  ∑ᶠ X, alternatingPairing e B ho X i * f X

theorem alternatingPairing_component (X : F.OrientedClasses.{p,v,w} μ φ) (r : RotationDual m) :
    alternatingPairing e B ho X (supportComponent B ho r) =
      (rotationLabel (RotationSigns.changeBase (alternating_signature e) (supportSigns hn z X)) r : ℂ) := by
  let T := Classical.choice ho
  let y := RotationSigns.changeBase (alternating_signature e) (supportSigns hn z X)
  let V := componentEquiv T.isLift B T.data.E T.data.signs
  change (rotationLabel y (V.symm (V r)) : ℂ) = _
  rw [MulEquiv.symm_apply_apply]

local notation "U" => Equiv.trans (Equiv.ofBijective _ hs) (RotationSigns.changeBase (alternating_signature e))

theorem alternatingTransform_component (f : F.OrientedClasses.{p,v,w} μ φ → ℂ) (r : RotationDual m) :
    alternatingTransform e B ho f (supportComponent B ho r) =
      rotationTransform (fun y => f ((U).symm y)) r := by
  rw [alternatingTransform,← finsum_comp_equiv (U).symm,finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [alternatingPairing_component]
  change (rotationLabel (U ((U).symm y)) r : ℂ) * _ = _
  rw [Equiv.apply_symm_apply]

include hs in
theorem alternatingTransform_inversion (f : F.OrientedClasses.{p,v,w} μ φ → ℂ) (X : F.OrientedClasses.{p,v,w} μ φ) :
    (∑ᶠ i : Ω, alternatingPairing e B ho X i * alternatingTransform e B ho f i) /
      (2 : ℂ) ^ m = f X := by
  rw [← finsum_comp_equiv (supportComponent B ho), finsum_eq_sum_of_fintype]
  simp only [alternatingPairing_component,alternatingTransform_component B ho hs]
  have he := rotationTransform_inversion (fun y => f ((U).symm y)) (U X)
  rw [Equiv.symm_apply_apply] at he
  exact he

/-- Scalar assigned to a class by the signed orders at the twisted point. -/
def twistedValue (hn : s.NO = 2 * (m + 1)) (z t : PairSigns m) (b : Half m → ℕ)
    (u : CompactElliptic m) (X : F.OrientedClasses.{p,v,w} μ φ) : ℂ := twistedEntry t b u (supportSigns hn z X).val

include hs in
theorem alternatingTransform_twisted {j : Chart d t} (J : ComplexChart j) (r : PairSigns m)
    (hb : b none = 0) (c : EllipticSum.Section t)
    {δ : EvenOrthogonal.full m d} (hδ : J.Realizes δ u)
    (g : Stabilizer t → EvenOrthogonal.special m d) (y : Stabilizer t → CompactElliptic m)
    (hy : ∀ v, J.HasOrder (g v).val v.val ∧ J.Realizes ((g v).val⁻¹ * δ * (g v).val) (y v)) :
    alternatingTransform e B ho (fun X : F.OrientedClasses.{p,v,w} μ φ => twistedValue hn z t b u X)
      (supportComponent B ho (toRotationDual m r)) = EllipticSliced.realSum c (alternating m) r b y := by
  rw [alternatingTransform_component B ho hs]
  have ht := (chart_signature e j).trans (alternating_signature e).symm
  have hy' (v : Stabilizer t) (i : Fin m) := EllipticSum.conjugate_coordinates J hδ (hy v).1 (hy v).2 i
  rw [← twistedEntry_transform ht r hb c y hy']
  congr 1
  funext v
  change twistedEntry t b u (U ((U).symm v)).val = _
  rw [Equiv.apply_symm_apply]

end Frame

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
