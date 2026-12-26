import Langlands.Endoscopy.Real.ProductRealChartDescent
import Langlands.Endoscopy.Real.ProductRealStrongRotation
import Langlands.Endoscopy.Real.ProductRealRotationValues

/-! # Real points of a strongly regular geometric rotation orbit -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real

open EllipticPlanes EllipticCohomology
open EvenOrthogonal (Space full special det matrix matrix_det mem_special_iff)

namespace EllipticPlanes

variable {m : ℕ} {d : ℝˣ} {g x y : full m (complexUnit d)} {δ γ : full m d}

private theorem pairing_star (x y : Space m ℂ) :
    EvenOrthogonal.pairing m (complexUnit d) (star x) (star y) =
      star (EvenOrthogonal.pairing m (complexUnit d) x y) := by
  simp [EvenOrthogonal.pairing,complexUnit,star_mul']

/-- The real structure on the full complex orthogonal group in rational coordinates. -/
def orthogonalConj (m : ℕ) (d : ℝˣ) : full m (complexUnit d) →* full m (complexUnit d) where
  toFun g := ⟨{
    toFun := fun v => star (g.val (star v))
    invFun := fun v => star (g.val.symm (star v))
    left_inv := fun v => by simp
    right_inv := fun v => by simp
    map_add' := fun v w => by simp
    map_smul' := fun c v => by simp [star_smul] },by
      intro v w
      change EvenOrthogonal.pairing m (complexUnit d)
        (star (g.val (star v))) (star (g.val (star w))) = _
      rw [pairing_star]
      have he : EvenOrthogonal.pairing m (complexUnit d) (g.val (star v)) (g.val (star w)) =
          EvenOrthogonal.pairing m (complexUnit d) (star v) (star w) := g.property _ _
      rw [he,pairing_star,star_star]
      rfl⟩
  map_one' := by
    refine Subtype.ext (LinearEquiv.ext fun v => ?_)
    exact star_star v
  map_mul' g k := by
    refine Subtype.ext (LinearEquiv.ext fun v => ?_)
    change star (g.val (k.val (star v))) = star (g.val (star (star (k.val (star v)))))
    rw [star_star]

theorem orthogonalConj_matrix (g : full m (complexUnit d)) :
    matrix (orthogonalConj m d g) = (starRingEnd ℂ).mapMatrix (matrix g) := by
  ext i j
  have hj : star (Pi.single j 1 : Space m ℂ) = Pi.single j 1 := by
    funext k
    by_cases h : k = j <;> simp [h]
  change star (g.val (star (Pi.single j 1)) i) = star (g.val (Pi.single j 1) i)
  rw [hj]

theorem orthogonalConj_special (hg : g ∈ special m (complexUnit d)) :
    orthogonalConj m d g ∈ special m (complexUnit d) := by
  rw [mem_special_iff,orthogonalConj_matrix,← RingHom.map_det,(mem_special_iff _).mp hg,map_one]

theorem ExtendsReal.fixed (hx : ExtendsReal x δ) : orthogonalConj m d x = x := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  change star (x.val (star v)) = x.val v
  rw [hx.conjugation,star_star]

/-- The relative Galois element of a conjugator between real points centralizes
its source, with determinant one for a special conjugator. -/
theorem galois_centralizes (hx : ExtendsReal x δ) (hy : ExtendsReal y γ)
    (hg : g * x = y * g) : (g⁻¹ * orthogonalConj m d g) * x = x * (g⁻¹ * orthogonalConj m d g) := by
  have h := congrArg (orthogonalConj m d) hg
  rw [map_mul,map_mul,hx.fixed,hy.fixed] at h
  rw [mul_assoc,h,inv_mul_eq_iff_eq_mul,← mul_assoc,hg,mul_assoc,mul_inv_cancel_left]

/-- Real special orthogonal conjugacy restricted to a set of real isometries. -/
def realSOSetoid (S : Set (full m d)) : Setoid S where
  r x y := SOConjugate x.val y.val
  iseqv := by
    constructor
    · exact fun _ => ⟨1,(one_mul _).trans (mul_one _).symm⟩
    · rintro x y ⟨g,hg⟩
      refine ⟨g⁻¹,?_⟩
      change g.val⁻¹ * y.val = x.val * g.val⁻¹
      rw [inv_mul_eq_iff_eq_mul,← mul_assoc,hg,mul_assoc,mul_inv_cancel,mul_one]
    · rintro x y w ⟨g,hg⟩ ⟨k,hk⟩
      refine ⟨k * g,?_⟩
      change k.val * g.val * x.val = w.val * (k.val * g.val)
      rw [mul_assoc,hg,← mul_assoc,hk,mul_assoc]

end EllipticPlanes

namespace ProductGlobalization.Cartan

open TorusCocycle

variable {s : Shape} {m : ℕ} {d : ℝˣ} {z : PairSigns m} {e : Chart d z}
  (hn : s.NO = 2 * (m + 1)) (E : ComplexChart e) {a : Torus s} {δ : full m d}

theorem hasCocycle_of_conjugator (ha : StrongRotation (coords a))
    {y : full m (complexUnit d)} (hy : ExtendsReal y δ) {g : special m (complexUnit d)}
    (hg : g.val * chartRotation hn E (coords a) = y * g.val) :
    ∃ b, E.HasCocycle g.val b := by
  have hx : ExtendsReal (chartRotation hn E (coords a)) (e.rotate (a ∘ chamberOrder hn)) :=
    E.rotate_real _
  let k : special m (complexUnit d) := ⟨g.val⁻¹ * orthogonalConj m d g.val,
    (special m _).mul_mem ((special m _).inv_mem g.property) (orthogonalConj_special g.property)⟩
  obtain ⟨b,hb⟩ := (rotation_centralizer_iff hn E ha k).mp (galois_centralizes hx hy hg)
  have he : g.val * E.rotate b = orthogonalConj m d g.val := by
    rw [hb]
    exact mul_inv_cancel_left _ _
  refine ⟨b,fun v => ?_⟩
  have hv := congrArg (fun f : full m (complexUnit d) => f.val (star v)) he
  change g.val.val ((E.rotate b).val (star v)) = star (g.val.val (star (star v))) at hv
  rw [star_star] at hv
  exact hv.symm

/-- A real point of the geometric orbit admits a chart with the original
circle tuple, preserving the complex orientation. -/
theorem rotationMark_of_geometric (ha : StrongRotation (coords a))
    (hδ : GeometricSOConjugate (e.rotate (a ∘ chamberOrder hn)) δ) :
    ∃ r, RotationMark hn E a δ r := by
  obtain ⟨y,hy⟩ := E.exists_extension δ
  have hx : ExtendsReal (chartRotation hn E (coords a)) (e.rotate (a ∘ chamberOrder hn)) :=
    E.rotate_real _
  obtain ⟨g,hg⟩ := (geometricSOConjugate_iff hx hy).mp hδ
  obtain ⟨b,hb⟩ := hasCocycle_of_conjugator hn E ha hy hg
  obtain ⟨u,r,f,B,hB⟩ := hb.transition
  have hd : E.transition B ∈ special m (complexUnit d) := by
    rw [hB]
    exact (special m _).mul_mem g.property (E.rotate_special u)
  refine ⟨r,f,B,⟨⟨_,hd⟩,E.transition_intertwines B⟩,?_⟩
  have he : y = chartRotation hn B (coords a) := by
    apply mul_right_cancel (b := E.transition B)
    rw [← show E.transition B * chartRotation hn E (coords a) =
      chartRotation hn B (coords a) * E.transition B from E.transition_intertwines B _,hB]
    rw [mul_assoc,show E.rotate u * chartRotation hn E (coords a) =
      chartRotation hn E (coords a) * E.rotate u from (Commute.all _ _).map E.rotate,
      ← mul_assoc g.val,hg,mul_assoc]
  rw [he] at hy
  exact hy.unique (B.rotate_real _)

theorem rotationOrbit_eq_geometric (ha : StrongRotation (coords a)) :
    RotationOrbit hn E a = {δ | GeometricSOConjugate (e.rotate (a ∘ chamberOrder hn)) δ} := by
  ext δ
  constructor
  · rintro ⟨r,f,B,t,he,hg⟩
    exact ⟨_,_,E.rotate_real _,he,hg⟩
  · intro h
    obtain ⟨r,hr⟩ := rotationMark_of_geometric hn E ha h
    exact hr.mem

/-- The positive-plane labels classify the full real locus of the geometric orbit. -/
def geometricRotationClassEquiv (e : Chart d z) (ha : StrongRotation (coords a)) :
    Quotient (realSOSetoid {δ | GeometricSOConjugate (e.rotate (a ∘ chamberOrder hn)) δ}) ≃
      RotationSigns z := by
  let B := Classical.choice (realEllipticComplexification m d z e)
  rw [← rotationOrbit_eq_geometric hn B ha]
  exact rotationClassEquiv hn B ha.1

theorem card_geometric_rotation_classes (e : Chart d z) (ha : StrongRotation (coords a)) :
    Nat.card (Quotient (realSOSetoid {δ | GeometricSOConjugate (e.rotate (a ∘ chamberOrder hn)) δ})) =
      Nat.choose (m + 1) (positivePlanes z) := by
  rw [Nat.card_congr (geometricRotationClassEquiv hn e ha),Nat.card_eq_fintype_card,card_rotationSigns]

namespace Frame

open RealReductive RealReductive.RealReductiveGroup CM Parameter Weil.Archimedean MeasureTheory
open scoped RealReductive

universe u v w r
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P) {k : s.I → ℕ} {C : Chamber s k} {b : Move s}
  {D : RealData.{r} s} {x : RealSum} {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ}
  {F : Frame R 𝔥 P s} (hind : LinearIndependent ℝ F.form) (h : MatchesOrthogonal x φ)
  (hx : Discrete D x k) [PreconnectedSpace (R.cartanSubgroup 𝔥)]

include hP hind h hx in
/-- The singleton formula now requires only geometric conjugacy to the
strongly regular reference rotation. -/
theorem rotationCharacterValues_eq_of_geometric (hb : OrientedSpectrum φ (C.exponent b))
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] (ha : StrongRotation (coords a))
    (hδ : GeometricSOConjugate (e.rotate (a ∘ chamberOrder hn)) δ) :
    F.rotationCharacterValues.{u,v,w} hc ht hn e μ φ δ =
      {identityComponentCartanNumeratorSign P P hc * C.parityAlternant b (coords a) /
        denominator (coords a)} := by
  obtain ⟨B⟩ := realEllipticComplexification m d z e
  apply rotationCharacterValues_eq hc ht hP hind h hx hb μ ha.1 (E := B)
  rwa [rotationOrbit_eq_geometric hn B ha]

end Frame
end ProductGlobalization.Cartan
end Langlands.Endoscopy.Real
