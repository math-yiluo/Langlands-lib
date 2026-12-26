import Langlands.Endoscopy.Real.ProductRealRotationInvariant
import Langlands.Endoscopy.Real.RealEllipticGalois

/-! # The Galois datum for ordinary conjugacy of real elliptic rotations -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.RotationDatum

open EllipticPlanes EllipticCohomology TorusCocycle
open EvenOrthogonal (Space full special)

local notation "Γ" => (ℂ ≃ₐ[ℝ] ℂ)

variable {s : Shape} {m : ℕ} {d : ℝˣ} {z : PairSigns m} {e : Chart d z}

abbrev SO (m : ℕ) (d : ℝˣ) := ↥(special m (complexUnit d))

/-- Complex conjugation restricted to determinant-one isometries. -/
def conjugate (m : ℕ) (d : ℝˣ) : SO m d →* SO m d where
  toFun g := ⟨orthogonalConj m d g.val,orthogonalConj_special g.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

theorem conjugate_conjugate (g : SO m d) : conjugate m d (conjugate m d g) = g := by
  refine Subtype.ext (Subtype.ext (LinearEquiv.ext fun x => ?_))
  change star (star (g.val.val (star (star x)))) = _
  rw [star_star,star_star]

/-- The real Galois action, used locally for the conjugacy datum. -/
@[instance_reducible] def galoisAction (m : ℕ) (d : ℝˣ) : MulDistribMulAction Γ (SO m d) where
  smul τ g := if τ = 1 then g else conjugate m d g
  one_smul _ := ite_eq_left rfl
  mul_smul τ υ g := by
    change (if τ * υ = 1 then g else conjugate m d g) =
      if τ = 1 then (if υ = 1 then g else conjugate m d g)
      else conjugate m d (if υ = 1 then g else conjugate m d g)
    rcases Ordinary.gal_cases τ with rfl | rfl <;>
      rcases Ordinary.gal_cases υ with rfl | rfl <;>
      simp [Ordinary.conjugation_square,Ordinary.conjugation_ne_one,conjugate_conjugate]
  smul_one τ := by change (if τ = 1 then 1 else conjugate m d 1) = 1; simp
  smul_mul τ g h := by
    change (if τ = 1 then g * h else conjugate m d (g * h)) =
      (if τ = 1 then g else conjugate m d g) * (if τ = 1 then h else conjugate m d h)
    split <;> simp

attribute [local instance] galoisAction

theorem conj_smul (g : SO m d) : Complex.conjAe • g = conjugate m d g :=
  ite_eq_right Ordinary.conjugation_ne_one

theorem fixed_iff (g : SO m d) : g ∈ TwistedConjugacy.fixedGroup Γ (SO m d) ↔
    ∃ δ, ExtendsReal g.val δ := by
  rw [extendsReal_iff]
  constructor
  · intro h x
    have he := h Complex.conjAe
    rw [conj_smul] at he
    have hv := congrArg (fun k : SO m d => k.val.val (star x)) he
    change star (g.val.val (star (star x))) = _ at hv
    rwa [star_star] at hv
  · intro h τ
    rcases Ordinary.gal_cases τ with rfl | rfl
    · exact one_smul Γ _
    rw [conj_smul]
    obtain ⟨δ,hδ⟩ := extendsReal_iff.mpr h
    exact Subtype.ext hδ.fixed

variable (hn : s.NO = 2 * (m + 1)) (E : ComplexChart e) {a : Torus s}

/-- Ordinary right conjugation on complex special isometries with the given rotation as base. -/
def datum (a : Torus s) : TwistedConjugacy.Datum Γ (SO m d) (SO m d) :=
  TwistedConjugacy.ordinary Γ ⟨chartRotation hn E (coords a),E.rotate_special _⟩
    ((fixed_iff _).mpr ⟨_,E.rotate_real (a ∘ chamberOrder hn)⟩)

theorem mem_centralizer (a : Torus s) (g : SO m d) :
    g ∈ (datum hn E a).centralizer ↔
      g.val * chartRotation hn E (coords a) = chartRotation hn E (coords a) * g.val := by
  change g⁻¹ * (datum hn E a).base * g = (datum hn E a).base ↔ _
  rw [mul_assoc,inv_mul_eq_iff_eq_mul,eq_comm]
  exact Subtype.ext_iff

/-- The marked rotation map onto the centralizer of a strongly regular point. -/
def chart (ha : StrongRotation (coords a)) : Points m ≃* (datum hn E a).centralizer := by
  let f : Points m →* (datum hn E a).centralizer := {
    toFun := fun u => ⟨⟨E.rotate u,E.rotate_special u⟩,(mem_centralizer hn E a _).mpr
      ((rotation_centralizer_iff hn E ha _).mpr ⟨u,rfl⟩)⟩
    map_one' := Subtype.ext (Subtype.ext (map_one _))
    map_mul' := fun _ _ => Subtype.ext (Subtype.ext (map_mul _ _ _)) }
  apply MulEquiv.ofBijective f
  constructor
  · exact fun _ _ h => E.rotate_injective (congrArg (fun x => x.val.val) h)
  · intro g
    obtain ⟨u,hu⟩ := (rotation_centralizer_iff hn E ha g.val).mp
      ((mem_centralizer hn E a g.val).mp g.property)
    exact ⟨u,Subtype.ext (Subtype.ext hu)⟩

theorem chart_apply (ha : StrongRotation (coords a)) (u : Points m) :
    (chart hn E ha u).val.val = E.rotate u := rfl

theorem chart_conjugation (ha : StrongRotation (coords a)) (u : Points m) :
    Complex.conjAe • chart hn E ha u = chart hn E ha (sigma m u) := by
  apply Subtype.ext
  change Complex.conjAe • (chart hn E ha u).val = _
  rw [conj_smul]
  refine Subtype.ext (Subtype.ext (LinearEquiv.ext fun x => ?_))
  change star ((E.rotate u).val (star x)) = (E.rotate (sigma m u)).val x
  rw [E.rotate_conjugation,star_star]

/-- The chart comparison on Galois cohomology. -/
def cohomology (ha : StrongRotation (coords a)) :
    Ordinary.H1 m ≃ TwistedConjugacy.H1 Γ (datum hn E a).centralizer :=
  Ordinary.galoisEquiv (chart hn E ha) (chart_conjugation hn E ha)

variable {E}

/-- Conversion from the chart convention to the right-transporter convention. -/
theorem boundary_iff (x : SO m d) (b : Points m) :
    (TwistedConjugacy.boundary Γ x Complex.conjAe).val = E.rotate b ↔
      E.HasCocycle x.val⁻¹ b := by
  rw [TwistedConjugacy.boundary,← smul_inv',conj_smul]
  change x.val * orthogonalConj m d x.val⁻¹ = E.rotate b ↔ _
  rw [← eq_inv_mul_iff_mul_eq]
  constructor
  · intro h v
    have hv := congrArg (fun k : full m (complexUnit d) => k.val (star v)) h
    change star ((x.val⁻¹).val (star (star v))) = _ at hv
    rwa [star_star] at hv
  · intro h
    refine Subtype.ext (LinearEquiv.ext fun v => ?_)
    change star ((x.val⁻¹).val (star v)) = (x.val⁻¹).val ((E.rotate b).val v)
    rw [h,star_star]

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.RotationDatum
