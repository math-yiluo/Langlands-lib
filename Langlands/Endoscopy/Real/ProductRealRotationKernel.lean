import Langlands.Endoscopy.Real.ProductRealRotationDatum
import Langlands.Endoscopy.TwistedConjugacy.Parametrization

/-! # The Galois cohomology kernel for a strongly regular real rotation -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.RotationDatum

open EllipticPlanes EllipticCohomology TorusCocycle

local notation "Γ" => (ℂ ≃ₐ[ℝ] ℂ)
attribute [local instance] galoisAction

variable {s : Shape} {m : ℕ} {d : ℝˣ} {z : PairSigns m} {e : Chart d z}
  (hn : s.NO = 2 * (m + 1)) (E : ComplexChart e) {a : Torus s}
  (ha : StrongRotation (coords a))

/-- Test ambient triviality of a torus cocycle using a single special isometry. -/
theorem includeH1_classOf_iff (p : Ordinary.cycles m) :
    (datum hn E a).includeH1 (cohomology hn E ha (Ordinary.classOf m p)) =
      TwistedConjugacy.neutral Γ (SO m d) ↔ ∃ x : SO m d, E.HasCocycle x.val⁻¹ p.val := by
  let c := Ordinary.cocycleEquiv (chart hn E ha) (chart_conjugation hn E ha) p
  rw [cohomology,Ordinary.galoisEquiv_classOf,(TwistedConjugacy.reconstruction (datum hn E a) c).1]
  refine exists_congr fun x => ?_
  have key : (c.val Complex.conjAe).val = x * (Complex.conjAe • x)⁻¹ ↔
      E.HasCocycle x.val⁻¹ p.val := by
    rw [← boundary_iff, eq_comm, Subtype.ext_iff]
    unfold c
    rw [Ordinary.cocycleEquiv_conj,chart_apply]
    rfl
  refine ⟨fun h => key.mp (h _),fun h τ => ?_⟩
  rcases Ordinary.gal_cases τ with rfl | rfl
  · rw [Ordinary.cocycle_one,one_smul,mul_inv_cancel]
    rfl
  · exact key.mpr h

/-- A change of plane signs dies in ambient cohomology precisely when it
preserves the real signature. -/
theorem includeH1_sign_iff (r : PairSigns m) :
    (datum hn E a).includeH1 (cohomology hn E ha (Ordinary.signEquiv m (r / z))) =
      TwistedConjugacy.neutral Γ (SO m d) ↔ positivePlanes r = positivePlanes z := by
  refine (includeH1_classOf_iff hn E ha (Ordinary.signs m (r / z))).trans ?_
  change (∃ x : SO m d, E.HasCocycle x.val⁻¹ (ellipticSigns m (r / z))) ↔ _
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨f,_⟩ := ComplexChart.hasCocycle_sign_iff.mp hx
    have h1 := ((realEllipticSignature m d).1 r).mp ⟨f⟩
    have h2 := ((realEllipticSignature m d).1 z).mp ⟨e⟩
    omega
  · intro hr
    obtain ⟨_,f,B,hB,_⟩ := exists_rotationMark hn E a hr
    let g : SO m d := ⟨E.transition B,(realEllipticStable.stable_iff E B).mp hB⟩
    refine ⟨g⁻¹,?_⟩
    change E.HasCocycle (g.val⁻¹)⁻¹ _
    rw [inv_inv]
    exact E.transition_cocycle B

/-- The neutral fibre consists of all assignments of the given signature,
relative to the reference assignment. -/
def kernelEquiv : RotationSigns z ≃ (datum hn E a).Kernel := by
  let f : RotationSigns z → (datum hn E a).Kernel := fun r =>
    ⟨cohomology hn E ha (Ordinary.signEquiv m (r.val / z)),
      (includeH1_sign_iff hn E ha r.val).mpr r.property⟩
  apply Equiv.ofBijective f
  constructor
  · intro r t h
    have he : r.val / z = t.val / z := (Ordinary.signEquiv m).injective
      ((cohomology hn E ha).injective (congrArg Subtype.val h))
    apply Subtype.ext
    simpa only [div_mul_cancel] using congrArg (· * z) he
  · rintro ⟨k,hk⟩
    obtain ⟨p,rfl⟩ := (cohomology hn E ha).surjective k
    obtain ⟨b,rfl⟩ := (Ordinary.signEquiv m).surjective p
    have hb : positivePlanes (b * z) = positivePlanes z := by
      apply (includeH1_sign_iff hn E ha _).mp
      rwa [mul_div_cancel_right]
    refine ⟨⟨b * z,hb⟩,Subtype.ext ?_⟩
    change cohomology hn E ha (Ordinary.signEquiv m (b * z / z)) = _
    rw [mul_div_cancel_right]

theorem kernelEquiv_apply (r : RotationSigns z) :
    (kernelEquiv hn E ha r).val = cohomology hn E ha (Ordinary.signEquiv m (r.val / z)) := rfl

theorem kernelEquiv_base :
    kernelEquiv hn E ha ⟨z,rfl⟩ = (datum hn E a).neutralKernel := by
  apply Subtype.ext
  rw [kernelEquiv_apply]
  change cohomology hn E ha (Ordinary.signEquiv m (z / z)) = _
  rw [div_self',map_one,cohomology,Ordinary.galoisEquiv_one]
  rfl

include ha in
theorem card_kernel :
    Nat.card (datum hn E a).Kernel = Nat.choose (m + 1) (positivePlanes z) := by
  rw [← Nat.card_congr (kernelEquiv hn E ha),Nat.card_eq_fintype_card,card_rotationSigns]

/-- Read the sign assignment of a rational class via its Galois invariant. -/
def rationalSigns : (datum hn E a).RationalClasses ≃ RotationSigns z :=
  (TwistedConjugacy.parametrization (datum hn E a)).choose.trans (kernelEquiv hn E ha).symm

theorem rationalSigns_class (x : (datum hn E a).Transporter) :
    kernelEquiv hn E ha (rationalSigns hn E ha ((datum hn E a).rationalClass x)) =
      (datum hn E a).invariant x := by
  rw [rationalSigns,Equiv.trans_apply,Equiv.apply_symm_apply]
  exact (TwistedConjugacy.parametrization (datum hn E a)).choose_spec.1 x

theorem rationalSigns_base :
    rationalSigns hn E ha ((datum hn E a).rationalClass (datum hn E a).identity) =
      ⟨z,rfl⟩ := by
  apply (kernelEquiv hn E ha).injective
  rw [rationalSigns,Equiv.trans_apply,Equiv.apply_symm_apply,kernelEquiv_base]
  exact (TwistedConjugacy.parametrization (datum hn E a)).choose_spec.2

include ha in
theorem card_rationalClasses :
    Nat.card (datum hn E a).RationalClasses = Nat.choose (m + 1) (positivePlanes z) := by
  rw [Nat.card_congr (rationalSigns hn E ha),Nat.card_eq_fintype_card,card_rotationSigns]

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.RotationDatum
