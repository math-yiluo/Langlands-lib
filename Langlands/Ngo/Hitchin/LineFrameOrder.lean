import Langlands.Ngo.Hitchin.LineFrameDegree
import Langlands.Ngo.Hitchin.WeightedTwistProof
import WeilConjectures.AlgebraicGeometry.Curve.DivisorDegree

/-! # Measuring an effective divisor on a formal disc -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
universe u
open CategoryTheory AlgebraicGeometry PowerSeries IsLocalRing
open CommRingCat (ofHom)
namespace Langlands.Ngo.Hitchin.LineFrameSection

variable {K : Type u} [Field K] {Y : Scheme.{u}}

private lemma map_coordinate {R : CommRingCat.{u}} (φ : R ⟶ .of (PowerSeries K))
    (hd : IsClosedImmersion (JetLifting.inc K 2 ≫ Spec.map φ)) :
    Ideal.map φ.hom (Ideal.comap φ.hom (maximalIdeal (PowerSeries K))) =
      Ideal.span {(X : PowerSeries K)} := by
  let I := Ideal.span {(X : PowerSeries K) ^ 2}
  let q := ofHom (Ideal.Quotient.mk I)
  have : IsClosedImmersion (Spec.map (φ ≫ q)) := by rw [Spec.map_comp]; exact hd
  obtain ⟨z, hz⟩ := surjective_of_isClosedImmersion_SpecMap (φ ≫ q) (q X)
  obtain ⟨b, hb⟩ : X ^ 2 ∣ φ.hom z - X := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hz)
  have he : φ.hom z = X * (1 + X * b) := by rw [sub_eq_iff_eq_add.mp hb]; ring
  have hu : IsUnit (1 + X * b) := by simp [isUnit_iff_constantCoeff]
  rw [maximalIdeal_eq_span_X]
  refine le_antisymm (Ideal.map_comap_le) ?_
  have heq : Ideal.span {(X : PowerSeries K)} = Ideal.span {φ.hom z} :=
    Ideal.span_singleton_eq_span_singleton.mpr ⟨hu.unit, he.symm⟩
  have hz' : z ∈ Ideal.comap φ.hom (Ideal.span {(X : PowerSeries K)}) :=
    Ideal.mem_span_singleton.mpr ⟨_, he⟩
  exact heq.le.trans ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem _ hz'))

/-- The image of a divisor ideal in the ring of the disc. -/
def discIdeal (d : Spec (.of (PowerSeries K)) ⟶ Y) (I : Y.IdealSheafData) :
    Ideal (PowerSeries K) :=
  Ideal.map (Scheme.ΓSpecIso (.of (PowerSeries K))).hom.hom
    ((I.comap d).ideal ⟨⊤, isAffineOpen_top _⟩)

private lemma discIdeal_mul (d : Spec (.of (PowerSeries K)) ⟶ Y) (I J : Y.IdealSheafData) :
    discIdeal d (I * J) = discIdeal d I * discIdeal d J := by
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset
    (show d (closedPoint (PowerSeries K)) ∈ (⊤ : Y.Opens) from trivial)
  have h : ⊤ ≤ d ⁻¹ᵁ U := (closedPoint_mem_iff _ |>.mp hx).ge
  unfold discIdeal
  simp only [Scheme.IdealSheafData.ideal_comap_appLE _ d ⟨U, hU⟩ ⟨⊤, isAffineOpen_top _⟩ h,
    Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, Ideal.map_mul]

private lemma discIdeal_single (d : Spec (.of (PowerSeries K)) ⟶ Y)
    (hd : IsClosedImmersion (JetLifting.inc K 2 ≫ d)) (P : closedPoints Y)
    (hP : d (closedPoint (PowerSeries K)) = P.val) (Q : closedPoints Y) (n : ℕ) :
    discIdeal d (Scheme.Divisor.idealSheaf (Finsupp.single Q n)) =
      Ideal.span {(X : PowerSeries K) ^ (Finsupp.single Q n P)} := by
  classical
  rw [Scheme.Divisor.idealSheaf_single]
  by_cases he : Q = P
  · subst Q
    obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset
      (show P.val ∈ (⊤ : Y.Opens) from trivial)
    have h : ⊤ ≤ d ⁻¹ᵁ U := (closedPoint_mem_iff _ |>.mp (show d (closedPoint _) ∈ U by
      rwa [hP])).ge
    let φ := d.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of (PowerSeries K))).hom
    have hc : Spec.map φ ≫ hU.fromSpec = d := by
      unfold φ
      rw [Spec.map_comp, Category.assoc, IsAffineOpen.SpecMap_appLE_fromSpec d hU
        (isAffineOpen_top _) h, IsAffineOpen.fromSpec_top, ← Scheme.isoSpec_Spec_hom,
        Iso.hom_inv_id_assoc]
    have he : hU.primeIdealOf ⟨P.val, hx⟩ = Spec.map φ (closedPoint (PowerSeries K)) := by
      apply hU.fromSpec.isOpenEmbedding.injective
      rw [hU.fromSpec_primeIdealOf, ← Scheme.Hom.comp_apply, hc, hP]
    have hd' : IsClosedImmersion (JetLifting.inc K 2 ≫ Spec.map φ) := by
      have : IsClosedImmersion ((JetLifting.inc K 2 ≫ Spec.map φ) ≫ hU.fromSpec) := by
        rwa [Category.assoc, hc]
      exact IsClosedImmersion.of_comp _ hU.fromSpec
    unfold discIdeal
    rw [Scheme.IdealSheafData.ideal_comap_appLE _ d ⟨U,hU⟩ ⟨⊤,isAffineOpen_top _⟩ h,
      Scheme.IdealSheafData.ideal_pow, Pi.pow_apply,
      Scheme.vanishingIdeal_ideal_eq_primeIdealOf P.2 hU hx, he, Ideal.map_map,
      Ideal.map_pow, Finsupp.single_eq_same, ← Ideal.span_singleton_pow]
    exact congrArg (· ^ n) (map_coordinate φ hd')
  · let V : Y.Opens := ⟨{Q.val}ᶜ, Q.2.isOpen_compl⟩
    obtain ⟨U, hU, hx, hV⟩ := exists_isAffineOpen_mem_and_subset
      (show P.val ∈ V from fun h => he (Subtype.ext (Eq.symm h)))
    have hq : Q.val ∉ U := fun h => hV h rfl
    have h : ⊤ ≤ d ⁻¹ᵁ U := (closedPoint_mem_iff _ |>.mp (show d (closedPoint _) ∈ U by
      rwa [hP])).ge
    unfold discIdeal
    rw [Scheme.IdealSheafData.ideal_comap_appLE _ d ⟨U,hU⟩ ⟨⊤,isAffineOpen_top _⟩ h,
      Scheme.IdealSheafData.ideal_pow, Pi.pow_apply,
      Scheme.vanishingIdeal_ideal_eq_top Q.2 hU hq, Finsupp.single_eq_of_ne (Ne.symm he)]
    simp [Ideal.top_pow, Ideal.map_top]

/-- The length-two immersion ensures that a local parameter has order one. -/
lemma discIdeal_divisor (d : Spec (.of (PowerSeries K)) ⟶ Y)
    (hd : IsClosedImmersion (JetLifting.inc K 2 ≫ d)) (P : closedPoints Y)
    (hP : d (closedPoint (PowerSeries K)) = P.val) (E : closedPoints Y →₀ ℕ) :
    discIdeal d (Scheme.Divisor.idealSheaf E) = Ideal.span {(X : PowerSeries K) ^ (E P)} := by
  induction E using Finsupp.induction₂ with
  | zero => simp [discIdeal, Scheme.Divisor.idealSheaf_zero, Ideal.map_top]
  | add_single Q n E _ _ ih =>
    rw [Scheme.Divisor.idealSheaf_add, discIdeal_mul, ih, discIdeal_single d hd P hP,
      Ideal.span_singleton_mul_span_singleton, Finsupp.add_apply, pow_add]

lemma order_of_span {s : PowerSeries K} {n : ℕ}
    (h : Ideal.span {s} = Ideal.span {X ^ n}) : s.order.toNat = n := by
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp h
  have ho := congrArg PowerSeries.order hu
  rw [order_mul, order_zero_of_isUnit u.isUnit, add_zero, order_X_pow] at ho
  simp [ho]

end Langlands.Ngo.Hitchin.LineFrameSection
