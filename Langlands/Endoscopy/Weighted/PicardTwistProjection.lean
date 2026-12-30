import Langlands.Ngo.Counting.CompletedOrbitClassProof
import Langlands.Ngo.Counting.CompletedLangProof

/-! # Coinvariants of the completed torus and the Picard projection -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open LocalDuality GroupTheory Ngo.Counting Representation
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion BaseChange.Unitary ValuativeRel
open scoped CategoryTheory.MonObj ValuativeRel

universe u v w r
set_option maxHeartbeats 2600000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 180000

namespace GeometricLie

private abbrev upper (F L : Type u) [Field F] [Field L] [Algebra F L]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) :=
  (Over.mk (𝟙 (Spec (CommRingCat.of L))) ⟶
  ((CommGroupScheme.baseChange (baseMap F L)).obj T).X)
section Twist
variable {R : Type u} [CommGroup R] {P : Type r} [CommGroup P]
    (ρ : R ≃* R) (s : P ≃* P) (φ : R →* P)
    (hs : Function.Surjective φ) (he : ∀ x, φ (ρ x) = s (φ x))
    (hl : ∀ k, φ k = 1 → ∃ b, k * ρ b = b)

include hs he hl in
theorem twistProjection_ker : ((GroupTheory.twistClass s).comp φ).ker = (twistChange ρ).range := by
  ext a
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, GroupTheory.twistClass,
    QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨d, rfl⟩ := hs p
    have hk : φ (a / twistChange ρ d) = 1 := by
      rw [map_div, ← hp]
      change φ d * (s (φ d))⁻¹ / φ (d * (ρ d)⁻¹) = 1
      rw [map_mul, map_inv, he, div_eq_mul_inv, mul_inv_cancel]
    obtain ⟨b, hb⟩ := hl _ hk
    have h : twistChange ρ b = a / twistChange ρ d := (eq_mul_inv_iff_mul_eq.mpr hb).symm
    exact ⟨b * d, by rw [map_mul, h, div_mul_cancel]⟩
  · rintro ⟨d, rfl⟩
    refine ⟨φ d, ?_⟩
    change φ d * (s (φ d))⁻¹ = φ (d * (ρ d)⁻¹)
    rw [map_mul, map_inv, he]

/-- A surjective equivariant quotient whose kernel satisfies the Lang equation
induces an isomorphism on Frobenius coinvariants. -/
def twistProjection (hs : Function.Surjective φ) (he : ∀ x, φ (ρ x) = s (φ x))
    (hl : ∀ k, φ k = 1 → ∃ b, k * ρ b = b) :
    GroupTheory.TwistCoinvariants ρ ≃* GroupTheory.TwistCoinvariants s :=
  (QuotientGroup.quotientMulEquivOfEq (twistProjection_ker ρ s φ hs he hl).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective ((GroupTheory.twistClass s).comp φ)
      ((QuotientGroup.mk'_surjective _).comp hs))

theorem twistProjection_apply (x : R) :
    twistProjection ρ s φ hs he hl (GroupTheory.twistClass ρ x) = GroupTheory.twistClass s (φ x) := rfl

end Twist

section Picard
variable {F : Type u} [Field F] [ValuativeRel F]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (M : IntegralModel ↥𝒪[F] F T.toGrp)
    (L : Type u) [Field L] [ValuativeRel L] [Algebra F L] [ValuativeExtension F L]
    (τ : L ≃ₐ[F] L)

/-- Lang surjectivity on the integral kernel removes that kernel from coinvariants. -/
theorem picard_twistProjection (hτ : ∀ z : L, τ z ∈ Set.range (algebraMap ↥𝒪[L] L) ↔
    z ∈ Set.range (algebraMap ↥𝒪[L] L))
    (lang : ∀ a ∈ (M.baseChangeValued L).integralPoints,
      ∃ b ∈ (M.baseChangeValued L).integralPoints, a * rationalConjugate F L T.toGrp τ b = b) :
    let f : upper F L T ≃* upper F L T := rationalConjugate F L T.toGrp τ
    ∃ q : GroupTheory.TwistCoinvariants f ≃*
        GroupTheory.TwistCoinvariants (picardAut M L τ hτ),
      ∀ a : upper F L T, q (GroupTheory.twistClass f a) =
        GroupTheory.twistClass (picardAut M L τ hτ) (picardClass M L a) := by
  intro f
  have hl : ∀ k : upper F L T, picardClass M L k = 1 → ∃ z : upper F L T, k * f z = z := by
    intro k hk
    obtain ⟨z, _, hz⟩ := lang k
      ((picardClass_eq_one M L k).mp hk)
    exact ⟨z, hz⟩
  have he : ∀ x, picardClass M L (f x) = picardAut M L τ hτ (picardClass M L x) :=
    fun x => (picardAut_class M L τ hτ x).symm
  exact ⟨twistProjection f _ _ (picardClass_surjective M L) he hl,
    twistProjection_apply f _ _ (picardClass_surjective M L) he hl⟩

end Picard

section Comparison
open Endoscopy.TwistedConjugacy
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

/-- Existence of an isomorphism taking any defect to the class determined by
transporter and character compatibility. -/
def TorusTwistComparison (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (L : Type u) [Field L] [Algebra F L] (τ : L ≃ₐ[F] L) : Prop :=
    let K := SeparableClosure F
    let t : upper F L T ≃* upper F L T := rationalConjugate F L T.toGrp τ
    let Y := Multiplicative (torusAction F K T).Coinvariants
    ∃ q : GroupTheory.TwistCoinvariants t ≃* Y,
      ∀ (a : upper F L T) (z : Y),
        (∀ (P : Type u) [CommGroup P] (s : P ≃* P) (φ : rationalPoints (baseChanged F L T.toGrp) →* P)
          (d : TorusH1 F K T ≃* CommGroup.torsion (GroupTheory.TwistCoinvariants s))
          (m : GroupTheory.TwistCoinvariants s ≃* Y),
          AgreesOnTransporters F K L τ T s φ d → IsTwistCharacterComparison F K T s d m →
          m (GroupTheory.twistClass s (φ a)) = z) →
        q (GroupTheory.twistClass t a) = z

private theorem lift_torus_twists (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
    (L : Type u) [Field L] [ValuativeRel L] [Algebra F L] [ValuativeExtension F L]
    (τ : L ≃ₐ[F] L) (Fr : Gal(SeparableClosure F/F))
    (lang : ∀ {G : GroupScheme (Spec (CommRingCat.of F))} (M : IntegralModel ↥𝒪[F] F G)
      [Smooth M.group.X.hom] [ConnectedSpace (integralSpecialFibre F M.group).X.left]
      (n : ℕ), 0 < n → ∀ a ∈ (M.baseChangeValued L).integralPoints,
        ∃ b ∈ (M.baseChangeValued L).integralPoints, a * (rationalConjugate F L G τ)^[n] b = b) :
    let K := SeparableClosure F
    let I := separableInertia F
    ∀ J : ∀ G : GroupScheme (Spec (.of F)), (fixedGroup I (G.affinePoints (CommAlgCat.of F K)) →*
        rationalPoints (baseChanged F L G)) → Prop,
    (∃ hτ : ∀ z : L, τ z ∈ Set.range (algebraMap ↥𝒪[L] L) ↔ z ∈ Set.range (algebraMap ↥𝒪[L] L),
      ∀ (U : CommGroupScheme (Spec (.of F))) (_hU : IsTorus U.toGrp)
        (M : IntegralModel ↥𝒪[F] F U.toGrp) [GeometricallyConnected M.group.X.hom], M.IsSmooth →
        let s := picardAut M L τ hτ
        let A := affinePoints U.toGrp (CommAlgCat.of F K)
        ∃ (j : fixedGroup I A →* rationalPoints (baseChanged F L U.toGrp))
          (d : TorusH1 F K U ≃* CommGroup.torsion (GroupTheory.TwistCoinvariants s))
          (m : GroupTheory.TwistCoinvariants s ≃* Multiplicative (torusAction F K U).Coinvariants),
          J U.toGrp j ∧ IsFrobeniusComparison I Fr j s (picardClass M L) d ∧
          IsTwistCharacterComparison F K U s d m ∧ AgreesOnTransporters F K L τ U s (picardClass M L) d) →
    TorusTwistComparison T L τ := by
  intro K I J h
  obtain ⟨B⟩ := IntegralModel.BoundedTorusModel.nonempty T hT
  have := B.toRelativeComponentModelData.neutral_geometricallyConnected
  let : Smooth B.neutral.group.X.hom := B.neutral_smooth
  let : ConnectedSpace (integralSpecialFibre F B.neutral.group).X.left := B.connected
  obtain ⟨hτ, hm⟩ := h
  obtain ⟨_, d, m, _, _, hc, ha⟩ := hm T hT B.neutral B.neutral_smooth
  obtain ⟨q, hq⟩ := picard_twistProjection B.neutral L τ hτ (lang B.neutral 1 Nat.one_pos)
  refine ⟨q.trans m, fun a z H => ?_⟩
  exact (congrArg m (hq a)).trans (H _ _ _ d m ha hc)

/-- A comparison on the full completed torus. It satisfies every class formula
deduced from transporter and character compatibility on the Picard quotient. -/
theorem completed_torus_twists {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (Fr : Gal(SeparableClosure F/F))
    (hFr : LocalGalois.SepClosed.absoluteResidueHom F (SeparableClosure F) Fr =
      Galois.FiniteField.geometricFrobenius 𝓀[F])
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp) :
    let L := CompletedField F
    let τ := completedFieldAut F (Fr.restrictNormal (inertiaFixedField F))
    TorusTwistComparison T L τ := by
  intro L τ
  have h := completedOrbitClass F Fr hFr
  have hl := completedLang F Fr hFr
  have hL := lift_torus_twists T hT L τ Fr (by with_reducible exact hl.2) (IsCompletedPointMap F)
  exact hL (by with_reducible exact h)

end Comparison
end GeometricLie
end Langlands.Endoscopy.Weighted
