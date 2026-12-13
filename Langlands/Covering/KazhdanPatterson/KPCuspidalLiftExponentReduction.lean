import Langlands.Covering.KazhdanPatterson.KPLiftExponentPair
import Langlands.Covering.KazhdanPatterson.KPLiftExponentLinear
import Langlands.Covering.KazhdanPatterson.KPSegmentHeadLiftTwist
import Langlands.AllFieldBZ.Representation.Derivative.OrderedCuspidalProductTwistOne
import Langlands.AllFieldBZ.Representation.Classification.SegmentFullJacquetTensorScalars

/-! # The reducibility exponent from ordered Jacquet factors -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (scalar)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open AllFieldBZ.LocalFieldPackage.TopologicalData (Segment IsSegmentHead CuspidalDatum)
open Classification (HasScalarCharacter)
open CategoryTheory

attribute [local instance] trivialCoefficientAction

namespace LiftExponent

section
open AllFieldBZ GeneralLinear
variable {F : AllFieldBZ.LocalFieldPackage.{0}} (T : F.TopologicalData)

/-- The real twist action on cuspidal data is free. -/
private theorem twist_injective (ρ : CuspidalDatum.{0, 0} T) :
    Function.Injective (fun s : ℝ => ρ.twist s) := by
  intro a b hab
  have h : ρ.twist (-b + a) = ρ := by
    change ρ.twist a = ρ.twist b at hab
    rw [← CuspidalDatum.twist_twist, hab, CuspidalDatum.twist_twist, neg_add_cancel,
      CuspidalDatum.twist_zero]
  let s := -b + a
  suffices s = 0 by unfold s at this; linarith
  let := T.topology
  obtain ⟨r, hr, cls⟩ := ρ
  have hcls : T.supercuspidalClassRealPowerTwist r s cls = cls := by
    simpa only [CuspidalDatum.twist, CuspidalDatum.mk.injEq, heq_eq_eq, true_and] using h
  obtain ⟨A, rfl⟩ := Quotient.exists_rep cls
  let A' := GeneralLinear.SupercuspidalRep.twist (T.determinantPowerCharacter r s)
    (T.isOpen_ker_determinantPowerCharacter r s)
    (T.ker_determinant_le_ker_determinantPowerCharacter r s) A
  change A'.isoClass = A.isoClass at hcls
  obtain ⟨e⟩ := (GeneralLinear.SupercuspidalRep.isoClass_eq_iff A' A).mp hcls
  let e' := SmoothRep.equivOfIso ((GeneralLinear.supercuspidalProperty (F := F.Carrier)
    (n := r)).ι.mapIso e.symm)
  exact AllFieldBZ.Derivative.OrderedCuspidalProductTwistOne.exponent_eq_zero T r hr A.obj
    A.property.2.1 A.property.1 s e'

private theorem twisted_scalar (Δ : Segment.{0, 0} T) (n : ℕ) (x : ℝ) :
    letI := T.topology
    ∀ (π π' : SmoothRep.{0, 0, 0} ℂ (GeneralLinear Δ.degree F.Carrier)) (ω : F.Carrierˣ →* ℂˣ),
      IsSegmentHead T Δ π → IsSegmentHead T (Δ.twist ((n : ℝ) * x)) π' →
      HasScalarCharacter π.representation scalar ω → (∀ ζ : rootsOfUnity n F.Carrier, ω ζ = 1) →
      ∃ ω' : F.Carrierˣ →* ℂˣ, HasScalarCharacter π'.representation scalar ω' ∧
        ∀ ζ : rootsOfUnity n F.Carrier, ω' ζ = 1 := by
  let := T.topology
  intro π π' ω hπ hπ' hω hζ
  let χ := T.determinantPowerCharacter Δ.degree ((n : ℝ) * x)
  obtain ⟨e⟩ := hπ.twist_equiv ((n : ℝ) * x) hπ'
  refine ⟨χ.comp scalar * ω, ?_, ?_⟩
  · have hs : HasScalarCharacter (Langlands.twist χ π.representation) scalar (χ.comp scalar * ω) := by
      intro z v
      change (χ (scalar z) : ℂ) • π.representation (scalar z) v =
        ((χ (scalar z) : ℂ) * (ω z : ℂ)) • v
      rw [hω, mul_smul]
    exact hs.of_surjective e.toIntertwiningMap e.surjective
  · intro ζ
    rw [MonoidHom.mul_apply, MonoidHom.comp_apply, hζ, mul_one]
    change realPowerCharacter (T.determinantNorm Δ.degree) ((n : ℝ) * x) (scalar (ζ : F.Carrierˣ)) = 1
    rw [realPowerCharacter_natCast_mul_apply, ← map_pow, ζ.property, map_one, map_one]

end
end LiftExponent

open LiftExponent

set_option maxHeartbeats 3200000 in
theorem kpCuspidalLiftExponentReduction : KPCuspidalLiftExponentReductionStatement := by
  intro hm hs hj F _ _ _ _ _ n _ hζ hn hA H hH c hc ψ hψ K G D ε T d hd ρ hi hq
    Δ₀ h π₀ hπ₀ ω₀ hω₀ hζ₀ hl₀
  subst d
  rw [comp_self] at hl₀
  have ht := kpSegmentHeadLiftTwist F n hn H c Δ₀ (K Δ₀.degree) (D Δ₀.degree) ε ρ π₀ hπ₀ hl₀
  refine ⟨?_, fun t π hπ => ?_⟩
  · intro x hx
    let d := Δ₀.degree
    let r := 2 * d
    obtain ⟨ωt, L, hL, hct, hint, m, hjac⟩ :=
      exists_pair hn hA H c ε hζ hH hc ψ hψ D d hd ρ hi hq x hx
    obtain ⟨Δ, hΔ, π, ω, hπ, hω, hζω, hl⟩ := exists_linear hζ hn hA H hH c (hc r) (ψ r)
      (hψ r) hm hs (Nat.mul_pos Nat.zero_lt_two hd) (D r) ε ωt L hL hct hint
    have ⟨A, hAΔ, _⟩ := hπ
    obtain ⟨ωA, hωA⟩ := AllFieldBZ.Classification.SegmentFullJacquet.exists_hasScalarCharacter T A
    let Δ₁ := Δ₀.twist ((n : ℝ) * x)
    obtain ⟨π₁, hπ₁⟩ := (hs F).2.2.2.2 Δ₁
    obtain ⟨ω₁, hω₁, hζ₁⟩ := twisted_scalar T Δ₀ n x π₀ π₁ ω₀ hπ₀ hπ₁ hω₀ hζ₀
    have hl₁ := ht x π₁ hπ₁
    let σ := (letI := (D d).topology;
      (kpRealPowerTwist (inl (G d)) (projection (G d)) (D d).continuous_projection
        (projection_inl (G d)) ε x).obj ρ)
    have hp := (hj F n hζ hn hA H hH c hc ψ hψ D ε Δ A hAΔ ωA hωA π hπ ω hω hζω
      r hΔ L hL hint hl).2 Δ₁ Δ₀ π₁ π₀ ω₁ ω₀ hπ₁ hω₁ hζ₁ hπ₀ hω₀ hζ₀
      d d hd hd rfl rfl (two_mul d).symm σ ρ hl₁.1 hi
      (by erw [comp_self π₁.representation]; exact hl₁)
      (by erw [comp_self π₀.representation]; exact hl₀) ωt m hjac
    have hb : Δ₀.base.twist ((n : ℝ) * x) = Δ₀.base.twist (Δ₀.length : ℝ) :=
      hp.2.1.trans (congrArg (fun b => CuspidalDatum.twist (Δ₀.length : ℝ) b) hp.1.symm)
    have he := twist_injective T Δ₀.base hb
    exact (eq_div_iff (Nat.cast_ne_zero.mpr (NeZero.ne n))).mpr ((mul_comm x _).trans he)
  · rw [comp_self]
    exact ht t π hπ

end Langlands.KazhdanPatterson
