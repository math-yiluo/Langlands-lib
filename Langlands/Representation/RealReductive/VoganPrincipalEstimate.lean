import Langlands.Representation.RealReductive.VoganDerivedCharacter
import Langlands.Representation.RealReductive.VoganInducingGrading
import Langlands.Representation.RealReductive.VoganUnitaryEstimate
import Langlands.Representation.RealReductive.VoganUnitaryCoverage
import Langlands.Algebra.HarishChandra.LeviComponentFacts

/-! # The compact estimate for constituents at the imaginary projection -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive
open Langlands.Archimedean Langlands.Algebra.HarishChandra VoganLieResolution
open Langlands.Algebra.LieCentralRadical (baseChangeHom)
open scoped TensorProduct
open private characterOfScalarAction from
  Langlands.Representation.RealReductive.TemperedInductionDecompositionProof
attribute [local instance 100] LieRing.ofAssociativeRing
universe k r u v w
namespace VoganLieResolution
open UniversalEnvelopingAlgebra
variable {L : Type u} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}
  {Λ : Module.Dual ℂ H} {χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L) →ₐ[ℂ] ℂ}

/-- Regard a central Lie algebra element as a generator in the enveloping center. -/
def centralGenerator (x : L) (hc : ∀ y : L, ⁅x,y⁆ = 0) :
    Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L) := by
  refine ⟨ι ℂ x,mem_center_of_commute_ι fun y => ?_⟩
  have h := (ι ℂ).map_lie x y
  rw [hc,map_zero,LieRing.of_associative_ring_bracket] at h
  exact (sub_eq_zero.mp h.symm).symm

theorem parameter_centralGenerator [FiniteDimensional ℂ L] (hH : IsSplitCartan H)
    (hp : IsHarishChandraParameter H Λ χ) (x : H) (hc : ∀ y : L, ⁅x.val,y⁆ = 0) :
    Λ x = χ (centralGenerator x.val hc) := by
  obtain ⟨B,X,hX,h⟩ := hp
  have hw (a : Fin B.n) : B.w a x = 0 := by
    have he : ⁅x.val,B.b a⁆ = B.w a x • B.b a := (LieModule.mem_weightSpace _ _).mp (B.mem a) x
    exact (smul_eq_zero.mp (he.symm.trans (hc _))).resolve_right (B.b.ne_zero a)
  have hz : B.rho X x = 0 := by
    simp only [WeightBasis.rho,LinearMap.smul_apply,LinearMap.sum_apply,hw,Finset.sum_const_zero,smul_zero]
  have he := cartan_mul_mem_vermaIdeal X (Λ + B.rho X) x 1
  rw [mul_one,LinearMap.add_apply,hz,add_zero] at he
  exact eq_of_sub_mem_vermaIdeal hH hX _ _ he (h (centralGenerator x.val hc))

end VoganLieResolution

namespace VoganCharacterData.HasThetaStableData
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {γ : VoganCharacterData R} {Q : VoganThetaParabolic R} {P : ParabolicPair Q.levi.group}
  {δ : P.zeroLeviSubgroup →* ℂˣ} {ν : P.ComplexDual} (h : γ.HasThetaStableData Q P δ ν)
local notation "j" => P.zeroLeviLieMap Langlands.RealReductive.zeroLeviLieAlgebra
local notation "χ₀" => HilbertRepresentation.ofCharacter δ h.continuous_character

theorem parameter_zero_on_derived {T : LieSubalgebra ℝ P.zeroLevi.lieAlgebra}
    {Λ : Module.Dual ℂ (baseChangeHom (K := ℂ) T.incl).range}
    {χ : P.zeroLevi.envelopingCenter →ₐ[ℂ] ℂ}
    (hT : IsSplitCartan (baseChangeHom (K := ℂ) T.incl).range)
    (hp : IsHarishChandraParameter _ Λ χ)
    (hχ : HasInfinitesimalCharacterOnHarishChandraModule P.zeroLevi (χ₀).toFrechet χ)
    [Nontrivial (harishChandraSpace P.zeroLevi (χ₀).toFrechet)] (t : T)
    (hd : j t ∈ LieAlgebra.derivedSeries ℝ Q.levi.group.lieAlgebra 1) :
    Λ ((baseChangeHom (K := ℂ) T.incl).rangeRestrict (1 ⊗ₜ[ℝ] t)) = 0 := by
  obtain ⟨ρ,d,hm,hs⟩ := hχ
  let x := (baseChangeHom (K := ℂ) T.incl).rangeRestrict (1 ⊗ₜ[ℝ] t)
  let z : P.zeroLevi.envelopingCenter := centralGenerator x.val (h.zeroLevi_complex_lie_zero _)
  rw [parameter_centralGenerator hT hp x (h.zeroLevi_complex_lie_zero _)]
  obtain ⟨v,hv⟩ := exists_ne (0 : harishChandraSpace P.zeroLevi (χ₀).toFrechet)
  suffices hz : χ z • v = 0 from (smul_eq_zero.mp hz).resolve_right hv
  have hz := DFunLike.congr_fun (hs z) v
  rw [Module.algebraMap_end_apply] at hz
  rw [← hz]
  change UniversalEnvelopingAlgebra.lift ℂ d (UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] t.val)) v = 0
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  apply Subtype.ext
  exact (hm.2.1 t v).trans (h.character_derivative_derived t hd v)

set_option maxHeartbeats 1200000 in
theorem imaginarySeries_parameter : HilbertRepresentation.HasImaginaryParameter Q.levi.group h.imaginarySeries := by
  let := P.compactSpace_zeroLeviSubgroup h.isMinimal
  let σ := (χ₀)
  have hR := Q.levi_isInnerType (connectedRealPointsInnerType A G R γ.connectedRealPoints)
  have hM := P.zeroLevi_isInnerType_of_leviGroup (langlandsDecomposition A _ _ P hR).2.2.1
  have hi : σ.IsIrreducible := HilbertRepresentation.isIrreducible_ofCharacter _ _
  have hu : σ.IsUnitary := HilbertRepresentation.isUnitary_ofCharacter _ _
  have ha := P.zeroLevi.isAdmissible_of_isIrreducible_isUnitary σ hi hu
  have hchar := irreducibleAdmissibleCharacters A P.zeroLeviSubgroup P.zeroLevi σ.toFrechet hi ha
  have hHC := isHarishChandraModuleOf_harishChandra P.zeroLevi σ.toFrechet
  have hscalar := (hchar.2 _ _ hHC).1 hM
  have : Nontrivial σ.toFrechet.Space := hi.1
  have : Nontrivial (harishChandraSpace P.zeroLevi σ.toFrechet) := by
    apply Submodule.nontrivial_iff_ne_bot.mpr
    intro he
    have hc : IsClosed ((⊥ : Submodule ℂ σ.toFrechet.Space) : Set σ.toFrechet.Space) := by
      rw [Submodule.bot_coe]; exact isClosed_singleton
    have hd := topologicalClosure_harishChandraSpace P.zeroLevi σ.toFrechet
    rw [he,hc.submodule_topologicalClosure_eq] at hd
    exact bot_ne_top hd
  obtain ⟨χₘ,hχₘ⟩ := characterOfScalarAction P.zeroLevi _ hscalar
  have hm : HasInfinitesimalCharacterOnHarishChandraModule P.zeroLevi σ.toFrechet χₘ :=
    ⟨_,_,hHC,hχₘ⟩
  obtain ⟨X,hX⟩ := LieAlgebra.exists_isCartanSubalgebra_engel (K := ℝ) (L := P.zeroLevi.lieAlgebra)
  obtain ⟨g,hT⟩ := P.zeroLevi.exists_thetaStableCartan_conj hM hX
  obtain ⟨H,e,_,he,ht,hh,_,_,_,hInf⟩ := inducedInfinitesimalCharacter A _ _ P hR _ hT
  obtain ⟨Λₘ,hΛₘ⟩ := harishChandraParameterExistence _ _ ht χₘ
  obtain ⟨Λ,χ,ha,hp,hχ⟩ := (hInf σ Λₘ χₘ hΛₘ hm).1 (P.imaginaryProjection ν)
  refine ⟨_,Λ,χ,hh,hp,imaginaryOnDerived_of_inducing H e he (fun t => h.zeroLevi_compact t)
    Λ Λₘ _ ha ?_ (P.imaginaryProjection_re ν),hχ⟩
  intro t hd
  apply h.parameter_zero_on_derived ht hΛₘ hm t
  have eq : (e (0,t)).val = j t := by
    apply Subtype.ext
    rw [he,Submodule.coe_zero,zero_add]; rfl
  rwa [← eq]

theorem exists_compactType_of_imaginarySeries {n : ℕ}
    {parts : Fin n → HilbertRepresentation.{v,v} (R.complexLieNormalizer Q.lie)}
    (hs : h.imaginarySeries.IsOrthogonalSumOf parts) (a : Fin n) :
    ∃ μ : VoganCompactType.{u,v,0} Q.levi.group, μ.MeetsGradingBound.{k,r} ∧
      μ.OccursIn (hilbertPairModule Q.levi.group (parts a)) :=
  h.imaginarySeries_parameter.exists_compactType_of_sum h.imaginarySeries_unitary hs a

end VoganCharacterData.HasThetaStableData
end Langlands.RealReductive
