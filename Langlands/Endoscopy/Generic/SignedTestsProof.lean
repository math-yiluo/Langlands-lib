import Langlands.Endoscopy.Generic.SignedTests
import Langlands.Endoscopy.Generic.SignedSplittingProof
import Langlands.Endoscopy.Generic.SignedFiltrationProof
import Langlands.Endoscopy.Generic.SignedGermOrbitsProof
import Langlands.Endoscopy.Generic.NormalizedPatchProof

/-! # Constructing the signed tests from the fixed Lie algebra -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open GeneralLinear HarmonicAnalysis HarmonicAnalysis.UnitConjugation MeasureTheory Filter
open Tempered NormedSpace Whittaker
open scoped _root_.Topology NNReal Classical
universe h o k
namespace SignedTests

private theorem coordinates {F E T : Type} [Field F] [CharZero F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [AddCommGroup T] [Module F T]
    (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) (n : ℕ)
    (i : T →ₗ[F] Matrix (Fin (n+1)) (Fin (n+1)) E) (z : T)
    (hi : Function.Injective i) (hr : ∀ v, v ∈ Set.range i ↔ signedAdjoint σ (n+1) v = -v)
    (hz : i z = oppositeUnitShift (n+1) E) :
    let X := signedMovingUpper σ (n+1)
    let Y := signedMovingLower σ (n+1)
    Module.finrank F X ≤ Module.finrank F Y ∧
    ∃ (J : ((X × Y) × T) ≃ₗ[F] Matrix (Fin (n+1)) (Fin (n+1)) E) (q : Module.End F T),
      (∀ v, J (0,v) = i v) ∧
      (∀ y, signedAdjoint σ (n+1) (J y) = -J (-y.1,y.2)) ∧
      (∀ y, J ((y.1.1,0),q y.2) = strictUpperProjection F E (n+1) (J y)) ∧
      J (0,z) = oppositeUnitShift (n+1) E := by
  intro X Y
  obtain ⟨hdim,J₀,q₀,_,hJ,hS,hP,-⟩ := signedSplitting σ hσ n
  let K := signedFixed σ (n+1)
  have hk (v) : v ∈ Set.range i ↔ v ∈ K := by
    unfold K
    rw [hr, signedFixed, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply,
      eq_neg_iff_add_eq_zero]
  let j := i.codRestrict K fun v => (hk _).mp ⟨v,rfl⟩
  have hj : Function.Bijective j := by
    refine ⟨fun _ _ h => hi (congrArg Subtype.val h),?_⟩
    intro v
    obtain ⟨w,hw⟩ := (hk v.val).mpr v.property
    exact ⟨w,Subtype.ext hw⟩
  let e := LinearEquiv.ofBijective j hj
  let J := (((LinearEquiv.refl F (X × Y)).prodCongr e).trans J₀)
  let q := e.symm.toLinearMap.comp (q₀.comp e.toLinearMap)
  have hJ0 (v) : J (0,v) = i v := by
    change J₀ (0,e v) = i v
    rw [hJ]
    change 0 + 0 + i v = i v
    simp
  refine ⟨hdim,J,q,hJ0,fun y => hS (y.1,e y.2),?_,(hJ0 z).trans hz⟩
  intro y
  change J₀ ((y.1.1,0),e (e.symm (q₀ (e y.2)))) = _
  rw [e.apply_symm_apply]
  exact hP (y.1,e y.2)

private theorem germ {G : Type} [TopologicalSpace G] {T : Type} [TopologicalSpace T] [Zero T]
    {O : Type o} [Fintype O] (Γ : CharacterGerm.{0,0,o,k} Unit T O) (r₀ : O) (b : ℝ)
    (hb : 0 < b) (R : SchwartzBruhat T →ₗ[ℂ] SchwartzBruhat T) (S : SchwartzBruhat T → SchwartzBruhat G)
    (D : Distribution G) : TwistedGerm (normalizeSignedTerm Γ r₀ b) R S D ↔ TwistedGerm Γ R S D := by
  let A := normalizeSignedTerm Γ r₀ b
  have he (φ : SchwartzBruhat T) : (∑ a, A.coeff () a * A.regular a (R φ)) =
      ∑ a, Γ.coeff () a * Γ.regular a (R φ) := by
    refine Finset.sum_congr rfl ?_
    intro a _
    by_cases ha : a = r₀
    · have hb' := Complex.ofReal_ne_zero.mpr hb.ne'
      simp only [A, normalizeSignedTerm, ite_eq_left ha, LinearMap.smul_apply, smul_eq_mul]
      rw [← mul_assoc, div_mul_cancel₀ _ hb']
    · simp only [A, normalizeSignedTerm, ite_eq_right ha]
  change TwistedGerm A R S D ↔ _
  unfold TwistedGerm
  simp only [he]
  rfl

private theorem data {F E T : Type} [Field F] [Field E] [Algebra F E]
    [AddCommGroup T] [Module F T] [TopologicalSpace T] {H : Type h} [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H] [MulAction H T]
    {ν : Measure H} {n : ℕ} {i : T →ₗ[F] Matrix (Fin n) (Fin n) E} {z : T}
    {O : Type o} {Γ : CharacterGerm.{0,0,o,k} Unit T O} {r₀ : O}
    (hΓ : SignedGermData ν i z Γ r₀) (b : ℝ) (hq : QuotientOrbital ν z ((b : ℂ) • Γ.regular r₀)) :
    SignedGermData ν i z (normalizeSignedTerm Γ r₀ b) r₀ := by
  obtain ⟨x,y,hz,hd,hx,hy⟩ := hΓ
  refine ⟨x,y,hz,hd,?_,hy⟩
  intro a
  refine ⟨(hx a).1,(hx a).2.1,?_⟩
  by_cases ha : a = r₀
  · subst a
    simpa only [normalizeSignedTerm, ite_true, hz] using hq
  · simpa only [normalizeSignedTerm, ite_eq_right ha] using (hx a).2.2

end SignedTests

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

open scoped _root_.Matrix.Norms.Elementwise in
set_option maxHeartbeats 2600000 in
theorem signedTests : SignedTestsStatement.{h,o,k} := by
  intro F _ _ _ _ _ _ E _ _ _ _ _ _ _ _ _ _ T _ _ _ _ _ _ _ _
    H _ _ _ _ _ _ _ _ _ _ σ hσ n ψ i z G
  let _ : MeasurableSpace G := borel G
  let _ : BorelSpace G := ⟨rfl⟩
  intro θ U χ X Y m δ τ r ι he hfix hi hr ha hz μ _ _ ν _ _ dT
  let N := Matrix (Fin (n+1)) (Fin (n+1)) E
  let ringN : NormedRing N :=
    { (Matrix.normedAddCommGroup : NormedAddCommGroup N),
      (inferInstance : Ring N) with norm_mul_le := UltrametricMatrix.norm_mul_le }
  let _ : NormedAlgebra F N :=
    { (inferInstance : Algebra F N) with norm_smul_le := fun c B => (norm_smul c B).le }
  have : @CompleteSpace N ringN.toUniformSpace :=
    inferInstanceAs (CompleteSpace (Fin (n+1) → Fin (n+1) → E))
  have : @IsUltrametricDist N ringN.toDist :=
    inferInstanceAs (IsUltrametricDist (Fin (n+1) → Fin (n+1) → E))
  let _ : FiniteDimensional F N := FiniteDimensional.trans F E N
  let _ : ProperSpace X := FiniteDimensional.proper F X
  let _ : ProperSpace Y := FiniteDimensional.proper F Y
  have htop : IsModuleTopology F (X × Y) := isModuleTopologyOfFiniteDimensional
  obtain ⟨hdim,J,q,hJ,hS,hP,hJz⟩ := SignedTests.coordinates σ hσ n i z hi.injective hr hz
  obtain ⟨V,f,β,hs,hn,d,Z,s,hV,hV1,hconj,hf,hf1,hfv,hfe,hβ,hd,hZo,hZc,-,ht,hdual,tests⟩ :=
    @signedFiltration.{h,o,k} F _ _ _ _ _ _ E _ _ _ _ _ _ _ _ _ _
      X Y T _ _ _ _ _ _ _ _ _ _ htop _ _ _ _ _ _ _ _ H _ _ _ _ _ _ _ _ _
      σ hσ n ψ J.toContinuousLinearEquiv
      (LinearMap.toContinuousLinearMap q) z
      ι he hfix hS hP hJz hdim
  obtain ⟨c,P,u,hc,hhaar,hright,hpush,hfib,hu,-,hisol⟩ := tests μ ν dT
  obtain ⟨hcont,hm⟩ := signedOrbitModulus σ hσ (n+1) ι i he hfix hi hr ha
  have hcomm : SMulCommClass H F T := ⟨fun j a v => hi.injective (by
    simp only [ha, map_smul, mul_smul_comm, smul_mul_assoc])⟩
  have hθ := continuous_glTwist σ (n+1) hσ σ.toLinearEquiv.toContinuousLinearEquiv.continuous
  have hpos : 0 < m := NNReal.coe_pos.mpr distribHaarChar_pos
  have hex (v) (hv : v ∈ f.source) : (ι (f v)).val = exp (i v) := by
    rw [← hJ]
    exact hfe v hv
  refine ⟨hθ,hcont,hcomm,pow_pos hpos _,pow_pos hpos _,V,f,β,hs,hn,(fun j => s ^ j),c,P,u,
    hV,hV1,hconj,hf,hf1,hfv,hex,?_,ht,hc,hhaar,hright,hpush,hfib,hu,?_⟩
  · intro v w
    rw [← hJ,← hJ]
    exact hβ v w
  intro O _ Γ r₀ hΓ
  obtain ⟨-,-,-,-,hrank,hq,-⟩ := signedGermOrbits (c • ν) σ hσ n ι i z he hfix hi hr ha hz Γ r₀ hΓ
  obtain ⟨hnil,-,⟨a,ha1,hac,-,hsec⟩,-⟩ := signedOrbitSection σ hσ n ι i z he hfix hi.continuous
    hi.injective (fun v => (hr _).mp ⟨v,rfl⟩) ha hz
  let ρ : H →* N := (Units.coeHom N).comp ι
  have hact (g : H) : i (g • z) = ρ g * i z * ρ g⁻¹ := by
    change i (g • z) = (ι g).val * i z * (ι g⁻¹).val
    rw [map_inv,ha]
  have hd' (w : T) : i (d w) = i z * i w - i w * i z := by
    rw [hz,← hJ (d w),← hJ w]
    exact hd w
  have hrank' := ((hm z).1 d hd').trans hrank
  obtain ⟨b,hb,hqb,hpatch⟩ := normalizedPatch (c • ν) i.toContinuousLinearMap ρ f z d Z
    (Γ.regular r₀) hi hf hf1 hex hnil hact hd' ⟨a,ha1,hac,hsec⟩ hZo hZc hq
  let A := normalizeSignedTerm Γ r₀ b
  have hre : A.regular r₀ = (b : ℂ) • Γ.regular r₀ := by
    simp [A,normalizeSignedTerm]
  have hA : SignedGermData (c • ν) i z A r₀ := SignedTests.data hΓ b hqb
  obtain ⟨hreg,hlow,hsr,hsl,-,-,hind⟩ := signedGermOrbits (c • ν) σ hσ n ι i z he hfix hi hr ha
    hz A r₀ hA
  refine ⟨b,hb,hA,SignedTests.germ Γ r₀ b hb _ _,hreg,hlow,hind ψ hs hn dT,?_⟩
  apply hisol A r₀ hreg hlow hsr hsl
  let hB := isSelfDualBicharacter_pairingCharacter ψ hs hn
  have hp := hpatch _ _ (hB.isOpen_annihilator hZc) (hB.isCompact_annihilator_compactOpen Z hZo hZc)
    hdual ht
  rw [hre]
  rw [hrank'] at hp
  exact hp

end Langlands.Endoscopy.Generic
