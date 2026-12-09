import Langlands.BaseChange.CyclicInductionFundamentalLemmaUniverse
import Langlands.BaseChange.CyclicInductionSupercuspidalCuspFormMatchingStatement
import Langlands.BaseChange.CuspFormRingEquiv
import Langlands.LocalField.CharZeroPadicRealization
import Langlands.Representation.Character.WeightedTest
import Langlands.Representation.Clifford.Classes
import Langlands.Representation.Hecke.CornerTransport
import Langlands.Representation.Smooth.AdmissibleSmallRealization

/-! # Universe transport for cyclic induction cusp-form matching -/

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis Langlands.JacquetLanglands
open Langlands.ClassFieldTheory.Local (normSubgroup_eq_of_baseAlgEquiv)
open Langlands.LocalClassField.UniverseZero (padicField_small)

universe u v w a b

/-- A finite extension of a characteristic-zero local field has a bicontinuous
algebra model in any universe. The topology on the model is its module topology
over the original base field. -/
theorem exists_equiv_localFieldModel (F : Type u) (E : Type v)
    [Field F] [CharZero F] [TopologicalSpace F]
    [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E] :
    ∃ (L : Type w) (_ : Field L) (_ : ValuativeRel L) (_ : TopologicalSpace L)
      (_ : IsNonarchimedeanLocalField L) (_ : Algebra F L) (_ : FiniteDimensional F L)
      (_ : IsModuleTopology F L) (e : E ≃ₐ[F] L), Continuous e ∧ Continuous e.symm := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  let P := CharZeroLocalField.padicField E
  let : Small.{0} P.Carrier := padicField_small P
  let : Small.{w} P.Carrier := small_lift P.Carrier
  let : Algebra F P.Carrier := ‹Algebra F E›
  let : TopologicalSpace P.Carrier := ‹TopologicalSpace E›
  have : FiniteDimensional F P.Carrier := ‹FiniteDimensional F E›
  have : IsModuleTopology F P.Carrier := ‹IsModuleTopology F E›
  let Q : PadicField.{w} (CharZeroLocalField.residueChar E) := padicFieldModel P
  let q : Q.Carrier ≃ₐ[Padic (CharZeroLocalField.residueChar E)] P.Carrier := padicFieldModelEquiv P
  let : TopologicalSpace Q.Carrier := Q.canonicalTopologicalData.topology
  let : ValuativeRel Q.Carrier := Q.canonicalTopologicalData.valuativeRel
  let : IsNonarchimedeanLocalField Q.Carrier := Q.canonicalTopologicalData.localField
  let : Algebra F Q.Carrier := padicFieldModelAlgebra F P
  let e : P.Carrier ≃ₐ[F] Q.Carrier := (Shrink.algEquiv F P.Carrier).symm
  have hTopology : P.canonicalTopologicalData.topology =
      (inferInstance : TopologicalSpace P.Carrier) :=
    P.canonicalTopologicalData.topology_eq_canonicalModule.trans
      (CharZeroLocalField.topologicalData E).topology_eq_canonicalModule.symm
  have he : Continuous e :=
    (congrArg (fun t => @Continuous P.Carrier Q.Carrier t _ q.symm) hTopology).mp
      (VirtualRepresentation.PadicSupercuspidal.continuous_algEquiv P Q q.symm)
  have he' : Continuous e.symm :=
    (congrArg (fun t => @Continuous Q.Carrier P.Carrier _ t q) hTopology).mp
      (VirtualRepresentation.PadicSupercuspidal.continuous_algEquiv Q P q)
  have : FiniteDimensional F Q.Carrier := Module.Finite.equiv e.toLinearEquiv
  have : IsModuleTopology F Q.Carrier := IsModuleTopology.iso
    { e.toLinearEquiv with continuous_toFun := he, continuous_invFun := he' }
  exact ⟨Q.Carrier, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, e, he, he'⟩

/-- Pullback along a group isomorphism admits an equivalent small admissible
realization on the target group. -/
theorem exists_admissible_on_equivalentGroup
    {G : Type u} {H : Type v} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [NonarchimedeanGroup H] [FirstCountableTopology H] {X : Type a} [AddCommGroup X] [Module ℂ X]
    (c : G ≃ₜ* H) (τ : Representation ℂ G X) (hτ : IsAdmissible τ) :
    ∃ S : SmoothRep.{0, v, b} ℂ H, S.IsAdmissible ∧
      Nonempty (τ.Equiv (S.representation.comp c.toMonoidHom)) := by
  have hcomp := (isAdmissible_comp_continuousMulEquiv_iff τ c.symm).mpr hτ
  obtain ⟨S, hS, ⟨B⟩⟩ :=
    exists_admissible_smoothRep_equiv_of_firstCountable.{v, a, b} _ hcomp
  refine ⟨S, hS, ⟨Representation.Equiv.mk B.toLinearEquiv ?_⟩⟩
  intro g
  have h := B.isIntertwining' (c g)
  change _ ∘ₗ τ (c.symm (c g)) = _ at h
  rw [c.symm_apply_apply] at h
  exact h

/-- Transport a character term by representation equivalence and pushforward of
Haar measure. -/
theorem distribution_pullback_of_equiv
    {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [IsTopologicalGroup H] [T2Space G] [T2Space H]
    [LocallyCompactSpace G] [LocallyCompactSpace H]
    [TotallyDisconnectedSpace G] [TotallyDisconnectedSpace H]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]
    {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (c : G ≃ₜ* H) (μ : Measure G) [μ.IsHaarMeasure]
    {τ : Representation ℂ G X} {ρ : Representation ℂ H Y}
    (B : τ.Equiv (ρ.comp c.toMonoidHom)) (hτ : IsAdmissible τ) (hρ : IsAdmissible ρ)
    (f : SchwartzBruhat H) :
    letI := c.isHaarMeasure_map μ
    Character.distribution μ τ hτ (Hecke.TestFunction.pullback c.toHomeomorph f) =
      Character.distribution (μ.map c) ρ hρ f := by
  let := c.isHaarMeasure_map μ
  have hcomp := isAdmissible_of_equiv B hτ
  rw [Character.distribution_eq_of_equiv μ hτ hcomp B]
  exact Character.distribution_pullback c μ (μ.map c) ⟨c.continuous.measurable, rfl⟩ ρ hρ hcomp f

private def equivComp_conjugate {G H : Type*} [Group G] [Group H]
    {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (c : G →* H) {τ : Representation ℂ G X} {ρ : Representation ℂ H Y}
    (B : τ.Equiv (ρ.comp c)) (α : G →* G) (β : H →* H) (hα : ∀ g, c (α g) = β (c g)) :
    Representation.Equiv (τ.comp α) ((ρ.comp β).comp c) :=
  Representation.Equiv.mk B.toLinearEquiv (fun g => by
    have h := B.isIntertwining' (α g)
    change _ = ρ (c (α g)) ∘ₗ _ at h
    rw [hα] at h
    exact h)

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_nonarchimedean

/-- The supercuspidal cusp-form matching premise is independent of the upper
field and upper representation universes. -/
abbrev CyclicInductionCuspFormMatchingUniverseStatement : Prop :=
  CyclicInductionSupercuspidalCuspFormMatchingStatement.{u, v, a} →
  CyclicInductionSupercuspidalCuspFormMatchingStatement.{u, w, b}

set_option maxHeartbeats 1300000 in
/-- Apply matching in an isomorphic upper field with a small realization of the
supercuspidal representation. -/
theorem cyclicInductionCuspFormMatching_of_upperUniverses :
    CyclicInductionCuspFormMatchingUniverseStatement.{u, v, w, a, b} := by
  intro hCM F _ _ _ _ _ E _ _ _ _ _ _ _ σ d m hcyc hm κ hκ hNorm basis x hx heig
    X _ _ τ hsc hi hstable
  obtain ⟨L, _, _, _, _, _, _, _, e, he, he'⟩ := exists_equiv_localFieldModel.{u, w, v} F E
  let c := generalLinearRingEquiv (n := m) e.toRingEquiv he he'
  obtain ⟨S, -, ⟨B⟩⟩ := exists_admissible_on_equivalentGroup.{w, v, b, a} c τ hsc.1
  let ρ := S.representation
  have hsc' : GeneralLinear.IsSupercuspidal ρ :=
    (GeneralLinear.isSupercuspidal_comp_fieldEquiv_iff m e.toRingEquiv he he' ρ).mp
      (GeneralLinear.isSupercuspidal_of_equiv B hsc)
  have hi' : ρ.IsIrreducible :=
    (isIrreducible_comp_continuousMulEquiv_iff ρ c).mp ((isIrreducible_iff_of_equiv B).mp hi)
  let σ' := e.autCongr σ
  let α (k : ℕ) := (entrywiseAut (σ ^ k) m).toMonoidHom
  let β (k : ℕ) := (entrywiseAut (σ' ^ k) m).toMonoidHom
  have hpow (k : ℕ) (g : GeneralLinear m E) : c (α k g) = β k (c g) := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    change e ((σ ^ k) (g i j)) = (e.autCongr σ ^ k) (e (g i j))
    rw [← map_pow]
    change e ((σ ^ k) (g i j)) = e ((σ ^ k) (e.symm (e (g i j))))
    rw [e.symm_apply_apply]
  let Bk (k : ℕ) : Representation.Equiv (τ.comp (α k)) ((ρ.comp (β k)).comp c.toMonoidHom) :=
    equivComp_conjugate c.toMonoidHom B (α k) (β k) (hpow k)
  have hstable' (k : ℕ) (hk₀ : 0 < k) (hk : k < d) : ¬ IsSigmaStable (σ' ^ k) m ρ := by
    rintro ⟨ek⟩
    exact hstable k hk₀ hk ⟨(B.trans (Langlands.Clifford.equivComp ek c.toMonoidHom)).trans (Bk k).symm⟩
  let basis' := basisUnderRingEquiv (RingEquiv.refl F) e.toRingEquiv (fun y => e.commutes y) basis
  have hNorm' : κ.ker = LocalClassField.normSubgroup F L :=
    hNorm.trans (normSubgroup_eq_of_baseAlgEquiv F E L e)
  have hx' : e x ≠ 0 := (map_ne_zero e).mpr hx
  have heig' : σ' (e x) = (-1) ^ (m * (d - 1)) * e x := by
    change e (σ (e.symm (e x))) = _
    rw [e.symm_apply_apply, heig]
    simp only [map_mul, map_pow, map_neg, map_one]
  intro μG _ μH _
  let : MeasurableSpace (GeneralLinear (m * d) F) := borel _
  let : BorelSpace (GeneralLinear (m * d) F) := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear m E) := borel _
  let : BorelSpace (GeneralLinear m E) := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear m L) := borel _
  let : BorelSpace (GeneralLinear m L) := ⟨rfl⟩
  let μH' := μH.map c
  have : μH'.IsHaarMeasure := c.isHaarMeasure_map μH
  have htest := hCM F L σ' d m (hcyc.autCongr e) hm κ hκ hNorm' basis' (e x) hx' heig'
    S ρ hsc' hi' hstable' μG μH'
  obtain ⟨φ, f', z, hφ, hf, hM, hz, hChar, hCharK⟩ := htest
  let f := Hecke.TestFunction.pullback c.toHomeomorph f'
  refine ⟨φ, f, z, hφ, hasVanishingConstantTerms_comp_ringEquiv e.toRingEquiv he he' hf,
    areKappaMatching_pullbackUpper e he he' basis σ κ x μG μH φ f' hM, hz, ?_, ?_⟩
  · exact (distribution_pullback_of_equiv c μH B hsc.1 hsc'.1 f').trans hChar
  · intro k hk hkτ
    have hkρ : IsAdmissible (ρ.comp (β k)) :=
      (isAdmissible_comp_continuousMulEquiv_iff _ c).mp (isAdmissible_of_equiv (Bk k) hkτ)
    exact (distribution_pullback_of_equiv c μH (Bk k) hkτ hkρ f').trans (hCharK k hk hkρ)

end Langlands.BaseChange
