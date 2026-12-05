import Langlands.BaseChange.SubgroupCharacter.SubgroupDescendedFourierVanishing
import Langlands.BaseChange.TwistedCharacter.AdjointExponentialCutoff
import Langlands.BaseChange.TwistedCharacter.CyclicDescendedDensityFromFourier
import Langlands.BaseChange.TwistedCharacter.LocalAlgebraCharacteristicHowe
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupCharacteristicHoweRestriction
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupFourierLocalDensity
import Langlands.HarmonicAnalysis.UnitConjugation.ExponentialStraighteningFromConjugators
import Langlands.HarmonicAnalysis.UnitConjugation.SmallExponentialConjugators
import Langlands.Group.GL.LocalFieldTopology

/-!
# Local density of the descended character of an open subgroup from Fourier regularity

The exponential cutoff of the descended slice distribution (`subgroupExponentialCutoff`) is the
Library's `adjointExponentialCutoff` for an open subgroup `K` of the unit group and invariance
under a subgroup `Γ` of the units of the centralizer. With it,
`subgroupDescendedDensityFromFourier` derives the local density at zero of the descended
character distribution of an open subgroup of `GL_n(F)` of finite index containing the
commutator subgroup from Fourier regularity and conic finiteness for such subgroups of the units
(`SubgroupDescendedDensityFromFourierStatement`). See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open HarmonicAnalysis UnitConjugation MeasureTheory Set Metric Function _root_.Topology
open Hecke.TestFunction (pullback pullback_apply)

section Transport

variable {A : Type*} [NormedRing A] {C : Set A} (hC : IsClosed C)

local notation "q" => (fun x : C => NormedSpace.exp (x : A) - 1)

/-- The exponential cutoff of `T` evaluates, on a test transported along an open embedding `i`
into `C`, as `T` on the same test transported along `j = exp ∘ i - 1`. -/
theorem exponentialCutoffDistribution_chart {K : Type*} [TopologicalSpace K]
    (he : IsOpenEmbedding q) (T : Distribution A) {i j : K → A}
    (hi : IsOpenEmbedding i) (hj : IsOpenEmbedding j) (hC₀ : ∀ k, i k ∈ C)
    (hEval : ∀ k, q ⟨i k, hC₀ k⟩ = j k) (g : SchwartzBruhat K) :
    exponentialCutoffDistribution hC he T (openEmbeddingTestExtension hi g) =
      T (openEmbeddingTestExtension hj g) := by
  apply congrArg T
  apply Hecke.TestFunction.ext
  intro y
  change openEmbeddingTestExtension he
    (SchwartzBruhat.restrictClosed hC (openEmbeddingTestExtension hi g)) y = _
  by_cases hy : y ∈ range q
  · obtain ⟨x, rfl⟩ := hy
    rw [openEmbeddingTestExtension_apply, SchwartzBruhat.restrictClosed_apply]
    by_cases hx : x.val ∈ range i
    · obtain ⟨k, hk⟩ := hx
      have h : q x = j k := (congrArg q (Subtype.ext hk)).symm.trans (hEval k)
      rw [← hk, openEmbeddingTestExtension_apply, h, openEmbeddingTestExtension_apply]
    · have hy' : q x ∉ range j := by
        rintro ⟨k, hk⟩
        exact hx ⟨k, congrArg Subtype.val (he.injective ((hEval k).trans hk))⟩
      rw [openEmbeddingTestExtension_apply_of_not_mem _ _ hx,
        openEmbeddingTestExtension_apply_of_not_mem _ _ hy']
  · have hy' : y ∉ range j := by
      rintro ⟨k, rfl⟩
      exact hy ⟨⟨i k, hC₀ k⟩, hEval k⟩
    rw [openEmbeddingTestExtension_apply_of_not_mem _ _ hy,
      openEmbeddingTestExtension_apply_of_not_mem _ _ hy']

variable {F : Type*} [NontriviallyNormedField F] [hComp : CompleteSpace F] [hChar : CharZero F]
  [hAlg : NormedAlgebra F A] [hFin : FiniteDimensional F A]

include hComp hChar hAlg hFin in
/-- `exp - 1` commutes with conjugation by a unit. -/
theorem exp_sub_one_conjugationHomeomorph (u : Aˣ) (x : A) :
    NormedSpace.exp (conjugationHomeomorph u x) - 1 =
      conjugationHomeomorph u (NormedSpace.exp x - 1) := by
  let e : A ≃ₐ[F] A :=
    { conjugationLinearEquiv F u with
      map_mul' := fun _ _ => by simp [mul_assoc]
      commutes' := fun a => by
        change (u : A) * algebraMap F A a * ((u⁻¹ : Aˣ) : A) = algebraMap F A a
        rw [← Algebra.commutes a (u : A), mul_assoc, Units.mul_inv, mul_one] }
  exact (map_exp_sub_one e x).symm

include hComp hChar hAlg hFin in
/-- The exponential cutoff of a `Γ`-invariant distribution from a `Γ`-stable domain is
`Γ`-invariant. -/
theorem exponentialCutoffDistribution_subgroupInvariant (Γ : Subgroup Aˣ)
    (he : IsOpenEmbedding q) (T : Distribution A) (hT : IsSubgroupConjugationInvariant Γ T)
    (hCInv : ∀ u ∈ Γ, ∀ x, conjugationHomeomorph u x ∈ C ↔ x ∈ C) :
    IsSubgroupConjugationInvariant Γ (exponentialCutoffDistribution hC he T) := by
  apply (isSubgroupConjugationInvariant_iff _ _).mpr
  intro u hu f
  let e := conjugationHomeomorph u
  let eC : C ≃ₜ C := e.subtype (fun x => (hCInv u hu x).symm)
  have hEq (x : C) : q (eC x) = e (q x) := exp_sub_one_conjugationHomeomorph (F := F) u x.val
  let Ext := openEmbeddingTestExtension he
  let Res := SchwartzBruhat.restrictClosed hC
  have hTest : Ext (Res (pullback e f)) = pullback e (Ext (Res f)) := by
    apply Hecke.TestFunction.ext
    intro y
    by_cases hy : y ∈ range q
    · obtain ⟨x, rfl⟩ := hy
      rw [show Ext (Res (pullback e f)) (q x) = Res (pullback e f) x from
          openEmbeddingTestExtension_apply he _ x,
        SchwartzBruhat.restrictClosed_apply, pullback_apply, pullback_apply, ← hEq,
        show Ext (Res f) (q (eC x)) = Res f (eC x) from openEmbeddingTestExtension_apply he _ (eC x),
        SchwartzBruhat.restrictClosed_apply]
      rfl
    · have hy' : e y ∉ range q := by
        rintro ⟨x, hx⟩
        exact hy ⟨eC.symm x, e.injective (by rw [← hEq, eC.apply_symm_apply, hx])⟩
      rw [pullback_apply]
      exact (openEmbeddingTestExtension_apply_of_not_mem he _ hy).trans
        (openEmbeddingTestExtension_apply_of_not_mem he _ hy').symm
  change T (Ext (Res (pullback e f))) = T (Ext (Res f))
  rw [hTest]
  exact (isSubgroupConjugationInvariant_iff Γ T).mp hT u hu _

end Transport

section Slice

variable {F A : Type*} [NontriviallyNormedField F] [ProperSpace F] [CharZero F]
  [NormedRing A] [NormedAlgebra F A] [CompleteSpace A] [FiniteDimensional F A]
  [IsUltrametricDist A] (α : A ≃ₐ[F] A) (K : Subgroup Aˣ)

local notation "S" => adjointFixedAlgebra α
local notation "U" => adjointConjugationDomain α
local notation "UK" => subgroupConjugationDomain α K
private local instance : IsUltrametricDist S := IsUltrametricDist.subtype (fun x : A => x ∈ S)

/-- The invariant cutoff of the descended distribution of an open subgroup `K` gives a
`Γ`-invariant additive distribution on the centralizer `S` agreeing in small exponential charts
both with the slice distribution `T` and with its extension `T₀`. -/
def SubgroupExponentialCutoffStatement (hK : IsOpen (K : Set Aˣ)) (Γ : Subgroup Sˣ) (C : Set S)
    (T₀ : Distribution S) (T : Distribution UK) : Prop :=
  have := ‹CharZero F›;
  IsClopen C → (0 : S) ∈ C → C ⊆ UK → IsSubgroupConjugationInvariant Γ T₀ →
  (∀ f : SchwartzBruhat UK, support (f : UK → ℂ) ⊆ Subtype.val ⁻¹' C →
    T₀ (SchwartzBruhat.extendZero (isOpen_subgroupConjugationDomain α K hK) f) = T f) →
  InvariantExponentialDomainStatement S →
  ∃ D : Distribution S, IsSubgroupConjugationInvariant Γ D ∧
    SubgroupExponentialTestAgreement α K hK D T ∧
    ∃ δ > (0 : ℝ), ∀ (t : ℝ) (ht : 0 < t) (ht₁ : t < 1), t ≤ δ →
      ∀ (htK : (normUnitCongruence (R := A) ht.le ht₁ : Set Aˣ) ⊆ K)
        (htU : closedBall (0 : S) t ⊆ U),
        ∀ E : closedBall (0 : S) t ≃ₜ normUnitCongruence (R := S) ht.le ht₁,
          (∀ x, ((E x).val : S) = NormedSpace.exp (x : S)) →
          ExponentialTraceChartAgreement (IsUltrametricDist.isOpen_closedBall (0 : S) ht.ne') E
            ((isOpen_subgroupConjugationDomain α K hK).isOpenEmbedding_subtypeVal.comp
              (isOpenEmbedding_subgroupNormSlice α K ht ht₁ htK htU hK)) D T₀

set_option maxHeartbeats 1600000 in
/-- The exponential cutoff of `T₀` is the required `Γ`-invariant distribution. -/
theorem subgroupExponentialCutoff (hK : IsOpen (K : Set Aˣ)) (Γ : Subgroup Sˣ) (C : Set S)
    (T₀ : Distribution S) (T : Distribution UK) :
    SubgroupExponentialCutoffStatement α K hK Γ C T₀ T := by
  intro hC h₀ hCU hInv hAgree hDomain
  obtain ⟨Ω, hΩ, hΩ₀, hΩinv, he⟩ := hDomain
  let D := exponentialCutoffDistribution hΩ.1 he T₀
  let hU := isOpen_subgroupConjugationDomain α K hK
  obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.mp ((hC.2.inter hΩ.2).mem_nhds ⟨h₀, hΩ₀⟩)
  have hδ (t : ℝ) (ht : t ≤ r / 2) : closedBall (0 : S) t ⊆ C ∩ Ω :=
    (closedBall_subset_ball (ht.trans_lt (half_lt_self hr))).trans hrB
  have hBoth (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) (htδ : t ≤ r / 2)
      (htK : (normUnitCongruence (R := A) ht.le ht₁ : Set Aˣ) ⊆ K)
      (htU : closedBall (0 : S) t ⊆ U)
      (E : closedBall (0 : S) t ≃ₜ normUnitCongruence (R := S) ht.le ht₁)
      (hE : ∀ x, ((E x).val : S) = NormedSpace.exp (x : S)) :
      ExponentialTraceChartAgreement (IsUltrametricDist.isOpen_closedBall (0 : S) ht.ne') E
        (isOpenEmbedding_subgroupNormSlice α K ht ht₁ htK htU hK) D T ∧
      ExponentialTraceChartAgreement (IsUltrametricDist.isOpen_closedBall (0 : S) ht.ne') E
        (hU.isOpenEmbedding_subtypeVal.comp
          (isOpenEmbedding_subgroupNormSlice α K ht ht₁ htK htU hK)) D T₀ := by
    let M := normUnitCongruence (R := S) ht.le ht₁
    let b := subgroupNormSlice α K ht ht₁ htK htU
    let hb := isOpenEmbedding_subgroupNormSlice α K ht ht₁ htK htU hK
    have hJ : IsOpenEmbedding ((Subtype.val : UK → S) ∘ b) := hU.isOpenEmbedding_subtypeVal.comp hb
    have hI : IsOpenEmbedding ((Subtype.val : closedBall (0 : S) t → S) ∘ E.symm) :=
      (IsUltrametricDist.isOpen_closedBall (0 : S) ht.ne').isOpenEmbedding_subtypeVal.comp
        E.symm.isOpenEmbedding
    have hΩMem (k : M) : (E.symm k).val ∈ Ω := (hδ t htδ (E.symm k).property).2
    have hChart (k : M) : NormedSpace.exp ((E.symm k).val : S) - 1 = (b k).val := by
      have h := hE (E.symm k)
      rw [E.apply_symm_apply] at h
      exact congrArg (fun y : S => y - 1) h.symm
    have hValue (g : SchwartzBruhat M) : D (openEmbeddingTestExtension hI g) =
        T₀ (openEmbeddingTestExtension hJ g) :=
      exponentialCutoffDistribution_chart hΩ.1 he T₀ hI hJ hΩMem hChart g
    refine ⟨fun g => (hValue g).trans ?_, hValue⟩
    have hSupport : support (openEmbeddingTestExtension hb g : UK → ℂ) ⊆
        Subtype.val ⁻¹' C := by
      intro y hy
      have hR : y ∈ range b := by
        by_contra hn
        exact hy (openEmbeddingTestExtension_apply_of_not_mem hb g hn)
      obtain ⟨k, rfl⟩ := hR
      have hk : (b k).val ∈ closedBall (0 : S) t := by
        rw [mem_closedBall, dist_zero_right]
        exact k.property
      exact (hδ t htδ hk).1
    have hTest : openEmbeddingTestExtension hJ g =
        SchwartzBruhat.extendZero hU (openEmbeddingTestExtension hb g) := by
      apply Hecke.TestFunction.ext
      intro y
      by_cases hy : y ∈ range ((Subtype.val : UK → S) ∘ b)
      · obtain ⟨k, rfl⟩ := hy
        exact (openEmbeddingTestExtension_apply hJ g k).trans (by
          rw [show ((Subtype.val : UK → S) ∘ b) k = (b k).val from rfl,
            SchwartzBruhat.extendZero_apply_subtype, openEmbeddingTestExtension_apply])
      · rw [openEmbeddingTestExtension_apply_of_not_mem hJ g hy]
        by_cases hyU : y ∈ UK
        · rw [SchwartzBruhat.extendZero_apply_of_mem hU _ hyU]
          symm
          exact openEmbeddingTestExtension_apply_of_not_mem hb g fun ⟨k, hk⟩ =>
            hy ⟨k, congrArg Subtype.val hk⟩
        · exact (SchwartzBruhat.extendZero_apply_of_not_mem hU _ hyU).symm
    rw [hTest, hAgree _ hSupport]
  refine ⟨D, exponentialCutoffDistribution_subgroupInvariant (F := F) hΩ.1 _ he T₀ hInv
      (fun u _ x => hΩinv u x),
    ⟨r / 2, half_pos hr, fun t ht ht₁ htδ htK htU E hE =>
      (hBoth t ht ht₁ htδ htK htU E hE).1⟩,
    r / 2, half_pos hr, fun t ht ht₁ htδ htK htU E hE => (hBoth t ht ht₁ htδ htK htU E hE).2⟩

end Slice

section Density

/-- The local density at zero of the descended character distribution of an open subgroup `K` of
`GL_n(F)` of finite index containing the commutator subgroup, at a semisimple point `s ∈ K`. -/
def SubgroupGLDescendedLocalDensityStatement.{u, w} : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ),
    haveI := LocalFieldTopology.generalLinear_t2Space F n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
    let Mat := Matrix (Fin n) (Fin n) F
    let G := GeneralLinear n F
    letI : NontriviallyNormedField F := LocalGalois.localNormedField F
    letI : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
    letI : IsModuleTopology F Mat := inferInstanceAs (IsModuleTopology F (Fin n → Fin n → F))
    letI : NormedRing Mat := finiteAlgebraNormedRing F Mat
    letI : NormedAlgebra F Mat := finiteAlgebraNormedAlgebra F Mat
    haveI : ProperSpace Mat := FiniteDimensional.proper F Mat
    letI : MeasurableSpace G := borel G
    haveI : BorelSpace G := ⟨rfl⟩
    ∀ (K : Subgroup G) (hK : IsOpen (K : Set G)), K.FiniteIndex → commutator G ≤ K →
    haveI : LocallyCompactSpace K := hK.locallyCompactSpace
    ∀ {W : Type w} [AddCommGroup W] [Module ℂ W]
      (π : Representation ℂ K W) (hπ : IsAdmissible π), π.IsIrreducible →
      ∀ (s : K) (α : Mat ≃ₐ[F] Mat),
        (∀ x : Mat, α x = conjugationHomeomorph (s : G) x) →
        Module.End.IsSemisimple α.toLinearMap →
      ∀ (ν : Measure K) [ν.IsHaarMeasure] [ν.IsMulRightInvariant],
        let S := adjointFixedAlgebra α
        let UK := subgroupConjugationDomain α K
        letI : MeasurableSpace S := borel S
        ∀ (ρ : AdditiveHaarMeasure S) (P : SchwartzBruhat (K × UK) →ₗ[ℂ] SchwartzBruhat K)
          (T : Distribution UK) (T₀ : Distribution S) (C : Set S),
          IsClopen C → 0 ∈ C → C ⊆ UK →
          SchwartzBruhat.IsTestPushforward (ν.prod (ρ.measure.comap Subtype.val)) ν
            (subgroupSliceConjugation α K s) P →
          (Character.distribution ν π hπ).comp P =
            Distribution.tensor (Distribution.ofMeasure ν) T →
          IsSubgroupConjugationInvariant (subgroupFixedUnits α K) T₀ →
          T₀ ∈ Distribution.supportedOn C →
          (∀ f : SchwartzBruhat UK, support (f : UK → ℂ) ⊆ Subtype.val ⁻¹' C →
            T₀ (SchwartzBruhat.extendZero (isOpen_subgroupConjugationDomain α K hK) f) = T f) →
          ∃ V : Set S, IsOpen V ∧ 0 ∈ V ∧ ∃ θ : S → ℂ,
            LocallyIntegrableOn θ V ρ.measure ∧ ∀ f : SchwartzBruhat S,
              support (f : S → ℂ) ⊆ V → T₀ f = ∫ y, θ y * f y ∂ρ.measure

/-- Fourier regularity and conic finiteness for open subgroups of finite index containing the
commutator subgroup give the local density of the descended distributions. -/
def SubgroupDescendedDensityFromFourierStatement.{u, w} : Prop :=
  LieAlgebraSubgroupFourierRegularityStatement.{u, u} →
  LocalAlgebraSubgroupCharacteristicConicFinitenessStatement.{u, u} →
  SubgroupGLDescendedLocalDensityStatement.{u, w}

set_option maxHeartbeats 5200000 in
set_option synthInstance.maxHeartbeats 220000 in
/-- The proof of `cyclicDescendedDensityFromFourier`, for `K` and the units of the centralizer
lying in `K`. -/
theorem subgroupDescendedDensityFromFourier.{u, w} :
    SubgroupDescendedDensityFromFourierStatement.{u, w} := by
  intro hHC hConic F _ _ _ _ _ n Mat G
  have := LocalFieldTopology.generalLinear_t2Space F n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  let : SecondCountableTopology F := LocalFieldTopology.secondCountableTopology F
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  let : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  let : IsModuleTopology F Mat := inferInstanceAs (IsModuleTopology F (Fin n → Fin n → F))
  let : NormedRing Mat := finiteAlgebraNormedRing F Mat
  let : NormedAlgebra F Mat := finiteAlgebraNormedAlgebra F Mat
  let : IsUltrametricDist Mat := finiteAlgebraNormedRing_ultrametric F Mat
  let : ProperSpace Mat := FiniteDimensional.proper F Mat
  let : SecondCountableTopology Mat :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → F))
  let : MeasurableSpace Mat := borel Mat
  let : BorelSpace Mat := ⟨rfl⟩
  let : CompactOpenExhaustion Mat := compactOpenExhaustion_of_finiteDimensional F Mat
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  intro K hK hKi hKc
  let : LocallyCompactSpace K := hK.locallyCompactSpace
  intro W _ _ π hπ hirr s α hαs hα ν _ _ S UK
  let : MeasurableSpace S := borel S
  let : BorelSpace S := ⟨rfl⟩
  let : MeasurableSpace Sˣ := borel Sˣ
  let : BorelSpace Sˣ := ⟨rfl⟩
  let : ProperSpace S := FiniteDimensional.proper F S
  let : IsUltrametricDist S := IsUltrametricDist.subtype (fun x : Mat => x ∈ S)
  let : IsModuleTopology F S := isModuleTopologyOfFiniteDimensional
  let : CompactOpenExhaustion S := compactOpenExhaustion_of_finiteDimensional F S
  let : SecondCountableTopology S := IsEmbedding.subtypeVal.secondCountableTopology
  let : IsSemisimpleRing S := isSemisimpleRing_adjointFixedAlgebra α hα
  intro ρ P T T₀ C hC h₀ hCU hP hT hInv _ hAgree
  let : ρ.measure.IsAddHaarMeasure := ρ.isAddHaar
  let Γ := subgroupFixedUnits α K
  have hΓo : IsOpen (Γ : Set Sˣ) :=
    hK.preimage (Continuous.units_map (f := (adjointFixedAlgebra α).val.toMonoidHom)
      continuous_subtype_val)
  have : K.FiniteIndex := hKi
  have hΓi : Γ.FiniteIndex :=
    show (K.comap (Units.map (adjointFixedAlgebra α).val.toMonoidHom)).FiniteIndex from
      inferInstance
  have hΓc : commutator Sˣ ≤ Γ := by
    intro x hx
    change Units.map (adjointFixedAlgebra α).val.toMonoidHom x ∈ K
    apply hKc
    have h := Subgroup.mem_map_of_mem (Units.map (adjointFixedAlgebra α).val.toMonoidHom) hx
    rw [commutator_def, Subgroup.map_commutator] at h
    rw [commutator_def]
    exact Subgroup.commutator_mono le_top le_top h
  obtain ⟨Dexp, hDInv, hChart, r₀, hr₀, hChart₀⟩ :=
    subgroupExponentialCutoff α K hK Γ C T₀ T hC h₀ hCU hInv hAgree (invariantExponentialDomain F S)
  obtain ⟨ψ⟩ := nonempty_unitaryAdditiveCharacter F
  obtain ⟨d, hd⟩ := NormedField.exists_one_lt_norm F
  let B := adjointFixedTracePairing α
  have hB : IsInvariantPairing B :=
    ⟨adjointFixedTracePairing_isSymm α, adjointFixedTracePairing_nondegenerate α hα,
      adjointFixedTracePairing_conjugation α⟩
  let he := isSelfDualBicharacter_pairingCharacter ψ hB.isSymm hB.nondegenerate
  have heA := isSelfDualBicharacter_pairingCharacter ψ
    (Langlands.Algebra.regularTraceForm_isSymm F Mat)
    UnitConjugation.regularTraceForm_nondegenerate_of_isSemisimpleRing
  have hUnit := (localAlgebraCharacteristicHoweData.{u, u} F S).1
  have hFin := hConic F S Γ hΓo hΓi hΓc
  obtain ⟨δ, hδ, hCut⟩ := subgroupCharacteristicHoweRestriction (A := S) Γ d hUnit hFin hd
  let V := characteristicCone (A := S) F δ
  obtain ⟨ε, hε, hVan⟩ := subgroupDescendedFourierVanishing α K s ν ρ.measure π hπ ψ P T Γ Dexp
    hK hαs hα (exponentialStraighteningFromConjugators F Mat (smallExponentialConjugators F Mat))
    (exponentialStraighteningFromConjugators F S (smallExponentialConjugators F S)) hirr hP hT
    hΓo hDInv hChart heA he d hd V (isOpen_characteristicCone δ)
    (nilpotentAnnulus_subset_characteristicCone hd hδ)
  have hUo : IsOpen (adjointConjugationDomain α) := isOpen_adjointConjugationDomain α
  have hU₀ : (0 : S) ∈ adjointConjugationDomain α := (hCU h₀).1
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp (hUo.mem_nhds hU₀)
  let t := min (r / 2) (min (1 / 2 : ℝ) ε)
  have ht : 0 < t := lt_min (half_pos hr) (lt_min (by norm_num) hε)
  have ht₁ : t < 1 := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by norm_num)
  have htU : closedBall (0 : S) t ⊆ adjointConjugationDomain α :=
    (closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hr))).trans hrU
  let L := (IsUltrametricDist.closedBall_openAddSubgroup S ht).toAddSubgroup
  let L' := he.annihilator (L : Set S)
  have hLo : IsOpen (L : Set S) := IsUltrametricDist.isOpen_closedBall _ ht.ne'
  have hLc : IsCompact (L : Set S) := isCompact_closedBall _ _
  have hL'o : IsOpen (L' : Set S) := he.isOpen_annihilator hLc
  have hL'c : IsCompact (L' : Set S) := he.isCompact_annihilator_compactOpen L hLo hLc
  let Df := (bicharacterFourierSB ρ.measure he).dualMap Dexp
  have hPair (k : Sˣ) (x y : S) : pairingCharacter ψ B (conjugationHomeomorph k x)
      (conjugationHomeomorph k y) = pairingCharacter ψ B x y :=
    congrArg (fun z : F => ψ.complex z) (hB.conj_invariant k x y)
  have hDf : IsSubgroupConjugationInvariant Γ Df :=
    subgroupFourierConjugation ρ.measure he Γ Dexp
      (fun u _ => pairingHaarPreservation B ρ.measure hB u) (fun u _ => hPair u) hDInv
  have hLf : ∃ b > 0, ∀ x : S, b < ‖x‖ → x ∉ V →
      Df (latticeCosetTest L' hL'o hL'c x) = 0 := by
    obtain ⟨b, hb, hBnd⟩ := hVan t ht ht₁ ((min_le_right _ _).trans (min_le_right _ _)) htU
    refine ⟨b, hb, fun x hx hxV => hBnd x hx ?_⟩
    rintro ⟨a, ha, hax⟩
    exact hxV ((smul_mem_characteristicCone_iff δ ha x).mp hax)
  obtain ⟨M, hMo, hMc, _, ω, Dsmall, hω, hDsmall, hEq⟩ := hCut L' hL'o hL'c Df hDf hLf
  let J := he.annihilator (M : Set S)
  have hJo : IsOpen (J : Set S) := he.isOpen_annihilator hMc
  have hJM : he.annihilator (J : Set S) = M := compactOpenDoubleAnnihilator he M ρ.measure hMo hMc
  obtain ⟨θ, hθ, hDens⟩ := exists_density_on_subgroup_of_subgroupFourierAgreement hHC Γ hΓo hΓi
    hΓc ψ hB ρ J hω Dexp Dsmall hDsmall (by
      intro g hg
      have hgM : g ∈ latticeInvariantTests M := by
        change ∀ a ∈ M, ∀ x, g (x + a) = g x
        simpa only [hJM] using hg
      change Df g = Dsmall g
      exact congrArg (fun f : Module.Dual ℂ (latticeInvariantTests M) => f ⟨g, hgM⟩) hEq.symm)
  obtain ⟨r₁, hr₁, hrB⟩ := Metric.mem_nhds_iff.mp ((hJo.inter hUo).mem_nhds ⟨J.zero_mem, hU₀⟩)
  obtain ⟨rE, hrE, hEcong⟩ := exponentialCongruenceHaar (F := F) (A := S)
  obtain ⟨εK, hεK, hKcong⟩ := exists_normUnitCongruence_subset_subgroup K hK
  let q := min (r₁ / 2) (min (1 / 2 : ℝ) (min r₀ (min rE εK)))
  have hq : 0 < q :=
    lt_min (half_pos hr₁) (lt_min (by norm_num) (lt_min hr₀ (lt_min hrE hεK)))
  have hq₁ : q < 1 := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by norm_num)
  have hqB : closedBall (0 : S) q ⊆ (J : Set S) ∩ adjointConjugationDomain α :=
    (closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hr₁))).trans hrB
  have hqU : closedBall (0 : S) q ⊆ adjointConjugationDomain α := hqB.trans inter_subset_right
  have hqJ : closedBall (0 : S) q ⊆ (J : Set S) := hqB.trans inter_subset_left
  have hqr : q ≤ min r₀ (min rE εK) := (min_le_right _ _).trans (min_le_right _ _)
  have hqr₀ : q ≤ r₀ := hqr.trans (min_le_left _ _)
  have hqE : q ≤ rE := hqr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hqεK : q ≤ εK := hqr.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨Ξ, hΞ, hHaar⟩ := hEcong q hq hq₁ hqE
  have hqK := hKcong q hq hq₁ hqεK
  let Kq := normUnitCongruence (R := S) hq.le hq₁
  let : CompactSpace Kq := isCompact_iff_compactSpace.mp (isCompact_normUnitCongruence hq.le hq₁)
  let j : Kq → S :=
    (Subtype.val : subgroupConjugationDomain α K → S) ∘ subgroupNormSlice α K hq hq₁ hqK hqU
  have hj : IsOpenEmbedding j :=
    (isOpen_subgroupConjugationDomain α K hK).isOpenEmbedding_subtypeVal.comp
      (isOpenEmbedding_subgroupNormSlice α K hq hq₁ hqK hqU hK)
  have hMeasure : MeasurePreserving Ξ (ρ.measure.comap (Subtype.val : closedBall (0 : S) q → S))
      (ρ.measure.comap j) := (hHaar ρ.measure).2
  have hBo : IsOpen (closedBall (0 : S) q) := IsUltrametricDist.isOpen_closedBall _ hq.ne'
  have hCompare := hChart₀ q hq hq₁ hqr₀ hqK hqU Ξ hΞ
  obtain ⟨η, hη, hηEq⟩ := exponentialDensityTransfer hBo Ξ hj ρ.measure Dexp T₀ hMeasure hCompare
    ⟨θ, hθ, fun f hf => hDens f (hf.trans hqJ)⟩
  have hj₀ : (0 : S) ∈ range j := by
    refine ⟨(1 : Kq), ?_⟩
    change (1 : S) - 1 = 0
    exact sub_self _
  exact ⟨range j, hj.isOpen_range, hj₀, η, hη.locallyIntegrable.locallyIntegrableOn _, hηEq⟩

end Density

end Langlands.BaseChange
