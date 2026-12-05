import Langlands.Algebra.LieEnvelopingEquiv
import Langlands.Representation.Archimedean.SpecialUnitaryRegularCohomologyStatement
import Langlands.Shimura.PEL.HarrisDiscreteSeriesFinitenessReduction
import Langlands.Shimura.Unitary.HarrisStabilizerExponential

/-! # Reduction of Harris finiteness to the matrix pair

Transport actual pair modules to the matrix chart, including their scalar action
of the enveloping centre. A finite cover by matrix Lie representations then
gives actual pair representatives by choosing a module at each occupied index.
-/

noncomputable section

open NumberField Algebra Langlands.Archimedean
open scoped Classical TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura

universe u v w h

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A finite cover, up to complex Lie algebra isomorphism of representations, of the
irreducible admissible modules of the Harris matrix pair at a fixed infinitesimal
character. The covered modules have both actions and satisfy the matrix pair
conditions. -/
def HarrisMatrixLieFiniteCover (n : ℕ) (I : Type u) (d : I) : Prop :=
  ∀ κ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (HarrisLieAlgebra n I)) → ℂ,
    ∃ (m : ℕ) (V : Fin m → Type h) (_ : ∀ i, AddCommGroup (V i)) (_ : ∀ i, Module ℂ (V i))
      (πV : ∀ i, HarrisLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ (V i)),
      ∀ (M : Type h) [AddCommGroup M] [Module ℂ M]
        (ρM : Representation ℂ (harrisKInfinity n I d) M)
        (πM : HarrisLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ M),
        (harrisPair n I d).IsGKModule ρM πM → IsIrreducibleLieRepresentation πM →
        IsAdmissibleGKModule ρM →
        (∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (HarrisLieAlgebra n I)),
          UniversalEnvelopingAlgebra.lift ℂ πM z = κ z • 1) →
        ∃ (i : Fin m) (e : M ≃ₗ[ℂ] V i), ∀ X x, e (πM X x) = πV i X (e x)

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "K" => D.archimedeanCentralizer C
local notation "𝔤" => D.complexLieAlgebra
local notation "eK" => D.archimedeanCentralizerChartEquiv C
local notation "e𝔤" => D.complexLieChartEquiv C

private def realMatrixChartHomeomorph :
    D.rationalInvolution.Points ℝ ≃ₜ* HarrisRealGroup n I d := by
  letI : Fintype I := Fintype.ofFinite I
  letI : TopologicalSpace (ℝ ⊗[ℚ] A) := moduleTopology ℝ (ℝ ⊗[ℚ] A)
  letI : ContinuousAdd (ℝ ⊗[ℚ] A) := IsModuleTopology.toContinuousAdd ℝ _
  letI : IsModuleTopology ℝ (I → Matrix (Fin n) (Fin n) ℂ) :=
    isModuleTopologyOfFiniteDimensional
  let e := D.realMatrixEquiv C
  have hf : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  have hb : Continuous e.symm := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
  refine ⟨C.realSimilitudesEquiv D.totallyRealBasis, ?_, ?_⟩
  · apply Continuous.subtype_mk
    exact ((hf.units_map e.toMonoidHom).comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)
  · apply Continuous.subtype_mk
    exact ((hb.units_map e.symm.toMonoidHom).comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)

section Transport

variable {M : Type h} [AddCommGroup M] [Module ℂ M]

private theorem chart_isGKModule {ρ : Representation ℂ K M} {π : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ M}
    (hM : (D.archimedeanPair C).IsGKModule ρ π) :
    (harrisPair n I d).IsGKModule (V := M)
      (ρ.comp (eK).symm.toMonoidHom) (π.comp (e𝔤).symm.toLieHom) := by
  obtain ⟨hfin, hcont, htan, hcov⟩ := hM
  refine ⟨fun x => ?_, fun x ℓ => ?_, fun γ X hγ x ℓ => ?_, fun k X x => ?_⟩
  · have hspan : FiniteVectors.orbitSpan (ρ.comp (eK).symm.toMonoidHom) x =
        FiniteVectors.orbitSpan ρ x := by
      unfold FiniteVectors.orbitSpan
      congr 1
      exact (eK).symm.surjective.range_comp (fun k => ρ k x)
    unfold FiniteVectors.IsFiniteVector
    rw [hspan]
    exact hfin x
  · exact (hcont x ℓ).comp (continuous_induced_rng.mpr
      ((realMatrixChartHomeomorph D C).symm.continuous.comp continuous_subtype_val))
  · exact htan _ _ (D.archimedeanPair_tangent_of_matrix_tangent C hγ) x ℓ
  · change ρ ((eK).symm k) (π ((e𝔤).symm X) x) =
      π ((e𝔤).symm ((harrisPair n I d).ad k X)) (ρ ((eK).symm k) x)
    rw [hcov]
    congr 2
    apply (e𝔤).injective
    change e𝔤 _ = e𝔤 _
    rw [LieEquiv.apply_symm_apply, D.complexLieChartEquiv_archimedeanAdjoint C,
      MulEquiv.apply_symm_apply, LieEquiv.apply_symm_apply]

private theorem chart_isAdmissible {ρ : Representation ℂ K M} (hM : IsAdmissibleGKModule ρ) :
    IsAdmissibleGKModule (V := M) (ρ.comp (eK).symm.toMonoidHom) := by
  intro r τ hτ
  have heq : gkIntertwiners (ρ.comp (eK).symm.toMonoidHom) r τ =
      gkIntertwiners ρ r (τ.comp (eK).toMonoidHom) := by
    ext T
    constructor
    · intro hT k x
      simpa using hT (eK k) x
    · intro hT k x
      simpa using hT ((eK).symm k) x
  rw [heq]
  exact hM r _ (hτ.comp (continuous_induced_rng.mpr
    ((realMatrixChartHomeomorph D C).continuous.comp continuous_subtype_val)))

private theorem chart_isIrreducibleLieRepresentation
    {ρ : Representation ℂ K M} {π : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ M}
    (hM : (D.archimedeanPair C).IsGKModule ρ π) (hirr : IsIrreducibleGKModule ρ π) :
    IsIrreducibleLieRepresentation (F := M) (π.comp (e𝔤).symm.toLieHom) := by
  refine ⟨hirr.1, fun W hW => ?_⟩
  have hLie : ∀ X, ∀ x ∈ W, π X x ∈ W := by
    intro X x hx
    simpa using hW (e𝔤 X) x hx
  exact hirr.2 W (HarishChandraPair.group_stable_of_lie_stable
    (D.archimedeanPair_hasTangentOneParameterSubgroups C) hM W hLie) hLie

open Langlands.Algebra.LieEnvelopingEquiv in
private theorem chart_lift (π : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ M)
    (z : UniversalEnvelopingAlgebra ℂ (HarrisLieAlgebra n I)) :
    UniversalEnvelopingAlgebra.lift ℂ (π.comp (e𝔤).symm.toLieHom) z =
      UniversalEnvelopingAlgebra.lift ℂ π (enveloping (e𝔤).symm z) := by
  have heq : UniversalEnvelopingAlgebra.lift ℂ (π.comp (e𝔤).symm.toLieHom) =
      (UniversalEnvelopingAlgebra.lift ℂ π).comp (enveloping (e𝔤).symm).toAlgHom := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro X
    change UniversalEnvelopingAlgebra.lift ℂ (π.comp (e𝔤).symm.toLieHom)
        (UniversalEnvelopingAlgebra.ι ℂ X) =
      UniversalEnvelopingAlgebra.lift ℂ π (enveloping (e𝔤).symm (UniversalEnvelopingAlgebra.ι ℂ X))
    rw [enveloping_generator, UniversalEnvelopingAlgebra.lift_ι_apply,
      UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  exact AlgHom.congr_fun heq z

end Transport

private structure PairModuleData (G L : Type*) [Group G] [LieRing L] [LieAlgebra ℂ L] where
  carrier : Type h
  addGroup : AddCommGroup carrier
  module : @Module ℂ carrier _ addGroup.toAddCommMonoid
  groupAction : letI := addGroup
    letI := module
    Representation ℂ G carrier
  lieAction : letI := addGroup
    letI := module
    L →ₗ⁅ℂ⁆ Module.End ℂ carrier

attribute [local instance] PairModuleData.addGroup PairModuleData.module

set_option maxHeartbeats 800000 in
open Langlands.Algebra.LieEnvelopingEquiv in
/-- A finite cover in the matrix chart suffices for finiteness of the actual Harris pair. -/
theorem KottwitzReal.harrisGKFiniteness_of_matrixLieFiniteCover
    (hcover : HarrisMatrixLieFiniteCover.{u,h} n I d) :
    HarrisGKFinitenessStatement.{u,v,w,h} D C := by
  classical
  intro κ
  let eZ := center (enveloping (e𝔤).symm)
  obtain ⟨m, V, hVadd, hVmod, πV, hV⟩ := hcover (κ ∘ eZ)
  let IsActual (P : PairModuleData K 𝔤) :=
    (D.archimedeanPair C).IsGKModule P.groupAction P.lieAction ∧
      IsIrreducibleGKModule P.groupAction P.lieAction ∧ IsAdmissibleGKModule P.groupAction
  let Matches (P : PairModuleData K 𝔤) (i : Fin m) :=
    ∃ e : P.carrier ≃ₗ[ℂ] V i, ∀ X x, e (P.lieAction X x) = πV i (e𝔤 X) (e x)
  let Occupied := {i : Fin m // ∃ P, IsActual P ∧ Matches P i}
  let : Fintype Occupied := Fintype.ofFinite Occupied
  let labels := (Fintype.equivFin Occupied).symm
  let representative (j : Fin (Fintype.card Occupied)) : PairModuleData K 𝔤 :=
    (labels j).property.choose
  have hrepresentative (j : Fin (Fintype.card Occupied)) :
      IsActual (representative j) ∧ Matches (representative j) (labels j).val :=
    (labels j).property.choose_spec
  refine ⟨_, fun j => (representative j).carrier, fun j => (representative j).addGroup,
    fun j => (representative j).module, fun j => (representative j).groupAction,
    fun j => (representative j).lieAction, fun j => (hrepresentative j).1, ?_⟩
  intro M hMadd hMmod ρ π hGK hirr hadm hκ
  have hκChart (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (HarrisLieAlgebra n I))) :
      UniversalEnvelopingAlgebra.lift ℂ (π.comp (e𝔤).symm.toLieHom) z = (κ ∘ eZ) z • 1 := by
    rw [chart_lift D C]
    exact hκ (eZ z)
  obtain ⟨i, e, he⟩ := hV M (ρ.comp (eK).symm.toMonoidHom) (π.comp (e𝔤).symm.toLieHom)
    (chart_isGKModule D C hGK) (chart_isIrreducibleLieRepresentation D C hGK hirr)
    (chart_isAdmissible D C hadm) hκChart
  have he' (X : 𝔤) (x : M) : e (π X x) = πV i (e𝔤 X) (e x) := by
    simpa using he (e𝔤 X) x
  let P : PairModuleData K 𝔤 := ⟨M, hMadd, hMmod, ρ, π⟩
  let i' : Occupied := ⟨i, ⟨P, ⟨hGK, hirr, hadm⟩, e, he'⟩⟩
  let j := labels.symm i'
  have hj : labels j = i' := labels.apply_symm_apply i'
  obtain ⟨f, hf⟩ : Matches (representative j) i := by
    have h := (hrepresentative j).2
    rwa [hj] at h
  let ef := e.trans f.symm
  have hLie (X : 𝔤) (x : M) : ef (π X x) = (representative j).lieAction X (ef x) := by
    apply f.injective
    rw [hf]
    simpa [ef] using he' X x
  exact ⟨j, ef, HarishChandraPair.intertwines_group_of_lie
    (D.archimedeanPair_hasTangentOneParameterSubgroups C)
    hGK (hrepresentative j).1.1 ef.toLinearMap hLie, hLie⟩

end Langlands.Shimura
