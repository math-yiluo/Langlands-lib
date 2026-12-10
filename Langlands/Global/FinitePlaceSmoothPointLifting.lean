import Langlands.Global.NumberFieldPlaceIntegralTensor
import Langlands.AlgebraicGeometry.UnramifiedFunctor.MurreCompleteEtaleCover
import Langlands.CommutativeAlgebra.EtaleDvrExtensions
import Langlands.Global.CompletionIntegersSmoothPointLifting
import Langlands.Global.CompletionResidueAdic
import Mathlib.FieldTheory.Finite.Basic
import WeilConjectures.RingTheory.FiniteLocalHenselian

/-! # Smooth point lifting over the completion at a finite place -/

noncomputable section

open CategoryTheory AlgebraicGeometry IsDedekindDomain IsLocalRing NumberField
open scoped Valued WithZero

namespace Langlands.Global.FinitePlaceLifting

universe u

variable {F : Type u} [Field F] [NumberField F] (v : FinitePlace F)

local notation "O" => v.valuationSubringAtPrime F
local notation "Oc" => v.adicCompletionIntegers F
local notation "k" => ResidueField O
local notation "kR" => ResidueField Oc

/-- The place localization embeds in the completed valuation ring. -/
abbrev completionMap : O →+* Oc :=
  NumberFieldPlaceIntegralTensor.completionMap F v

instance : IsLocalHom (completionMap v) := by
  constructor
  intro x hx
  by_contra hn
  have ho : v.valuation F (x : F) < 1 := by
    have h (S : ValuationSubring F) (e : S = (v.valuation F).valuationSubring)
        (y : S) : y ∈ maximalIdeal S ↔ v.valuation F (y : F) < 1 := by
      subst S
      exact Valuation.mem_maximalIdeal_iff F (v.valuation F)
    exact (h O (v.valuationSubringAtPrime_eq_valuationSubring) x).mp hn
  have hmem : completionMap v x ∈ maximalIdeal Oc := by
    apply (Valuation.mem_maximalIdeal_iff (v.adicCompletion F) Valued.v).mpr
    change Valued.v (NumberField.FinitePlace.embedding v (x : F)) < 1
    rw [NumberField.FinitePlace.embedding_apply, HeightOneSpectrum.adicCompletion.valued_coe]
    exact ho
  exact hmem hx

/-- The natural map on residue fields of the place localization and completed integers. -/
def completionResidueEquiv : k ≃+* kR :=
  RingEquiv.ofBijective (ResidueField.map (completionMap v)) ⟨
    (ResidueField.map (completionMap v)).injective, by
      intro y
      obtain ⟨a, rfl⟩ := (CompletionResidue.adicResidueEquiv F v).surjective y
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
      refine ⟨residue O (algebraMap (𝓞 F) O x), ?_⟩
      rw [ResidueField.map_residue, CompletionResidue.adicResidueEquiv_mk]
      rfl⟩

@[simp]
theorem completionResidueEquiv_residue (x : O) :
    completionResidueEquiv v (residue O x) = residue Oc (completionMap v x) :=
  ResidueField.map_residue (completionMap v) x

/-- The field point over the place residue field, viewed over the completed integers. -/
def completedResidueMap (K : Type u) [Field K] [Algebra k K] : Oc →+* K :=
  (algebraMap k K).comp ((completionResidueEquiv v).symm.toRingHom.comp (residue Oc))

@[simp]
theorem completedResidueMap_comp (K : Type u) [Field K] [Algebra k K] :
    (completedResidueMap v K).comp (completionMap v) =
      (algebraMap k K).comp (residue O) := by
  ext x
  change algebraMap k K ((completionResidueEquiv v).symm (residue Oc (completionMap v x))) =
    algebraMap k K (residue O x)
  rw [← completionResidueEquiv_residue, RingEquiv.symm_apply_apply]

/-- A point of a smooth model over a finite extension of the residue field lifts
over a Henselian DVR finite étale over the completed integers. -/
theorem exists_unramified_smooth_lift {X : Scheme.{u}}
    (f : X ⟶ Spec (.of O)) [Smooth f]
    {K : Type u} [Field K] [Finite K] [Algebra k K] (x : Spec (.of K) ⟶ X)
    (hx : x ≫ f = Spec.map (CommRingCat.ofHom ((algebraMap k K).comp (residue O)))) :
    ∃ (B : Type u) (_ : CommRing B) (_ : IsDomain B) (_ : IsDiscreteValuationRing B)
      (_ : HenselianLocalRing B) (_ : Algebra Oc B),
      Module.Finite Oc B ∧ Algebra.Etale Oc B ∧
      ∃ (π : B →+* K) (_ : Function.Surjective π) (a : Spec (.of B) ⟶ X),
        π.comp (algebraMap Oc B) = completedResidueMap v K ∧
        a ≫ f = Spec.algebraMap Oc B ≫ Spec.map (CommRingCat.ofHom (completionMap v)) ∧
        Spec.map (CommRingCat.ofHom π) ≫ a = x := by
  let e : kR →+* K := (algebraMap k K).comp (completionResidueEquiv v).symm.toRingHom
  let : Algebra kR K := e.toAlgebra
  let : Algebra Oc K := (completedResidueMap v K).toAlgebra
  let : IsScalarTower Oc kR K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : HenselianLocalRing Oc := adicCompletionIntegers_henselian (𝓞 F) F v
  have : Module.Finite kR K := Module.Finite.of_finite
  have : Module.Finite Oc K := Module.Finite.trans kR K
  have : Algebra.FormallyUnramified kR K :=
    Algebra.FormallyUnramified.of_isSeparable kR K
  have : Algebra.FormallyUnramified Oc K := Algebra.FormallyUnramified.comp Oc kR K
  have : IsLocalHom (algebraMap kR K) := ⟨fun a ha =>
    isUnit_iff_ne_zero.mpr fun h => ha.ne_zero (by simp [h])⟩
  have : IsLocalHom (algebraMap Oc kR) := inferInstanceAs (IsLocalHom (residue Oc))
  have : IsLocalHom (algebraMap Oc K) := by
    rw [IsScalarTower.algebraMap_eq Oc kR K]
    infer_instance
  obtain ⟨B, _, _, hlocal, hfinite, hetale, π, hπ⟩ :=
    Langlands.AlgebraicGeometry.UnramifiedFunctor.CompleteLocal.exists_etaleCover
      (R := Oc) (B := K)
  let : IsLocalRing B := hlocal
  let : Module.Finite Oc B := hfinite
  let : Algebra.Etale Oc B := hetale
  have hcomp : π.toRingHom.comp (algebraMap Oc B) = completedResidueMap v K :=
    RingHom.ext π.commutes
  have : IsLocalHom (π.toRingHom.comp (algebraMap Oc B)) := by
    rw [hcomp]
    exact ‹IsLocalHom (algebraMap Oc K)›
  have : IsLocalHom (algebraMap Oc B) := isLocalHom_of_comp _ π.toRingHom
  have : IsDomain B := CommutativeAlgebra.EtaleDvrExtensions.isDomain Oc B
  have : IsDiscreteValuationRing B :=
    CommutativeAlgebra.EtaleDvrExtensions.isDiscreteValuationRing Oc B
  have : HenselianLocalRing B := HenselianLocalRing.finite_local_henselian Oc B
  let p : Spec (.of B) ⟶ Spec (.of O) :=
    Spec.algebraMap Oc B ≫ Spec.map (CommRingCat.ofHom (completionMap v))
  let : Algebra B K := π.toRingHom.toAlgebra
  have hp : x ≫ f = Spec.algebraMap B K ≫ p := by
    rw [hx]
    change _ = Spec.map (CommRingCat.ofHom π.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap Oc B)) ≫ Spec.map (CommRingCat.ofHom (completionMap v))
    rw [← Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp, hcomp, completedResidueMap_comp]
  obtain ⟨a, ha, hax⟩ :=
    Langlands.AlgebraicGeometry.PointTopology.exists_smooth_lift_of_residue_point hπ f p x hp
  exact ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    hfinite, hetale, π.toRingHom, hπ, a, hcomp, ha, hax⟩

end Langlands.Global.FinitePlaceLifting
