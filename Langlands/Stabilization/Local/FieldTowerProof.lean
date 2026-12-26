import Langlands.Stabilization.Local.FieldTower
import Langlands.Stabilization.Local.RealizeExtensionProof
import Langlands.Stabilization.Local.DecompositionBaseProof
import Langlands.ClassFieldTheory.Global.CompletionTower
import Langlands.Global.AdelicFunctoriality.LocalDegree

noncomputable section

open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Global.CompletionPadic
open Langlands.Weil.Local Langlands.ClassFieldTheory.Global
open scoped NumberField.LiesOver Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Stabilization.Local.FieldTower

private theorem closure {F B Ω : Type} [Field F] [Field B] [Field Ω] [Algebra F B]
    [Algebra F Ω] [Algebra B Ω] (_ : IsScalarTower F B Ω) [IsAlgClosure F Ω] :
    IsAlgClosure B Ω :=
  ⟨IsAlgClosure.isAlgClosed F, Algebra.IsAlgebraic.tower_top (K := F) B⟩

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1000000 in
theorem realize : Statement := by
  intro F Ω _ _ _ _ _ p E K
  let := (padicField p).algebra
  intro f S _ _ _
  let := extensionAlgebra (padicField p) K f
  have := extensionAlgebra_finiteDimensional (padicField p) K f
  let : Algebra (FiniteCompletion F p) S :=
    ((algebraMap K.Carrier S).comp f.toRingHom).toAlgebra
  have : IsScalarTower (FiniteCompletion F p) K.Carrier S :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional (FiniteCompletion F p) S := Module.Finite.trans K.Carrier S
  obtain ⟨M, hM, hι⟩ := RealizeExtension.realize p E S
  let := NumberField.of_module_finite F M
  obtain ⟨w⟩ := (inferInstance : Nonempty (FinitePlacesAbove M p))
  obtain ⟨ι⟩ := hι w
  let B := decompositionField p w.val
  obtain ⟨t, hwt, ⟨b⟩, ht⟩ := (DecompositionBase.restrict F M).1 p w
  let alg : Algebra B Ω := ((algebraMap M Ω).comp (algebraMap B M)).toAlgebra
  have tower : IsScalarTower F B Ω := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply F M Ω, IsScalarTower.algebraMap_apply F B M]
    rfl
  have clo : IsAlgClosure B Ω := closure tower
  let R : IntermediateField B Ω := M.toIntermediateField.toSubfield.toIntermediateField
    (fun x => (algebraMap B M x).property)
  let N : FiniteGaloisIntermediateField B Ω :=
    { toIntermediateField := R
      finiteDimensional := (inferInstance : FiniteDimensional B M)
      isGalois := (inferInstance : IsGalois B M) }
  refine ⟨B, inferInstance, inferInstance, inferInstance, alg, tower,
    clo, t, N, fun _ h => (FiniteGaloisIntermediateField.le_iff E M).mp hM h,
    ⟨w.val, hwt⟩, ht, residuePrime_eq p t.val, ?_⟩
  let := (towerPadicField p w.val).algebra
  let := (towerPadicField p t.val).algebra
  let c := RelativeWeilGroup.completionPadicAlgHom p t.val
  have hc : Function.Surjective c := by
    intro y
    refine ⟨b y, b.injective ?_⟩
    change b (algebraMap (FiniteCompletion F p) (FiniteCompletion B t.val) (b y)) = b y
    rw [b.commutes]
    rfl
  let g : K.Carrier →ₐ[Padic (residuePrime p)] (towerPadicField p w.val).Carrier :=
    { ι.toRingHom.comp (algebraMap K.Carrier S) with
      commutes' := by
        intro a
        change ι (algebraMap K.Carrier S (algebraMap (Padic (residuePrime p)) K.Carrier a)) = _
        rw [← f.commutes]
        change ι (algebraMap (FiniteCompletion F p) S _) = _
        rw [ι.commutes]
        exact (RelativeWeilGroup.completionPadicAlgHom p w.val).commutes a }
  refine ⟨AlgEquiv.ofBijective c ⟨c.injective, hc⟩, g, fun _ => rfl, ?_, ?_⟩
  · intro x
    exact (ι.commutes x).trans (IsScalarTower.algebraMap_apply
      (FiniteCompletion F p) (FiniteCompletion B t.val) (FiniteCompletion M w.val) x)
  · let := extensionAlgebra K (towerPadicField p w.val) g
    let j : S →ₐ[K.Carrier] (towerPadicField p w.val).Carrier :=
      { ι.toRingHom with commutes' := fun _ => rfl }
    exact ⟨j⟩

end Langlands.Stabilization.Local.FieldTower
