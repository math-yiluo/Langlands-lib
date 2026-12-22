import Langlands.Stabilization.Local.WeilExtension
import Langlands.Global.HeckeNormPower

/-! # Unramified local Weil classes and powers of the idelic norm -/

noncomputable section
namespace Langlands.Stabilization.Local.NormPowerExtension

open Langlands.Global Global.AdelicFunctoriality Global.CompletionPadic
open ClassFieldTheory.Global WeilLocalization WeilAbelianization

universe u v w t

/-- A tuple of complex powers of the global norm. -/
def powers (E : Type u) [Field E] [NumberField E] {I : Type t} (s : I → ℂ) :
    IdeleClasses E →ₜ* (I → ℂˣ) where
  toFun a i := HeckeCharacter.normPower E (s i) a
  map_one' := funext fun i => map_one (HeckeCharacter.normPower E (s i))
  map_mul' a b := funext fun i => map_mul (HeckeCharacter.normPower E (s i)) a b
  continuous_toFun := continuous_pi fun i => (HeckeCharacter.normPower E (s i)).continuous

/-- At a finite place of full degree, local splitting characters unramified
in fixed torus coordinates are exactly those extended by global norm powers. -/
def Statement : Prop :=
  ∀ {c : FundamentalClass.ClassFamily.{u}} {F : Type u} [Field F] [NumberField F]
    {Ω : Type u} [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] {h : FundamentalClass.Restriction c}
    (S : WeilMapSystem c F Ω h) (E : FiniteGaloisIntermediateField F Ω)
    (p : FinitePlace F), Subsingleton (FinitePlacesAbove E p) →
    ∀ j : Weil.Local.localWeilGroup (padicField p) →ₜ* S.WeilGroup, S.IsLocalWeilMap p j →
    ∀ (v : FinitePlacesAbove E p)
      (e : LocalFactor.RankOne.ReciprocityCandidate (towerPadicField p v.val))
      (r : RelativeWeilGroup c F E),
      RelativeWeilGroup.IsLocalRelativeWeilMap p v.val e (S.conjLevelMap E r j) →
    ∀ {A : Type v} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
      {B : Type w} [CommGroup B] (D : Terms (E ≃ₐ[F] E) A B)
      (x : H10 D ((projection S E).comp j.toMonoidHom))
      {I : Type t} (φ : (I → ℂˣ) →ₜ* A)
      (_ : ∀ g a, D.first g (φ a) = φ a) (_ : ∀ a, D.d (φ a) = 1),
      (∃ η : I → ((FiniteCompletion E v.val)ˣ →ₜ* ℂˣ),
        (∀ i a, a ∈ (Submonoid.ofClass (v.val.adicCompletionIntegers E)).units → η i a = 1) ∧
        ∀ y (k : ((projection S E).comp j.toMonoidHom).ker),
          RelativeWeilGroup.completionWeilMap p v.val y = k.val →
          character x k = φ (fun i =>
            η i (LocalFactor.RankOne.reciprocityUnits (towerPadicField p v.val) e y)⁻¹)) ↔
      ∃ s : I → ℂ,
        (∀ (w : FinitePlace E) a, a ∈ (Submonoid.ofClass (w.adicCompletionIntegers E)).units →
          φ (powers E s (finiteClassInclusion E w a)) = 1) ∧
        ∃! z : H10 D (projection S E),
          localize j z = x ∧ character z = (φ.comp (powers E s)).comp (toClasses S E)

end Langlands.Stabilization.Local.NormPowerExtension
