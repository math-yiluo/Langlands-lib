import Langlands.Covering.KazhdanPatterson.OrderOneParabolicFunctorsStatement
import Langlands.Covering.KazhdanPatterson.GenuineMetaplecticTensorProduct
import Langlands.AllFieldBZ.Representation.Induction.BlockFactors

/-! # The tensor and normalized products in degree one -/

namespace Langlands.KazhdanPatterson

open CategoryTheory GeneralLinear
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u v

/-- In degree one a witness of the metaplectic tensor product of irreducible
blocks transports to the ordinary external tensor product. Its normalized
induction transports to the ordinary ordered product. -/
def OrderOneProductComparison
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {r : ℕ} (B : BlockShape r) (hB : 0 < B.length)
    (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity 1 F))
    (H : Fˣ →* Fˣ →* rootsOfUnity 1 F) (c : ℤ)
    (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity 1 F)) : Prop :=
  let G := fun s : ℕ => (K s).pointwiseMul (determinantTwist H c)
  let κ := fun i : Fin B.length => K (B.size i)
  let F₀ := AllFieldBZ.LocalFieldPackage.ofField F
  let T : F₀.TopologicalData := LocalFieldData.ofInstances F
  let hn : ((1 : ℕ) : F) ≠ 0 := by simp
  let hA : ∀ a : rootsOfUnity 1 F, a ^ (1 : ℕ) = 1 := fun _ => Subsingleton.elim _ _
  ∀ (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) (G r)
      (MonoidHom.id (rootsOfUnity 1 F)) (B.leviEmbedding F))
    (π : ∀ i : Fin B.length,
      KPGenuineSmoothRep.{v, u} (G (B.size i)) (D (B.size i)).topology ε),
    (∀ i : Fin B.length, letI := (D (B.size i)).topology; (π i).obj.IsIrreducible) →
    ∀ (ω : Subgroup.center (G r).Extension →* ℂˣ)
      (τ : KPGenuineLeviSmoothRep.{v, u} (G r) (D r).topology ε B),
      IsGenuineMetaplecticTensorProduct B 1 (G r) hn (D r) ε κ H c m hA
        (fun i => D (B.size i)) hB π ω τ →
      let linear := fun i : Fin B.length =>
        (orderOneToLinear (G (B.size i)) (D (B.size i)) ε).obj (π i)
      Nonempty ((orderOneLeviToLinear (G r) (D r) B ε).obj τ ≅
        FiniteTensor.externalSmoothObject linear) ∧
      Nonempty ((orderOneToLinear (G r) (D r) ε).obj
          ((kpNormalizedInduction (G r) (D r) hn ε B).obj τ) ≅
        (T.normalizedProductInductionFunctor B).obj linear)

/-- The degree-one product comparisons over all nonarchimedean local fields. -/
def OrderOneProductStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r : ℕ) (B : BlockShape r) (hB : 0 < B.length)
    (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity 1 F))
    (H : Fˣ →* Fˣ →* rootsOfUnity 1 F) (c : ℤ)
    (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity 1 F)),
    OrderOneProductComparison.{u, v} B hB K H c D ε

end Langlands.KazhdanPatterson
