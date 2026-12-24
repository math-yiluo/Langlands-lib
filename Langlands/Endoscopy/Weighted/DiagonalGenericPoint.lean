import Langlands.Endoscopy.Weighted.DiagonalDecomposition
import Langlands.Endoscopy.Weighted.DiagonalApproximation

/-! # Generic invariant points and their marked expansions -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Ngo InvariantCoordinates MvPolynomial

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

universe u
variable {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K] [Finite K]
    {n : ℕ} [NeZero n] {ι U V : Type*} [AddCommGroup U] [AddCommGroup V]
    {R : RootDatum ι U V} [Module.Free ℤ U] [Module.Finite ℤ U]

local notation "I" => Fin (Module.finrank ℤ U)

namespace DiagonalPencil
variable (P : DiagonalPencil k K n) (s : Bool)

/-- Component of a pair of functions in the chosen trivialization. -/
def sectionComponent : (s : Bool) → P.Pair →ₗ[k] P.rationalPatch s
  | true => LinearMap.fst _ _ _
  | false => LinearMap.snd _ _ _

omit [NeZero n] in
theorem sectionComponent_deck (ξ : rootsOfUnity n K) (z : P.Pair) :
    P.sectionComponent s (P.onPair ξ z) = P.rationalDeck s ξ (P.sectionComponent s z) := by
  cases s <;> rfl

variable (L : Type*) [Field L] [Algebra k L] [Algebra (P.rationalPatch s) L]

/-- Invariant point given by a tuple of generator sections in a single chart. -/
def genericPoint (T : ToralGenerators k R) (x : I → P.Pair) : toralInvariants k R →ₐ[k] L :=
  point T fun i => algebraMap (P.rationalPatch s) L (P.sectionComponent s (x i))

omit [NeZero n] in
theorem genericPoint_generator (T : ToralGenerators k R) (x : I → P.Pair) (i : I) :
    P.genericPoint s L T x (T.equiv (X i)) =
      algebraMap (P.rationalPatch s) L (P.sectionComponent s (x i)) :=
  point_generator T _ i

variable (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Algebra (P.deckFixed s) F] [Algebra (P.rationalPatch s) E]
    [IsFractionRing (P.deckFixed s) F] [IsFractionRing (P.rationalPatch s) E]
    [IsScalarTower (P.deckFixed s) F E] [Algebra F L] [Algebra E L] [IsScalarTower F E L]
    [IsScalarTower (P.rationalPatch s) E L] [IsScalarTower k (P.rationalPatch s) L]
    [Algebra k F] [IsScalarTower k F L]

theorem genericPoint_equivariant {T : ToralGenerators k R} {δ : rootsOfUnity n K →* R.Aut}
    (ha : LinearAction T δ) {x : I → P.Pair} (hx : Compatible T δ P.onPair x)
    (σ : Gal(L/F)) :
    (σ.restrictScalars k).toAlgHom.comp (P.genericPoint s L T x) =
      (P.genericPoint s L T x).comp (invariantTransport k R (δ (P.deckProj s F E L σ))) := by
  apply point_ext T
  intro i
  rw [AlgHom.comp_apply, AlgHom.comp_apply, P.genericPoint_generator]
  change σ (algebraMap (P.rationalPatch s) L _) =
    aeval (fun j => algebraMap (P.rationalPatch s) L (P.sectionComponent s (x j)))
      (action T δ (P.deckProj s F E L σ) (X i))
  rw [P.deckProj_on_chart s F E L, ← P.sectionComponent_deck, hx, ha.evaluate]
  let j : P.Pair →ₗ[k] L :=
    (IsScalarTower.toAlgHom k (P.rationalPatch s) L).toLinearMap.comp (P.sectionComponent s)
  exact (map_sum j _ _).trans (Finset.sum_congr rfl fun _ _ => map_smul j _ _)

end DiagonalPencil

namespace DiagonalTwist
variable {D : Type u} [Field D] [ValuativeRel D] [TopologicalSpace D]
    [IsNonarchimedeanLocalField D] {Γ : Type*} [Group Γ] [Finite Γ]
    {π : UnramifiedQuotient D Γ} [Algebra k (SeparableClosure D)]
    (W : DiagonalTwist π k K n) (s : Bool) (F E L : Type*) [Field F] [Field E] [Field L]
    [Algebra (W.P.rationalPatch s) E] [IsFractionRing (W.P.rationalPatch s) E]
    [Algebra F E] [Algebra F L] [Algebra E L] [IsScalarTower F E L] [IsGalois F L]
    [Algebra (W.P.rationalPatch s) L] [IsScalarTower (W.P.rationalPatch s) E L]

local notation "Ω" => SeparableClosure D

theorem localExtension_chart (a : W.P.rationalPatch s) :
    W.localExtension s F E L (algebraMap (W.P.rationalPatch s) L a) = W.localChart s a := by
  rw [IsScalarTower.algebraMap_apply (W.P.rationalPatch s) E L, W.localExtension_apply,
    W.localCover_apply]

variable [Algebra k L] [IsScalarTower k (W.P.rationalPatch s) L]

/-- The chosen extension to the local separable closure as a map over the constants. -/
def localExtensionAlg : L →ₐ[k] Ω where
  __ := W.localExtension s F E L
  commutes' c := by
    change W.localExtension s F E L (algebraMap k L c) = _
    rw [IsScalarTower.algebraMap_apply k (W.P.rationalPatch s) L, W.localExtension_chart,
      AlgHom.commutes]

theorem localExtension_genericPoint (T : ToralGenerators k R) (x : I → W.P.Pair) :
    (W.localExtensionAlg s F E L).comp (W.P.genericPoint s L T x) =
      point T (fun i => W.localChart s (W.P.sectionComponent s (x i))) := by
  apply point_ext T
  intro i
  rw [AlgHom.comp_apply, W.P.genericPoint_generator, point_generator]
  exact W.localExtension_chart s F E L _

theorem localExtension_localPoint [Algebra (W.P.rationalPatch true) E]
    [IsFractionRing (W.P.rationalPatch true) E] [Algebra (W.P.rationalPatch true) L]
    [IsScalarTower (W.P.rationalPatch true) E L] [IsScalarTower k (W.P.rationalPatch true) L]
    (T : ToralGenerators k R) (x : I → W.P.Pair) :
    (W.localExtensionAlg true F E L).comp (W.P.genericPoint true L T x) =
      W.P.localPoint W.E T x :=
  W.localExtension_genericPoint true F E L T x

end DiagonalTwist
end Langlands.Endoscopy.Weighted
