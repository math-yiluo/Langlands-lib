import Langlands.Representation.NormalizedIntertwining.BlockDiagonalStages
import Langlands.Representation.NormalizedIntertwining.SegmentInducedMaps

/-!
# Induced maps under identification of the outer factors
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear NormalizedIntertwining

universe uF uV uW uX

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
  {N : ℕ} (B : BlockShape N) {π π' : Blocks.{uF, uV} T B}
  {V : Fin B.length → Type uW} {W : Fin B.length → Type uX}
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
  {ρ : ∀ i, Representation ℂ (GeneralLinear (B.size i) F.Carrier) (V i)}
  {ρ' : ∀ i, Representation ℂ (GeneralLinear (B.size i) F.Carrier) (W i)}

/-- Identify the source and target representations of each inducing map
using the given equivalences of factors. -/
def inducingMapsUnderFactorEquiv
    (A : letI := T.topology; ∀ i, (π i).representation.IntertwiningMap (π' i).representation)
    (P : letI := T.topology; ∀ i, (π i).representation.Equiv (ρ i))
    (Q : letI := T.topology; ∀ i, (π' i).representation.Equiv (ρ' i)) :
    ∀ i, (ρ i).IntertwiningMap (ρ' i) :=
  fun i => (Q i).toIntertwiningMap.comp ((A i).comp (P i).symm.toIntertwiningMap)

set_option maxHeartbeats 1800000 in
/-- Remove the zero outer twists and identify the factors on both sides of
an induced map. The resulting section map is induced from the transported maps. -/
theorem inducedBlockMap_zero_factorEquiv
    (A : letI := T.topology; ∀ i, (π i).representation.IntertwiningMap (π' i).representation)
    (P : letI := T.topology; ∀ i, (π i).representation.Equiv (ρ i))
    (Q : letI := T.topology; ∀ i, (π' i).representation.Equiv (ρ' i))
    (f : induced T B π 0) :
    letI := T.topology
    T.normalizedProductInducedEquiv B Q
        (T.normalizedProductInducedEquiv B (zeroTwistEquiv T π') (inducedBlockMap A 0 f)) =
      T.normalizedProductInducedMap B (inducingMapsUnderFactorEquiv T B A P Q)
        (T.normalizedProductInducedEquiv B P (T.normalizedProductInducedEquiv B (zeroTwistEquiv T π) f)) := by
  let := T.topology
  let A₀ := fun i => twistIntertwining (T.determinantComplexPower (B.size i) (0 : ℂ)) (A i)
  let E := fun i => (zeroTwistEquiv T π i).toIntertwiningMap
  let E' := fun i => (zeroTwistEquiv T π' i).toIntertwiningMap
  have hzero (i : Fin B.length) : (E' i).comp (A₀ i) = (A i).comp (E i) := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    rfl
  have hzeroInd := (T.normalizedProductInducedMap_comp B A₀ E').symm.trans
    ((congrArg (fun a => T.normalizedProductInducedMap B a) (funext hzero)).trans
      (T.normalizedProductInducedMap_comp B E A))
  let C := inducingMapsUnderFactorEquiv T B A P Q
  have hfactor (i : Fin B.length) :
      (Q i).toIntertwiningMap.comp (A i) = (C i).comp (P i).toIntertwiningMap := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    change Q i (A i x) = Q i (A i ((P i).symm (P i x)))
    rw [Representation.Equiv.symm_apply_apply]
  have hfactorInd := (T.normalizedProductInducedMap_comp B A (fun i => (Q i).toIntertwiningMap)).symm.trans
    ((congrArg (fun a => T.normalizedProductInducedMap B a) (funext hfactor)).trans
      (T.normalizedProductInducedMap_comp B (fun i => (P i).toIntertwiningMap) C))
  exact (congrArg (T.normalizedProductInducedEquiv B Q) (DFunLike.congr_fun hzeroInd f)).trans
    (DFunLike.congr_fun hfactorInd (T.normalizedProductInducedEquiv B (zeroTwistEquiv T π) f))

end Langlands.Shahidi
