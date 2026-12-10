import Langlands.Representation.NormalizedIntertwining.SpehDiscretePairResidueSegments
import Langlands.Representation.NormalizedIntertwining.RefinedLocalImage
import Langlands.Representation.NormalizedIntertwining.NormalizedTransport
import Langlands.Representation.Parabolic.ThreeBlockRegroupingAssembly

/-!
# Induction of a factorization in the first factor

For a normalized product with two blocks, a map in the first factor induces
alongside the identity of the second factor. A map annihilated by a subsequent
intertwiner factors after induction through the product of its kernel and the
second factor. Any equivalent smooth model can be used for that kernel.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)
    {m q N : ℕ} (hm : 0 < m) (hq : 0 < q) (hN : m + q = N)

local notation "𝒯" => F.canonicalTopologicalData
private local instance : TopologicalSpace F.Carrier := (𝒯).topology
local notation "D" => spehDiscreteResidueBoundaryShape m q hm hq hN
local notation "Pair" => Parabolic.pairSmoothFamily 𝒯

variable {A A' A'' : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear m F.Carrier)}

private def firstFactorBlockMap (f : A.representation.IntertwiningMap A'.representation)
    (C : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear q F.Carrier)) :
    ∀ i : Fin 2, (Pair A C i).representation.IntertwiningMap (Pair A' C i).representation :=
  Fin.cases (motive := fun i =>
    (Pair A C i).representation.IntertwiningMap (Pair A' C i).representation) f
    (Fin.cases (motive := fun i : Fin 1 =>
      (Pair A C i.succ).representation.IntertwiningMap (Pair A' C i.succ).representation)
      (Representation.IntertwiningMap.id C.representation) (fun i => Fin.elim0 i))

/-- The normalized product map from the first factor and the identity of the second. -/
def inducedFirstFactorMap (f : A.representation.IntertwiningMap A'.representation)
    (C : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear q F.Carrier)) :
    InducedMap 𝒯 D (Pair A C) 0 (B' := D) (Pair A' C) 0 :=
  inducedBlockMap (T := 𝒯) (B := D) (π := Pair A C) (π' := Pair A' C)
    (firstFactorBlockMap F f C) 0

private theorem firstFactorBlockMap_comp (f : A.representation.IntertwiningMap A'.representation)
    (g : A'.representation.IntertwiningMap A''.representation)
    (C : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear q F.Carrier)) :
    firstFactorBlockMap F (g.comp f) C =
      fun i => (firstFactorBlockMap F g C i).comp (firstFactorBlockMap F f C i) := by
  funext i
  fin_cases i <;> rfl

set_option maxHeartbeats 1800000 in
/-- Induction with the identity of the second factor respects composition. -/
theorem inducedFirstFactorMap_comp (f : A.representation.IntertwiningMap A'.representation)
    (g : A'.representation.IntertwiningMap A''.representation)
    (C : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear q F.Carrier)) :
    inducedFirstFactorMap F hm hq hN (g.comp f) C =
      (inducedFirstFactorMap F hm hq hN g C).comp (inducedFirstFactorMap F hm hq hN f C) := by
  ext x
  change inducedBlockMap (T := 𝒯) (B := D) (π := Pair A C) (π' := Pair A'' C)
      (firstFactorBlockMap F (g.comp f) C) 0 x = _
  rw [firstFactorBlockMap_comp]
  exact inducedBlockMap_comp 𝒯 (B := D) (π₁ := Pair A C) (π₂ := Pair A' C) (π₃ := Pair A'' C)
    (firstFactorBlockMap F f C) (firstFactorBlockMap F g C) 0 x

set_option maxHeartbeats 1800000 in
/-- If `g` annihilates the image of `f`, the induced map factors through the product
of a smooth model for `ker g` and the fixed second factor. -/
theorem inducedFirstFactorMap_factors {E : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear m F.Carrier)}
    (f : A.representation.IntertwiningMap A'.representation)
    (g : A'.representation.IntertwiningMap A''.representation) (h : g.comp f = 0)
    (e : g.ker.toRepresentation.Equiv E.representation)
    (C : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear q F.Carrier)) :
    ∃ (d : InducedMap 𝒯 D (Pair A C) 0 (B' := D) (Pair E C) 0)
      (j : InducedMap 𝒯 D (Pair E C) 0 (B' := D) (Pair A' C) 0),
      inducedFirstFactorMap F hm hq hN f C = j.comp d := by
  let r : A.representation.IntertwiningMap g.ker.toRepresentation :=
    { toLinearMap := f.toLinearMap.codRestrict g.ker.toSubmodule fun x => by
        change g (f x) = 0
        exact congrArg (fun k => k x) h
      isIntertwining' := fun b => LinearMap.ext fun x =>
        Subtype.ext (Representation.IntertwiningMap.isIntertwining _ _ f b x) }
  let d := e.toIntertwiningMap.comp r
  let j := (subrepresentationSubtype g.ker).comp e.symm.toIntertwiningMap
  have hjd : j.comp d = f := by
    ext x
    exact congrArg Subtype.val (e.symm_apply_apply (r x))
  refine ⟨inducedFirstFactorMap F hm hq hN d C, inducedFirstFactorMap F hm hq hN j C, ?_⟩
  rw [← inducedFirstFactorMap_comp, hjd]

end Langlands.NormalizedIntertwining
