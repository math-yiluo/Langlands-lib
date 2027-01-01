import Langlands.Ngo.PrincipalBorel
import Langlands.GroupScheme.Lie.ElementCentralizerRepresentability
import Langlands.GroupScheme.Lie.FieldAlgebraLie
import Mathlib.RingTheory.PowerSeries.Inverse

/-! # Divisibility on a flag lattice after clearing denominators -/

universe u
open AlgebraicGeometry Langlands.GroupScheme Langlands.GroupScheme.Lie
open scoped Matrix Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Ngo.Local

set_option maxHeartbeats 1800000 in
/-- Common Borel frame conditions on normalized generators give the
required order of divisibility throughout their power series span. -/
def DiscFlagDivisibilityStatement : Prop :=
  ∀ {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (p : SplitPinning G) {n : ℕ} (C : FiniteCoordinates G n) (S : Matrix (Fin n) (Fin n) k),
    Sᵀ = S →
    (∀ (R : Type u) [CommRing R] [Algebra k R],
      let B := S.map (algebraMap k R)
      (∀ g : AffinePoints G R,
        let M := ((adjointRepresentation C).affineMatrix (.of k R) g).val
        Mᵀ * B * M = B) ∧
      ∀ Z : lieKernel G R,
        let D := (adjointRepresentation C).tangentMatrix R Z
        Dᵀ * B = -(B * D)) →
    ∀ {K A E L : Type u} [Field K] [Algebra k K] [CommRing A] [Field E]
      [CommRing L] [Nontrivial L] [Algebra k A] [Algebra k E] [Algebra k L]
      (j : PowerSeries K →ₐ[k] A) (i : A →ₐ[k] E) (r : A →ₐ[k] L),
      Function.Injective i → j PowerSeries.X ≠ 0 →
      ∀ (Y : Additive (lieKernel G (PowerSeries K))) (a : AffinePoints G E)
        (T : Set (Fin n → PowerSeries K)) (h : ℕ),
        let t := (PowerSeries.X : PowerSeries K)
        let f := i.comp j
        let P := Dynamic.parabolic p.positiveGm
        let U := Dynamic.unipotent p.positiveGm
        let Z := lieKernelMapLinear G i (lieKernelMapLinear G j Y)
        lieKernelMapLinear G r (lieKernelMapLinear G j Y) ∈ P.lie L →
        adjoint G E a Z ∈ P.lie E →
        (∀ u ∈ T, ∃ x : Additive (lieKernel G E),
          f ∘ u = f t ^ h • C.equiv (.of k E) x ∧
          (∃ v : Additive (lieKernel G A), lieKernelMapLinear G r v ∈ P.lie L ∧
            adjoint G E a (x - lieKernelMapLinear G i v) ∈ P.lie E) ∧
          (∃ w : Additive (lieKernel G A), lieKernelMapLinear G r w ∈ U.lie L ∧
            ⁅Z, x⁆ = lieKernelMapLinear G i w)) →
        ∀ u ∈ Submodule.span (PowerSeries K) T, ∀ v ∈ Submodule.span (PowerSeries K) T,
          t ^ (2 * h + 1) ∣ u ⬝ᵥ (S.map (algebraMap k (PowerSeries K)) *ᵥ
            ((adjointRepresentation C).tangentMatrix (PowerSeries K) Y.toMul *ᵥ v))

end Langlands.Ngo.Local
