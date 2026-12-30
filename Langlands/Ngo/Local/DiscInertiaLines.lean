import Langlands.Ngo.Local.CameralArc
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Galois action and reduction of directions of toral lines -/

set_option autoImplicit false
noncomputable section
universe u v w z q i j

namespace Langlands.Ngo.Local

/-- Here `Inertia K` is the full absolute Galois group of `LaurentSeries K`.
It is inertia when `K` is algebraically closed. If this group fixes the
invariant values along a line through a free cameral point, its direction
is equivariant. Reduction identifying Galois conjugates bounds matrix rank
by the dimension of the fixed space. -/
def DiscInertiaLinesStatement : Prop :=
  ∀ {K : Type u} [Field K] [Infinite K] {ι : Type v} [Finite ι]
    {X : Type w} {Y : Type z} [AddCommGroup X] [AddCommGroup Y]
    [Module.Free ℤ X] [Module.Finite ℤ X] (P : RootDatum ι X Y)
    [Finite P.weylGroup] (x : toralAlgebra K X →ₐ[K] GeometricClosure K)
    (hx : HasFreeOrbit (LaurentSeries K) (toralAction K P) x)
    {R : Type q} [CommRing R] (e : R →+* GeometricClosure K) (s : R →+* K),
    (∀ (σ : Inertia K) (a b : R), σ (e a) = e b → s a = s b) →
    ∀ {J : Type j} [Fintype J] (d : J → X →ₗ[ℤ] R)
      (b : J → K → toralAlgebra K X →ₐ[K] GeometricClosure K),
      (∀ j t m, b j t (toralLinear K m) =
        x (toralLinear K m) + algebraMap K (GeometricClosure K) t * e (d j m)) →
      (∀ j t (σ : Inertia K) (f : toralInvariants K P), σ (b j t f.val) = b j t f.val) →
      let π := cameralMonodromy P x hx
      (∀ j (σ : Inertia K) m, σ (e (d j m)) = e (d j (π σ • m))) ∧
      (∀ j (w : P.weylGroup), w ∈ π.range → ∀ m, s (d j (w • m)) = s (d j m)) ∧
      ∀ {I : Type i} (A : Matrix I J K) (L : (X →ₗ[ℤ] K) →ₗ[K] (I → K)),
        (∀ j, A.col j = L (s.toAddMonoidHom.toIntLinearMap.comp (d j))) →
        A.rank + cameralConductor P x hx ≤ Module.finrank ℤ X

end Langlands.Ngo.Local
