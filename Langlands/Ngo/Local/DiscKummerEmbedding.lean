import Langlands.Ngo.Local.CameralArc
import Mathlib.RingTheory.PowerSeries.Expand

/-! # Kummer coordinates for a moving disc and a constant splitting field -/

universe u
open PowerSeries

namespace Langlands.Ngo.Local

/-- After a tame power substitution, embed both Laurent fields in the
geometric generic fibre. The image of the ramified series ring lies in the
integral closure and reduction agrees with extension of coefficients. -/
def DiscKummerEmbeddingStatement : Prop :=
  ∀ {k K L M R F E : Type u} [Field k] [Field K] [Field L] [Field M] [IsAlgClosed M]
    [Field R] [Field F] [Field E] [Algebra k K] [Algebra k L] [Algebra k M]
    [Algebra k R] [Algebra k F] [Algebra k E]
    [Algebra (PowerSeries K) R] [IsScalarTower k (PowerSeries K) R]
    [IsFractionRing (PowerSeries K) R]
    [Algebra (PowerSeries L) F] [IsScalarTower k (PowerSeries L) F]
    [IsFractionRing (PowerSeries L) F]
    [Algebra (PowerSeries L) E] [IsScalarTower k (PowerSeries L) E]
    [IsFractionRing (PowerSeries L) E]
    [Algebra k (GeometricClosure M)] [IsScalarTower k (PowerSeries M) (GeometricClosure M)]
    [Algebra k (integralClosure (PowerSeries M) (GeometricClosure M))]
    [IsScalarTower k (PowerSeries M) (integralClosure (PowerSeries M) (GeometricClosure M))]
    [IsScalarTower k (integralClosure (PowerSeries M) (GeometricClosure M)) (GeometricClosure M)]
    (f : K →ₐ[k] L) (h : L →ₐ[k] M) (n : ℕ) (hn : n ≠ 0), (n : M) ≠ 0 →
    let Ω := GeometricClosure M
    let D := integralClosure (PowerSeries M) Ω
    let i := IsScalarTower.toAlgHom k (PowerSeries L) F
    let j := IsScalarTower.toAlgHom k (PowerSeries L) E
    let r := IsScalarTower.toAlgHom k (PowerSeries K) R
    let a := IsScalarTower.toAlgHom k (PowerSeries M) D
    let b := IsScalarTower.toAlgHom k D Ω
    ∃ (g : F →ₐ[k] E) (e : R →ₐ[k] E) (s : E →ₐ[k] Ω) (t : PowerSeries L →ₐ[k] D),
      (∀ y, g (i y) = j (expand n hn y)) ∧
      (∀ x, e (r x) = j (mapAlgHom f x)) ∧
      (∀ y, s (j y) = b (t y)) ∧
      (∀ y, t (expand n hn y) = a (mapAlgHom h y)) ∧
      (∀ x, e (r (expand n hn x)) = g (i (mapAlgHom f x))) ∧
      ∀ π : D →ₐ[k] M, (∀ y, π (a y) = constantCoeff y) →
        ∀ y, π (t y) = h (constantCoeff y)

end Langlands.Ngo.Local
