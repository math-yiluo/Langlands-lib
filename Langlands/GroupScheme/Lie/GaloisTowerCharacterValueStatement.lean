import Langlands.GroupScheme.Lie.WeightSupportGalois
import Langlands.GroupScheme.GaloisPointRational

/-! # Character values of conjugate points in a tower of base changes: statement -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.GroupScheme.GaloisPointComparison

/-- Let `k ⊆ L ⊆ M` be fields, `S` a commutative group scheme over `k` with affine
structure morphism, `σ` an automorphism of `L/k` and `τ` an automorphism of `M/k`
restricting to `σ` on `L`. For every character `χ` of the iterated base change
`(S_L)_M` there is a character `χ'` of `(S_L)_M` such that, for every `g ∈ S_L(L)`
and every `x ∈ Lie(S_L)(L)`,
`χ((σ g)_M) = τ (χ'(g_M))` and `dχ((σ x)_M) = τ (dχ'(x_M))`.
Here `σ g` is `rationalConjugate`, `σ x` is `Lie.baseChangeGaloisEquiv`, `g_M` is
the rational point `rationalExtend` read as an `M`-point by `rationalCoeffEquiv`,
`x_M` is the image of `x` under `lieKernelMapLinear` for `L → M` read on `(S_L)_M`
by `Lie.kernelBaseChangeLinearEquiv`, and `dχ(y)` is the coefficient of `ε` of the
value of `χ` on the dual-number point `y`. -/
def GaloisTowerCharacterValueStatement : Prop :=
  ∀ (k L M : Type u) [Field k] [Field L] [Field M]
    [Algebra k L] [Algebra k M] [Algebra L M] [IsScalarTower k L M]
    (S : CommGroupScheme (Spec (CommRingCat.of k))) [IsAffineHom S.toGrp.X.hom]
    (σ : L ≃ₐ[k] L) (τ : M ≃ₐ[k] M),
    (∀ x : L, τ (algebraMap L M x) = algebraMap L M (σ x)) →
    haveI : IsAffineHom ((CommGroupScheme.baseChange (baseMap k L)).obj S).toGrp.X.hom := by
      change IsAffineHom (pullback.snd S.toGrp.X.hom (baseMap k L))
      infer_instance
    haveI : IsAffineHom ((GroupScheme.baseChange (algebraBaseMap L M)).obj
        ((CommGroupScheme.baseChange (baseMap k L)).obj S).toGrp).X.hom := by
      change IsAffineHom (pullback.snd
        ((CommGroupScheme.baseChange (baseMap k L)).obj S).toGrp.X.hom (algebraBaseMap L M))
      infer_instance
    ∀ χ : characterLattice ((CommGroupScheme.baseChange (baseMap L M)).obj
        ((CommGroupScheme.baseChange (baseMap k L)).obj S)),
      ∃ χ' : characterLattice ((CommGroupScheme.baseChange (baseMap L M)).obj
          ((CommGroupScheme.baseChange (baseMap k L)).obj S)),
        (∀ g : rationalPoints ((CommGroupScheme.baseChange (baseMap k L)).obj S).toGrp,
          (Lie.characterValue χ (rationalCoeffEquiv M
              (baseChanged L M ((CommGroupScheme.baseChange (baseMap k L)).obj S).toGrp)
              (rationalExtend L M ((CommGroupScheme.baseChange (baseMap k L)).obj S).toGrp
                (rationalConjugate k L S.toGrp σ g))) : M) =
            τ (Lie.characterValue χ' (rationalCoeffEquiv M
              (baseChanged L M ((CommGroupScheme.baseChange (baseMap k L)).obj S).toGrp)
              (rationalExtend L M ((CommGroupScheme.baseChange (baseMap k L)).obj S).toGrp
                g)) : M)) ∧
        ∀ x : Additive (lieKernel ((CommGroupScheme.baseChange (baseMap k L)).obj S).toGrp L),
          (Lie.characterValue χ
              ((Lie.kernelBaseChangeLinearEquiv L M
                  ((CommGroupScheme.baseChange (baseMap k L)).obj S).toGrp M).symm
                (lieKernelMapLinear ((CommGroupScheme.baseChange (baseMap k L)).obj S).toGrp
                  (Algebra.ofId L M)
                  (Lie.baseChangeGaloisEquiv k L S.toGrp σ x))).toMul.val).val.snd =
            τ (Lie.characterValue χ'
              ((Lie.kernelBaseChangeLinearEquiv L M
                  ((CommGroupScheme.baseChange (baseMap k L)).obj S).toGrp M).symm
                (lieKernelMapLinear ((CommGroupScheme.baseChange (baseMap k L)).obj S).toGrp
                  (Algebra.ofId L M) x)).toMul.val).val.snd

end Langlands.GroupScheme.GaloisPointComparison
