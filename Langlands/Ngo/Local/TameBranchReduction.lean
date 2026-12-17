import Langlands.Ngo.Local.BranchEvaluation
import Langlands.Ngo.Local.TameLeading

/-! # Reduction on the normalized branch of a tame cover -/

noncomputable section

namespace Langlands.Ngo.Local

open GroupScheme Langlands.LocalField.TameLaurent PowerSeries

universe u v w

/-- Restrict a section of the fixed Weil group to a branch with integral ring `D`. -/
def branchUnits {R B M : Type u} [CommRing R] [CommRing B] [Algebra R B] [AddCommGroup M]
    {D : Type v} [CommRing D] [Algebra R D] {W : Type w} [Group W]
    (ρ : W →* (B →ₐ[R] B)) (τ : W →* (M ≃ₗ[ℤ] M)) (r : B →ₐ[R] D) :
    FixedWeil.points ρ τ (CommAlgCat.of (CommRingCat.of R) R) →* (Multiplicative M →* Dˣ) :=
  (MonoidHom.compHom (Units.map (r.toMonoidHom.comp
    (Algebra.TensorProduct.rid R R B).toMonoidHom))).comp
    (FixedWeil.points ρ τ (CommAlgCat.of (CommRingCat.of R) R)).subtype

/-- Evaluation after passage to the special fibre computes the tame residue of each
integral character value. Constant values specialize to the same constants. -/
def TameBranchReductionStatement : Prop :=
  ∀ {K : Type u} {L : Type v} [Field K] [Field L]
    [Algebra (LaurentSeries K) L] [Algebra (PowerSeries K) L]
    [IsScalarTower (PowerSeries K) (LaurentSeries K) L] [FiniteDimensional (LaurentSeries K) L]
    (c : Coordinates K L),
    letI := (constantCoeff : PowerSeries K →+* K).toAlgebra
    ∀ (s : integralClosure (PowerSeries K) L →ₐ[PowerSeries K] K),
      (∀ b, s b = constantCoeff (c.integerEquiv b)) ∧
      ∀ {B M : Type u} [CommRing B] [Algebra (PowerSeries K) B] [AddCommGroup M]
        {W : Type w} [Group W] (ρ : W →* (B →ₐ[PowerSeries K] B))
        (τ : W →* (M ≃ₗ[ℤ] M)) (H : Subgroup W)
        (r : B →ₐ[PowerSeries K] integralClosure (PowerSeries K) L)
        (h : ∀ w ∈ H, ∀ b, s (r (ρ w b)) = s (r b)),
        let red := FixedWeil.map ρ τ (CommAlgCat.ofHom (R := CommRingCat.of (PowerSeries K))
          (Algebra.ofId (PowerSeries K) K))
        let ev := neronEvaluation ρ τ H (s.comp r) h K
        ∀ q, (ev (red q)).val = (tameResidue c).comp (branchUnits ρ τ r q) ∧
          ∀ m a, integralUnit K L (branchUnits ρ τ r q m) = tameConstant K L a →
            (ev (red q)).val m = a

end Langlands.Ngo.Local
