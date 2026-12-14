import Langlands.Algebra.CMTraceBasis
import Langlands.AbelianScheme.PolarizedFiniteLevel.RationalPolarizationLawsProof

/-! # Averaging a rational polarization under a CM action -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField

namespace Langlands.AbelianScheme.PolarizedFiniteLevel.DualWitness

set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
variable (P : Prerequisites.{u}) {M : Type*} [Field M] [NumberField M] [IsCMField M]

section General

variable {S : Scheme.{u}} [QuasiSeparatedSpace S] {A : AbelianScheme S}
  (W : DualWitness A) (ρ : M →+* End0 A) (lam : Hom0 A (W.dual P)) (B : CMTraceBasis M)

/-- The sum of pullbacks with coefficients from the inverse trace form. -/
def cmAverage : Hom0 A (W.dual P) :=
  ∑ i, B.weight i • W.rationalPullback P W (ρ (B.basis i)).asHom lam

private def mixed : M →ₗ[ℚ] M →ₗ[ℚ] Hom0 A (W.dual P) :=
  let t := (CategoryTheory.End.linearEquiv (R := ℚ) (X := Rationalization.of A)).toLinearMap.comp
    ρ.toRatAlgHom.toLinearMap
  let l := (comp0 _ _ _).flip lam
  (comp0 A (W.dual P) (W.dual P)).compl₁₂ (l.comp t) ((W.rationalMap P W).comp t)

theorem cmAverage_adjoint (a : M) :
    comp0 _ _ _ (ρ a).asHom (W.cmAverage P ρ lam B) = comp0 _ _ _ (W.cmAverage P ρ lam B)
      (W.rationalMap P W (ρ (IsCMField.complexConj M a)).asHom) := by
  let f := W.mixed P ρ lam
  have he (x y : M) : f x y = comp0 _ _ _ (comp0 _ _ _ (ρ x).asHom lam)
      (W.rationalMap P W (ρ y).asHom) := rfl
  have left (x : M) : comp0 _ _ _ (ρ a).asHom (f x x) = f (a * x) x := by
    rw [mul_comm, he, he, map_mul ρ]
    change comp0 _ _ _ _ (comp0 _ _ _ (comp0 _ _ _ (ρ x).asHom lam)
      (W.rationalMap P W (ρ x).asHom)) = comp0 _ _ _ (comp0 _ _ _
        (comp0 _ _ _ (ρ a).asHom (ρ x).asHom) lam) (W.rationalMap P W (ρ x).asHom)
    simp only [comp0_assoc]
  have right (x y : M) : comp0 _ _ _ (f x x) (W.rationalMap P W (ρ y).asHom) = f x (y * x) := by
    rw [mul_comm, he, he, map_mul ρ]
    change comp0 _ _ _ (comp0 _ _ _ (comp0 _ _ _ (ρ x).asHom lam)
      (W.rationalMap P W (ρ x).asHom)) _ = comp0 _ _ _ (comp0 _ _ _ (ρ x).asHom lam)
        (W.rationalMap P W (comp0 _ _ _ (ρ y).asHom (ρ x).asHom))
    rw [W.rationalMap_comp P W W]
    simp only [comp0_assoc]
  change comp0 _ _ _ _ (∑ i, B.weight i • f (B.basis i) (B.basis i)) =
    comp0 _ _ _ (∑ i, B.weight i • f (B.basis i) (B.basis i)) _
  simp only [map_sum, map_smul, LinearMap.smul_apply, LinearMap.sum_apply, left, right]
  exact B.average f a

end General

variable {k : Type u} [Field k] {A : AbelianScheme (Spec (.of k))} (W : DualWitness A)

theorem isRationalPolarization_pos_smul {lam : Hom0 A (W.dual P)}
    (hlam : W.IsRationalPolarization P lam) {q : ℚ} (hq : 0 < q) :
    W.IsRationalPolarization P (q • lam) := by
  obtain ⟨d, μ, hd, hμ, he⟩ := hlam
  have hn := Rat.num_pos.mpr hq
  have hp : 0 < q.num.toNat := by omega
  refine ⟨q.den * d, q.num.toNat • μ, Nat.mul_pos q.den_pos hd,
    W.isPolarization_of_positive_rational_multiple P hμ (Nat.cast_pos.mpr hp)
      (by rw [map_nsmul, Nat.cast_smul_eq_nsmul]), ?_⟩
  have h : (q.num.toNat : ℚ) = q * q.den := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn.le]
    exact (div_eq_iff (by exact_mod_cast q.den_ne_zero : (q.den : ℚ) ≠ 0)).mp q.num_div_den
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, he, smul_smul, smul_smul, Nat.cast_mul, h]
  congr 1
  ring

variable [IsAlgClosed k]

theorem cmAverage_isRationalPolarization (ρ : M →+* End0 A) {lam : Hom0 A (W.dual P)}
    (hlam : W.IsRationalPolarization P lam) (B : CMTraceBasis M) :
    W.IsRationalPolarization P (W.cmAverage P ρ lam B) := by
  have hi (i) : W.IsRationalPolarization P
      (B.weight i • W.rationalPullback P W (ρ (B.basis i)).asHom lam) := by
    let u := Units.map ρ.toMonoidHom (Units.mk0 (B.basis i) (B.basis.ne_zero i))
    let e := (CategoryTheory.Aut.unitsEndEquivAut (Rationalization.of A) u).asIso
    exact W.isRationalPolarization_pos_smul P ((rationalPolarizationLaws P k A W lam hlam).2 e)
      (B.weight_pos i)
  let : NeZero (Module.finrank ℚ M) := ⟨Module.finrank_pos.ne'⟩
  unfold cmAverage
  exact Finset.sum_induction_nonempty _ _ (fun x y hx hy =>
    (rationalPolarizationLaws P k A W x hx).1 y hy) Finset.univ_nonempty (fun i _ => hi i)

end Langlands.AbelianScheme.PolarizedFiniteLevel.DualWitness
