import Langlands.Stabilization.Geometric.Descent.PolynomialPowers
import Langlands.Stabilization.Geometric.Descent.UnipotentOrbit
import Langlands.Stabilization.Geometric.UnipotentBounded
import Langlands.GroupScheme.Rational.RealCompactMatrixPoints
import Langlands.GroupScheme.SubgroupBaseChange
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.GroupScheme.Rational.SplitTorus

/-! # Localization of rational unipotent points and their orbital representatives -/

noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial
open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.JordanComponents
open Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric

section Field

variable {F K : Type u} [Field F] [Field K] [CharZero F] [CharZero K]
    {C : Component F} {D : Component K}

theorem Descent.PolynomialPowers.of_embedding {n : ℕ} (ρ : MatrixRepresentation C.G (Fin n))
    (hρ : IsClosedSubgroup ρ) {x : C.points}
    (hx : IsNilpotent ((ρ.rationalMatrix x : Matrix (Fin n) (Fin n) F) - 1)) :
    Descent.PolynomialPowers C x := by
  let := C.reductive.isAffineHom
  have : IsAffine C.G.X.left := isAffine_of_isAffineHom C.G.X.hom
  have : Mono ρ.hom.hom := hρ.mono_overHom
  obtain ⟨P, hP, hk, _⟩ := exists_polynomial_unipotent_family _ hx 1 Nat.one_pos
  obtain ⟨y, hy⟩ := exists_affinePoint_of_specializations ρ hρ F[X]
    (fun k : ℕ => (aeval (k : F) : F[X] →ₐ[F] F))
    (fun b hb => UnipotentMatrix.polynomial_eq_zero_of_eval_natCast F b fun k => by
      simpa using hb k) hP.unit fun k => ⟨x ^ k, by
        rw [IsUnit.unit_spec, hk, one_mul, map_pow, Units.val_pow_eq_pow_val]⟩
  refine ⟨y, fun k => ?_⟩
  apply ρ.rationalMatrix_injective
  apply Units.ext
  rw [rationalMatrix_specialize, hy, IsUnit.unit_spec, hk, one_mul, map_pow, Units.val_pow_eq_pow_val]

theorem Component.Unipotent.localize [Algebra F K] {x : C.points} (hx : C.Unipotent x)
    (l : ComponentLocalization C D) : D.Unipotent (l.onPoints x) := by
  let := C.reductive.isAffineHom
  let := C.reductive.smooth
  obtain ⟨n, ρ, hρ⟩ := affineLinearEmbeddingStatement F C.G inferInstance inferInstance
  let σ := ρ.baseChange (baseMap F K)
  have hσ : IsClosedSubgroup σ :=
    (hρ.baseChange (baseMap F K)).comp_iso (GeneralLinear.baseChangeIso (Fin n) (baseMap F K))
  have hτ : IsClosedSubgroup (σ.restrict l.iso.inv) := IsClosedSubgroup.iso_comp l.iso.symm hσ
  apply Descent.PolynomialPowers.unipotent
  apply Descent.PolynomialPowers.of_embedding _ hτ
  have h : rationalPoints.map l.iso.inv (l.onPoints x) = rationalExtend F K C.G x := by
    simp only [ComponentLocalization.onPoints, MonoidHom.comp_apply, rationalPoints.map_apply,
      Category.assoc, ← Grp.comp_hom_hom, Iso.hom_inv_id, Grp.id_hom_hom, Category.comp_id]
  rw [rationalMatrix_restrict, ← rationalPoints.map_apply, h, RealCompactForm.rationalMatrix_baseChange_extend]
  obtain ⟨m, hm⟩ := hx n ρ
  refine ⟨m, ?_⟩
  change ((algebraMap F K).mapMatrix (ρ.rationalMatrix x : Matrix (Fin n) (Fin n) F) - 1) ^ m = 0
  rw [← map_one (algebraMap F K).mapMatrix, ← map_sub, ← map_pow, hm, map_zero]

end Field

variable {F : Type u} [Field F] [NumberField F] {H : GlobalKGroup F}
    {Z : GlobalCentralTorus H} {S : Finset (Place F)} {i : H.Index}
    {x : (H.component i).points}

theorem Component.Unipotent.boundedOutside (hx : (H.component i).Unipotent x)
    (hb : UnipotentBoundedStatement.{u}) (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S) :
    H.BoundedOutside S i x := by
  rintro (w|v) hv
  · exact (hv (hS w)).elim
  · exact (hb (F := F)).1 v _ _ (hx.localize ((H.localization (.inr v)).component i))

/-- The rational orbital representative of a pure unipotent point at `S`. -/
def Descent.RationalOrbit.pure (ζ : Z.Character) (hb : UnipotentBoundedStatement.{u})
    (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S) (hx : (H.component i).Unipotent x) :
    Descent.RationalOrbit ζ S :=
  .ofUnipotent ζ hS i x hx (fun v => hx.localize ((H.localization v.val).component i))
    (hx.boundedOutside hb hS)

end Langlands.Stabilization.Geometric
