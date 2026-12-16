import Langlands.Shimura.PEL.HarrisKottwitzFieldLieConverse
import Mathlib.Algebra.MvPolynomial.Funext

/-! # Recovering the Harris sheaf determinant from the Lie action -/

open CategoryTheory AlgebraicGeometry NumberField
open Langlands.AbelianScheme Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.SmoothProperConnectedGlobalFunctionsProof

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.Shimura.PEL.KottwitzPointCount

open HarrisTaylorCMWeilLevel CentralSimpleUnitaryData HarrisKottwitzPrimeLocalDatum

section

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime]
local notation "S" => Spec (CommRingCat.of k)

/-- Evaluation on a global Lie chart after identifying global functions with the field. -/
theorem eval_map_liePSectionDeterminant (a : PrimeLocalIntegers p →+* Γ(S, ⊤))
    (B : AbelianScheme (Spec (CommRingCat.of k))) {R : Type} [Ring R] (i : R →+* EndP p B)
    {J : Type} [Fintype J]
    (e : SheafOfModules.free (R := (S).ringCatSheaf.over ⊤) J ≅ B.Lie.over ⊤)
    {I : Type} [Fintype I] (u : I → R) (z : I → k) :
    MvPolynomial.eval z (MvPolynomial.map (Scheme.ΓSpecIso (.of k)).hom.hom
      (liePSectionDeterminant p a B i e u (Over.mk (𝟙 _)))) =
    LinearMap.det (∑ t, z t • fieldLieActionP a B i (u t)) := by
  classical
  let v : Over (⊤ : (S).Opens) := Over.mk (𝟙 _)
  let b : Module.Basis J Γ(S, ⊤) Γ(B.Lie, ⊤) := localSectionBasis e v
  let σ : Γ(S, ⊤) ≃+* k := (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv
  let : Module k Γ(B.Lie, ⊤) := inferInstanceAs (Module k (FieldLie k B))
  have hs (c : Γ(S, ⊤)) (w : Γ(B.Lie, ⊤)) : σ c • w = c • w := by
    change σ.symm (σ c) • w = c • w
    rw [RingEquiv.symm_apply_apply]
  let b' : Module.Basis J k (FieldLie k B) := b.mapCoeffs σ hs
  let g : I → Module.End Γ(S, ⊤) Γ(B.Lie, ⊤) := fun t => liePSectionOrderAction p a B i v (u t)
  let g' := fun t => fieldLieActionP a B i (u t)
  rw [liePSectionDeterminant_eq_basis p a B i e u v b]
  refine Eq.trans (congrArg (MvPolynomial.eval z)
    (HodgeDeterminant.map_polynomial_of_toMatrix (Scheme.ΓSpecIso (.of k)).hom.hom b b' g g' ?_))
    (HodgeDeterminant.eval_polynomial b' g' z)
  intro t j l
  have hb : b' l = (show FieldLie k B from b l) := Module.Basis.mapCoeffs_apply b σ hs l
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, hb]
  rfl

end

/-- The determinant identity on the field Lie space detects the full sheaf condition
for the given prime-local action over an infinite field. -/
theorem determinantCondition_of_fieldLieActionP_det
    {k : Type} [Field k] [Infinite k] (B : AbelianScheme (Spec (CommRingCat.of k)))
    {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L]
    [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ} [Fact p.Prime] (Dat : HarrisKottwitzPrimeLocalDatum D C p)
    (f : PrimeLocalRingOfIntegers K p →+* k)
    (α : Dat.order →ₐ[PrimeLocalIntegers p] EndP p B) :
    FieldLieActionPDetConverseStatement B Dat f α := by
  let S := Spec (CommRingCat.of k)
  let : Subsingleton S := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  intro h U J _ e V
  obtain ⟨W, i, rfl⟩ := Over.mk_surjective V
  rcases TopologicalSpace.Opens.eq_bot_or_top W with hW | hW
  · subst W
    apply MvPolynomial.ext
    intro d
    exact @Subsingleton.elim _ (inferInstanceAs (Subsingleton Γ(S, ⊥))) _ _
  · subst W
    have hU : U = ⊤ := top_unique (leOfHom i)
    subst U
    have hi : i = 𝟙 _ := Subsingleton.elim _ _
    subst i
    let g := CommRingCat.ofHom f
    have hs : secHom (Spec.map g) ⊤ = g ≫ (Scheme.ΓSpecIso (.of k)).inv := by
      change (Scheme.ΓSpecIso _).inv ≫ (Spec.map g).appTop = _
      exact (Scheme.ΓSpecIso_inv_naturality g).symm
    have hc : (Scheme.ΓSpecIso (.of k)).hom.hom.comp (secHom (Spec.map g) ⊤).hom = f := by
      rw [hs]
      ext x
      exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of k)).inv_hom_id (f x)
    apply MvPolynomial.map_injective (Scheme.ΓSpecIso (.of k)).hom.hom
      (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.injective
    change _ = MvPolynomial.map (Scheme.ΓSpecIso (.of k)).hom.hom
      (MvPolynomial.map (secHom (Spec.map g) ⊤).hom Dat.determinant)
    rw [MvPolynomial.map_map, hc]
    apply MvPolynomial.funext
    intro z
    exact (eval_map_liePSectionDeterminant (baseScalars (Spec.map g)) B α.toRingHom e
      (fun t => Dat.basis t) z).trans (h z)

end Langlands.Shimura.PEL.KottwitzPointCount
