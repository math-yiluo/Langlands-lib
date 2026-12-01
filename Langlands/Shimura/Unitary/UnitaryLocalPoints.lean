import Langlands.Shimura.Unitary.UnitaryGroupScheme
import Langlands.Shimura.Unitary.KottwitzChart
import Langlands.Shimura.Unitary.RealSplitting
import Langlands.Global.AdelicGroupLocalPoints
import Langlands.Global.AdelicWeilRestrictionArchimedean
import Langlands.GroupScheme.CorepresentedAffineComparison

/-! # Local points of the rational unitary group

For a central simple CM algebra `A` with an involution of the second kind, the rational
unitary group `G₀ = D.rationalUnitaryGroupScheme` has `G₀(S) = {x ∈ (S ⊗_ℚ A)ˣ : x σ(x) = 1}`.
This file identifies, as group isomorphisms compatible with the published maps:

* the points of `G₀` over a commutative `ℚ`-algebra `S` with the unitary elements of
  `(S ⊗_ℚ A)ˣ`, compatibly with the inclusion into the similitude group and with change of
  coefficients;
* the points `PlaceGroupPoints ℚ G₀ (.inr p)` at a finite place `p` with the unitary elements
  of `(ℚ_p ⊗_ℚ A)ˣ`, and the resulting injective inclusion into the local similitude points
  `KottwitzUnramified.LocalPoints`, whose image is the kernel of the multiplier;
* the points at the real place with the unitary elements of `(ℝ ⊗_ℚ A)ˣ`, and, in the
  archimedean charts of `HarrisSignatureCharts`, with the unitary group of the product of the
  signature involutions, compatibly with `HarrisSignatureCharts.realSimilitudesEquiv`.

See `UnitaryLocalPoints.md`.
-/

noncomputable section

universe u v w z

open CategoryTheory Opposite AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.Shimura.AlgebraInvolution

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]
variable (σ : AlgebraInvolution R A)

/-- The inclusion of the unitary group in the similitude group is injective. -/
theorem unitaryInclusion_injective : Function.Injective σ.unitaryInclusion := by
  intro x y h
  exact Subtype.ext (congrArg (fun g : σ.similitudes => g.val.1) h)

/-- A similitude with multiplier one comes from the unitary group. -/
theorem mem_range_unitaryInclusion (g : σ.similitudes) :
    g ∈ σ.unitaryInclusion.range ↔ σ.multiplier g = 1 := by
  constructor
  · rintro ⟨x, rfl⟩
    rfl
  · intro h
    refine ⟨(σ.unitaryEquivKernel.symm ⟨g, h⟩), ?_⟩
    exact congrArg Subtype.val (σ.unitaryEquivKernel.apply_symm_apply ⟨g, h⟩)

section Coefficients

variable {S : Type w} {T : Type z} [CommRing S] [Algebra R S] [CommRing T] [Algebra R T]

/-- Change of coefficients on the unitary groups of the scalar extensions: the coefficient
map `S ⊗_R A → T ⊗_R A` restricted to unitary units. -/
def unitaryMap (f : S →ₐ[R] T) : (σ.baseChange S).unitary →* (σ.baseChange T).unitary where
  toFun x := ⟨Units.map (changeCoefficients (A := A) f).toMonoidHom x.val, by
    rw [AlgebraInvolution.mem_unitary_iff]
    change changeCoefficients f (x.val : S ⊗[R] A) *
      σ.baseChange T (changeCoefficients f (x.val : S ⊗[R] A)) = 1
    rw [← σ.changeCoefficients_involution, ← _root_.map_mul,
      ((σ.baseChange S).mem_unitary_iff x.val).mp x.property, _root_.map_one]⟩
  map_one' := Subtype.ext (_root_.map_one _)
  map_mul' x y := Subtype.ext (_root_.map_mul _ _ _)

@[simp] theorem unitaryMap_val (f : S →ₐ[R] T) (x : (σ.baseChange S).unitary) :
    ((σ.unitaryMap f x).val : T ⊗[R] A) = changeCoefficients f (x.val : S ⊗[R] A) := rfl

/-- On unitary elements the coefficient map is the coefficient map `pointsMap` of the
similitude points. -/
theorem unitaryMap_inclusion (f : S →ₐ[R] T) (x : (σ.baseChange S).unitary) :
    (σ.baseChange T).unitaryInclusion (σ.unitaryMap f x) =
      σ.pointsMap f ((σ.baseChange S).unitaryInclusion x) :=
  Subtype.ext (Prod.ext rfl (Units.ext (f.map_one).symm))

theorem changeCoefficients_symm_apply (e : S ≃ₐ[R] T) (x : S ⊗[R] A) :
    changeCoefficients (A := A) (e.symm : T →ₐ[R] S)
      (changeCoefficients (A := A) (e : S →ₐ[R] T) x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul s a => simp
  | add x y hx hy => simp only [_root_.map_add, hx, hy]

/-- An isomorphism of coefficient algebras induces an isomorphism of unitary groups. -/
def unitaryMapEquiv (e : S ≃ₐ[R] T) : (σ.baseChange S).unitary ≃* (σ.baseChange T).unitary where
  toFun := σ.unitaryMap (e : S →ₐ[R] T)
  invFun := σ.unitaryMap (e.symm : T →ₐ[R] S)
  left_inv x := Subtype.ext (Units.ext (changeCoefficients_symm_apply e (x.val : S ⊗[R] A)))
  right_inv x := Subtype.ext (Units.ext (changeCoefficients_symm_apply e.symm (x.val : T ⊗[R] A)))
  map_mul' := (σ.unitaryMap (e : S →ₐ[R] T)).map_mul

@[simp] theorem unitaryMapEquiv_apply (e : S ≃ₐ[R] T) (x : (σ.baseChange S).unitary) :
    σ.unitaryMapEquiv e x = σ.unitaryMap (e : S →ₐ[R] T) x := rfl

end Coefficients

end Langlands.Shimura.AlgebraInvolution

namespace Langlands.Shimura.CentralSimpleUnitaryData

open Langlands.Global Langlands.GroupScheme

variable {E K A : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)

/-- **Points of the unitary group over a rational algebra.** For a commutative `ℚ`-algebra
`S`, the points of `G₀ = D.rationalUnitaryGroupScheme` over `S` are the unitary elements of
`(S ⊗_ℚ A)ˣ`: the published identification `rationalUnitaryPointsEquiv` on the affine test
scheme `Spec S`, followed by the identification of its relative global sections with `S`. -/
def rationalUnitaryAffinePointsEquiv (S : CommAlgCat ℚ) :
    D.rationalUnitaryGroupScheme.affinePoints S ≃* (D.rationalInvolution.baseChange S).unitary :=
  (D.rationalUnitaryPointsEquiv ((algSpec (CommRingCat.of ℚ)).obj (op S))).trans
    (D.rationalInvolution.unitaryMapEquiv
      (Corepresented.affineSectionsAlgEquiv (R := CommRingCat.of ℚ) S))

omit [IsScalarTower E K A] in
/-- The identification is compatible with the inclusion of `G₀` in the similitude group:
the unitary element, viewed as a similitude of multiplier one, is the point of the
similitude group obtained by composing with `rationalUnitaryInclusion`. -/
theorem rationalUnitaryAffinePointsEquiv_inclusion (S : CommAlgCat ℚ)
    (x : D.rationalUnitaryGroupScheme.affinePoints S) :
    (D.rationalInvolution.baseChange S).unitaryInclusion (D.rationalUnitaryAffinePointsEquiv S x) =
      D.rationalAffinePointsEquiv S (x ≫ D.rationalUnitaryInclusion.hom.hom) := by
  refine (AlgebraInvolution.unitaryMap_inclusion _ _ _).trans ?_
  refine (congrArg (D.rationalInvolution.pointsMap
    (Corepresented.affineSectionsIso (R := CommRingCat.of ℚ) S).hom.hom)
      (AlgebraInvolution.SchemeModel.unitaryInclusion_points _ _ _ x)).trans ?_
  exact Corepresented.map_affineSectionsIso_pointsEquiv (R := CommRingCat.of ℚ)
    D.rationalInvolution.similitudeFunctor
    (D.rationalInvolution.similitudeCorepresentableBy D.rationalBasis) S _

omit [IsScalarTower E K A] in
/-- The identification is natural in the coefficient algebra. -/
theorem rationalUnitaryAffinePointsEquiv_naturality {S S' : CommAlgCat ℚ} (a : S ⟶ S')
    (x : D.rationalUnitaryGroupScheme.affinePoints S) :
    D.rationalUnitaryAffinePointsEquiv S' (D.rationalUnitaryGroupScheme.affinePointMap a x) =
      D.rationalInvolution.unitaryMap a.hom (D.rationalUnitaryAffinePointsEquiv S x) := by
  apply (D.rationalInvolution.baseChange S').unitaryInclusion_injective
  rw [rationalUnitaryAffinePointsEquiv_inclusion, AlgebraInvolution.unitaryMap_inclusion,
    rationalUnitaryAffinePointsEquiv_inclusion, GroupScheme.affinePointMap_apply,
    Category.assoc, rationalAffinePointsEquiv_naturality]
  rfl

section Finite

/-- **The local points `G₀(ℚ_p)`** at a finite place `p` of `ℚ`: the points of `G₀` over the
completion `ℚ_p` are the unitary elements of `(ℚ_p ⊗_ℚ A)ˣ`. -/
def unitaryLocalPointsEquiv (p : FinitePlace ℚ) :
    PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr p) ≃*
      (D.rationalInvolution.baseChange (p.adicCompletion ℚ)).unitary :=
  D.rationalUnitaryAffinePointsEquiv (CommAlgCat.of ℚ (FiniteCompletion ℚ p))

/-- **The inclusion `G₀(ℚ_p) → G(ℚ_p)`** of the local points of the unitary group into the
local points `KottwitzUnramified.LocalPoints` of the similitude group, as similitudes of
multiplier one. -/
def unitaryLocalInclusion (p : FinitePlace ℚ) :
    PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr p) →*
      KottwitzUnramified.LocalPoints D.toSecondKindInvolution p :=
  (D.rationalInvolution.baseChange (p.adicCompletion ℚ)).unitaryInclusion.comp
    (D.unitaryLocalPointsEquiv p).toMonoidHom

omit [IsScalarTower E K A] in
/-- The inclusion is composition with the scheme inclusion `rationalUnitaryInclusion`,
read through the published identification `rationalAffinePointsEquiv` of the local points
of the similitude group. -/
theorem unitaryLocalInclusion_apply (p : FinitePlace ℚ)
    (x : PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr p)) :
    D.unitaryLocalInclusion p x =
      D.rationalAffinePointsEquiv (CommAlgCat.of ℚ (FiniteCompletion ℚ p))
        (x ≫ D.rationalUnitaryInclusion.hom.hom) :=
  D.rationalUnitaryAffinePointsEquiv_inclusion _ x

omit [IsScalarTower E K A] in
/-- The underlying unit of the image of a local point is the unitary element attached to it. -/
@[simp] theorem unitaryLocalInclusion_unit (p : FinitePlace ℚ)
    (x : PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr p)) :
    (D.unitaryLocalInclusion p x).val.1 = (D.unitaryLocalPointsEquiv p x).val := rfl

omit [IsScalarTower E K A] in
theorem unitaryLocalInclusion_injective (p : FinitePlace ℚ) :
    Function.Injective (D.unitaryLocalInclusion p) :=
  (D.rationalInvolution.baseChange (p.adicCompletion ℚ)).unitaryInclusion_injective.comp
    (D.unitaryLocalPointsEquiv p).injective

omit [IsScalarTower E K A] in
/-- The image of `G₀(ℚ_p)` consists of the local similitudes of multiplier one. -/
theorem mem_range_unitaryLocalInclusion (p : FinitePlace ℚ)
    (g : KottwitzUnramified.LocalPoints D.toSecondKindInvolution p) :
    g ∈ (D.unitaryLocalInclusion p).range ↔
      AlgebraInvolution.Points.multiplier D.rationalInvolution (p.adicCompletion ℚ) g = 1 := by
  constructor
  · rintro ⟨x, rfl⟩
    rfl
  · intro h
    obtain ⟨y, hy⟩ :=
      ((D.rationalInvolution.baseChange (p.adicCompletion ℚ)).mem_range_unitaryInclusion g).mpr h
    refine ⟨(D.unitaryLocalPointsEquiv p).symm y, ?_⟩
    change (D.rationalInvolution.baseChange (p.adicCompletion ℚ)).unitaryInclusion
      ((D.unitaryLocalPointsEquiv p) ((D.unitaryLocalPointsEquiv p).symm y)) = g
    rw [MulEquiv.apply_symm_apply]
    exact hy

omit [IsScalarTower E K A] in
/-- The local points of `G₀` restrict to local points as the similitude points do: the
inclusion of the finite adelic points of `G₀`, followed by evaluation at `p`, is evaluation
at `p` followed by the local inclusion. -/
theorem unitaryLocalInclusion_evaluation (p : FinitePlace ℚ)
    (x : D.rationalUnitaryGroupScheme.affinePoints (CommAlgCat.of ℚ (FiniteAdeles ℚ))) :
    D.unitaryLocalInclusion p
        (D.rationalUnitaryGroupScheme.affinePointMap
          (CommAlgCat.ofHom (AlgebraInvolution.finiteEvaluation p)) x) =
      D.rationalInvolution.pointsMap (AlgebraInvolution.finiteEvaluation p)
        ((D.rationalInvolution.baseChange (FiniteAdeles ℚ)).unitaryInclusion
          (D.rationalUnitaryAffinePointsEquiv _ x)) := by
  change (D.rationalInvolution.baseChange (p.adicCompletion ℚ)).unitaryInclusion
    (D.rationalUnitaryAffinePointsEquiv _ (D.rationalUnitaryGroupScheme.affinePointMap
      (CommAlgCat.ofHom (AlgebraInvolution.finiteEvaluation p)) x)) = _
  rw [D.rationalUnitaryAffinePointsEquiv_naturality]
  exact AlgebraInvolution.unitaryMap_inclusion _ _ _

end Finite

section Archimedean

open scoped Classical

/-- **The real points `G₀(ℝ)`**: the points of `G₀` over `ℝ` are the unitary elements of
`(ℝ ⊗_ℚ A)ˣ`. -/
def unitaryRealPointsEquiv :
    D.rationalUnitaryGroupScheme.affinePoints (CommAlgCat.of ℚ ℝ) ≃*
      (D.rationalInvolution.baseChange ℝ).unitary :=
  D.rationalUnitaryAffinePointsEquiv (CommAlgCat.of ℚ ℝ)

/-- **The points at the archimedean place of `ℚ`**: the points of `G₀` over the completion of
`ℚ` at its infinite place, identified with `ℝ` by `AdelicWeilRestriction.realRatCompletion`,
are the unitary elements of `(ℝ ⊗_ℚ A)ˣ`. -/
def unitaryArchimedeanPointsEquiv :
    PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inl Rat.infinitePlace) ≃*
      (D.rationalInvolution.baseChange ℝ).unitary :=
  (D.rationalUnitaryAffinePointsEquiv
      (CommAlgCat.of ℚ Rat.infinitePlace.Completion)).trans
    (D.rationalInvolution.unitaryMapEquiv AdelicWeilRestriction.realRatCompletion.symm)

omit [IsScalarTower E K A] in
/-- The archimedean identification is the real one, after the coefficient change along
`AdelicWeilRestriction.realRatCompletion`. -/
theorem unitaryArchimedeanPointsEquiv_eq
    (x : PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inl Rat.infinitePlace)) :
    D.unitaryArchimedeanPointsEquiv x =
      D.unitaryRealPointsEquiv (D.rationalUnitaryGroupScheme.affinePointMap
        (CommAlgCat.ofHom (AdelicWeilRestriction.realRatCompletion.symm :
          Rat.infinitePlace.Completion →ₐ[ℚ] ℝ)) x) := by
  exact (D.rationalUnitaryAffinePointsEquiv_naturality (CommAlgCat.ofHom
    (AdelicWeilRestriction.realRatCompletion.symm :
      Rat.infinitePlace.Completion →ₐ[ℚ] ℝ)) x).symm

/-- **The inclusion `G₀(ℝ) → G(ℝ)`** into the real similitude points, as similitudes of
multiplier one. -/
def unitaryArchimedeanInclusion :
    PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inl Rat.infinitePlace) →*
      (D.rationalInvolution.baseChange ℝ).similitudes :=
  (D.rationalInvolution.baseChange ℝ).unitaryInclusion.comp
    D.unitaryArchimedeanPointsEquiv.toMonoidHom

omit [IsScalarTower E K A] in
theorem unitaryArchimedeanInclusion_injective :
    Function.Injective D.unitaryArchimedeanInclusion :=
  (D.rationalInvolution.baseChange ℝ).unitaryInclusion_injective.comp
    D.unitaryArchimedeanPointsEquiv.injective

variable {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

/-- **`G₀(ℝ)` in the archimedean charts**: the chart isomorphism `realMatrixEquiv` of `C`
carries the unitary elements of `(ℝ ⊗_ℚ A)ˣ` to the unitary group of the product of the
signature involutions, `Π_τ U(p_τ, q_τ)`, of signature `(n - 1, 1)` at the distinguished real
place of `E` and `(n, 0)` at the others. -/
def unitaryRealChartEquiv :
    (D.rationalInvolution.baseChange ℝ).unitary ≃*
      (harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished).unitary :=
  AlgebraInvolution.unitaryEquiv _ _ (D.realMatrixEquiv C)
    (C.realMatrixEquiv_involution D.totallyRealBasis)

omit [IsScalarTower ℚ K A] in
@[simp] theorem unitaryRealChartEquiv_unit (x : (D.rationalInvolution.baseChange ℝ).unitary) :
    ((D.unitaryRealChartEquiv C x).val : (E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ) =
      D.realMatrixEquiv C (x.val : ℝ ⊗[ℚ] A) := rfl

omit [IsScalarTower ℚ K A] in
/-- The chart of `G₀(ℝ)` is the restriction of the published chart
`HarrisSignatureCharts.realSimilitudesEquiv` of the real similitude group. -/
theorem unitaryRealChartEquiv_inclusion (x : (D.rationalInvolution.baseChange ℝ).unitary) :
    (harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished).unitaryInclusion
        (D.unitaryRealChartEquiv C x) =
      C.realSimilitudesEquiv D.totallyRealBasis
        ((D.rationalInvolution.baseChange ℝ).unitaryInclusion x) :=
  AlgebraInvolution.unitaryEquiv_inclusion _ _ _ _ x

/-- The points of `G₀` at the archimedean place of `ℚ`, in the charts of `C`. -/
def unitaryArchimedeanChartEquiv :
    PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inl Rat.infinitePlace) ≃*
      (harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished).unitary :=
  D.unitaryArchimedeanPointsEquiv.trans (D.unitaryRealChartEquiv C)

/-- The factor of a point of `G₀(ℝ)` at a real place `τ` of `E`, as an element of
`GL_n(ℂ)` in the chart of `C` at `τ`. -/
def unitaryArchimedeanFactor (τ : E →+* ℝ) :
    PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inl Rat.infinitePlace) →*
      (Matrix (Fin n) (Fin n) ℂ)ˣ :=
  (Units.map (Pi.evalMonoidHom (fun _ : E →+* ℝ => Matrix (Fin n) (Fin n) ℂ) τ)).comp
    ((harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished).unitary.subtype.comp
      (D.unitaryArchimedeanChartEquiv C).toMonoidHom)

@[simp] theorem unitaryArchimedeanFactor_val (τ : E →+* ℝ)
    (x : PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inl Rat.infinitePlace)) :
    ((D.unitaryArchimedeanFactor C τ x : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
        Matrix (Fin n) (Fin n) ℂ) =
      D.realMatrixEquiv C ((D.unitaryArchimedeanPointsEquiv x).val : ℝ ⊗[ℚ] A) τ := rfl

/-- The factor at `τ` is unitary for the signature form at `τ`:
`g · J_τ g* J_τ = 1` with `J_τ` the signature matrix of `(n - 1, 1)` or `(n, 0)`. -/
theorem unitaryArchimedeanFactor_mem (τ : E →+* ℝ)
    (x : PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inl Rat.infinitePlace)) :
    ((D.unitaryArchimedeanFactor C τ x : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
        Matrix (Fin n) (Fin n) ℂ) *
      signatureAdjoint n (if τ = C.distinguished then n - 1 else n)
        (D.unitaryArchimedeanFactor C τ x : (Matrix (Fin n) (Fin n) ℂ)ˣ) = 1 := by
  have h := ((harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished).mem_unitary_iff
    (D.unitaryArchimedeanChartEquiv C x).val).mp (D.unitaryArchimedeanChartEquiv C x).property
  exact congrFun h τ

end Archimedean

end Langlands.Shimura.CentralSimpleUnitaryData
