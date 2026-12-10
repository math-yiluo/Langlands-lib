import Langlands.Algebra.CentralSimple.UnitaryRegularSplit
import Langlands.Algebra.CentralSimple.UnitaryReducedNormInvolution
import Langlands.GroupScheme.CentralSimpleNormOneSplitting
import Langlands.GroupScheme.Dynamic.CentralizerReductiveTransport
import Langlands.GroupScheme.Examples.UnitaryAlgebraGroupScheme
import Langlands.GroupScheme.Reductive.SemisimpleFieldReflectionProof
import Mathlib.LinearAlgebra.Dimension.Free

/-! # Special unitary groups after scalar extension to the center -/

noncomputable section

universe u

open scoped TensorProduct

namespace Langlands.CentralSimple.UnitaryPoints

open Langlands.GroupScheme Langlands.GroupScheme.Quaternionic Langlands.GroupScheme.SU3Root

variable {F E B : Type u} [Field F] [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
  [Ring B] [Algebra E B] [Algebra F B] [IsScalarTower F E B]

variable {R S : Type u} [CommRing R] [Algebra F R] [Algebra E R] [IsScalarTower F E R]
  [CommRing S] [Algebra F S] [Algebra E S] [IsScalarTower F E S]

omit [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] in
/-- The projection to the tensor product over the center commutes with coefficient change. -/
theorem tensorQuotient_naturality (f : R →ₐ[E] S) (x : R ⊗[F] B) :
    tensorQuotient F E B S (Algebra.TensorProduct.map (f.restrictScalars F) (AlgHom.id F B) x) =
      Algebra.TensorProduct.map f (AlgHom.id E B) (tensorQuotient F E B R x) := by
  induction x using TensorProduct.inductionOn with
  | tmul r b => simp
  | add x y hx hy => simp only [map_add, hx, hy]

variable (τ : FirstKindInvolution F B)
  (hτ : ∀ e : E, τ (algebraMap E B e) = algebraMap E B (conjugation F E e))
include hτ

private theorem split_surjective_over_center (a b : R ⊗[E] B) :
    ∃ y : R ⊗[F] B, tensorQuotient F E B R y = a ∧
      tensorQuotient F E B R (τ.baseChange R y) = b := by
  obtain ⟨ε, hε₁, hε₂⟩ := split_surjective E τ hτ 1 0
  let f : E →ₐ[E] R := Algebra.ofId E R
  let e := Algebra.TensorProduct.map (f.restrictScalars F) (AlgHom.id F B) ε
  have he₁ : tensorQuotient F E B R e = 1 := by
    rw [tensorQuotient_naturality, hε₁, map_one]
  have he₂ : tensorQuotient F E B R (τ.baseChange R e) = 0 := by
    rw [← FirstKindInvolution.map_baseChange, tensorQuotient_naturality, hε₂, map_zero]
  obtain ⟨x, rfl⟩ := tensorQuotient_surjective F E B R a
  obtain ⟨y, rfl⟩ := tensorQuotient_surjective F E B R b
  refine ⟨e * x + τ.baseChange R y * (1 - e), ?_, ?_⟩
  · simp only [map_add, map_mul, he₁, map_sub, map_one, sub_self, one_mul, mul_zero, add_zero]
  · rw [FirstKindInvolution.map_add, FirstKindInvolution.map_mul, FirstKindInvolution.map_mul,
      FirstKindInvolution.apply_apply]
    simp only [map_add, map_mul, map_sub, FirstKindInvolution.map_one, map_one, he₂,
      sub_zero, mul_zero, zero_add, one_mul]

variable [FiniteDimensional E B]

private theorem split_injective_over_center {x y : R ⊗[F] B}
    (h₁ : tensorQuotient F E B R x = tensorQuotient F E B R y)
    (h₂ : tensorQuotient F E B R (τ.baseChange R x) =
      tensorQuotient F E B R (τ.baseChange R y)) : x = y := by
  have : FiniteDimensional F E := .of_finrank_pos (by
    rw [Algebra.IsQuadraticExtension.finrank_eq_two F E]; decide)
  have : FiniteDimensional F B := Module.Finite.trans E B
  cases subsingleton_or_nontrivial R with
  | inl h =>
    let := h
    have := Module.subsingleton R (R ⊗[F] B)
    exact Subsingleton.elim x y
  | inr h =>
    let := h
    let q := (tensorQuotient F E B R).toLinearMap
    let p : R ⊗[F] B →ₗ[R] (R ⊗[E] B) × (R ⊗[E] B) :=
      q.prod (q ∘ₗ (τ.baseChange R).toLinearMap)
    have hp : Function.Surjective p := by
      rintro ⟨a, b⟩
      obtain ⟨z, ha, hb⟩ := split_surjective_over_center τ hτ a b
      exact ⟨z, Prod.ext ha hb⟩
    have hrank : Module.finrank R (R ⊗[F] B) ≤
        Module.finrank R ((R ⊗[E] B) × (R ⊗[E] B)) := by
      rw [Module.finrank_prod, Module.finrank_baseChange, Module.finrank_baseChange,
        ← Module.finrank_mul_finrank F E B, Algebra.IsQuadraticExtension.finrank_eq_two F E,
        two_mul]
    exact (OrzechProperty.bijective_of_surjective_of_finrank_le p hp hrank).injective
      (Prod.ext h₁ h₂)

variable [Algebra.IsCentral E B] [IsSimpleRing B]

private theorem relativeNorm_eq_one_iff (x : (R ⊗[F] B)ˣ) (hx : x ∈ unitaryPoints τ R) :
    relativeNorm F E B R x = 1 ↔
      reducedNormUnits E B R (Units.map (tensorQuotient F E B R).toMonoidHom x) = 1 := by
  let φ := IsScalarTower.toAlgHom F E R
  have hπ (z : (R ⊗[F] B)ˣ) :
      HermitianMatrix.tensorProj F E φ (relativeNorm F E B R z : E ⊗[F] R) =
        (reducedNormUnits E B R (Units.map (tensorQuotient F E B R).toMonoidHom z) : R) :=
    tensorProj_relativeNorm_eq_reducedNorm R z
  constructor
  · intro hn
    apply Units.ext
    simp only [← hπ, hn, Units.val_one, map_one]
  · intro hn
    apply Units.ext
    apply HermitianMatrix.tensorProj_injective₂ F E φ
    · simp only [hπ, hn, Units.val_one, map_one]
    · have hconj :
          QuasiSplitUnitary.scalarConjugation R (conjugation F E)
            (relativeNorm F E B R x : E ⊗[F] R) =
              (relativeNorm F E B R (involutionUnits τ R x) : E ⊗[F] R) := by
        rw [relativeNorm_val, relativeNorm_val, involutionUnits_val,
          relativeReducedNorm_involution τ hτ]
        generalize reducedNorm E B (E ⊗[F] R) (tensorEquiv F E B R ↑x) = z
        induction z using TensorProduct.inductionOn with
        | tmul e r => simp
        | add z w hz hw => simp only [map_add, hz, hw]
      have hi : reducedNormUnits E B R (Units.map (tensorQuotient F E B R).toMonoidHom x⁻¹) =
          1 := by
        rw [map_inv, map_inv, hn, inv_one]
      simp only [HermitianMatrix.tensorProj_scalarConjugation, hconj,
        involutionUnits_eq_inv τ hx, hπ, hi, Units.val_one, map_one]

/-- Over a coefficient algebra of the center, projection to the first tensor factor
identifies special unitary points with reduced-norm-one units. -/
def specialUnitaryEquivReducedNormOne (R : Type u) [CommRing R]
    [Algebra F R] [Algebra E R] [IsScalarTower F E R] :
    specialUnitaryPoints E τ R ≃* reducedNormOne E B R := by
  let q := tensorQuotient F E B R
  let f : specialUnitaryPoints E τ R →* reducedNormOne E B R :=
    ((Units.map q.toMonoidHom).comp (specialUnitaryPoints E τ R).subtype).codRestrict _
      (fun x => (relativeNorm_eq_one_iff τ hτ x.val x.property.1).mp x.property.2)
  apply MulEquiv.ofBijective f
  constructor
  · intro x y h
    have hq : Units.map q.toMonoidHom x.val = Units.map q.toMonoidHom y.val :=
      congrArg Subtype.val h
    apply Subtype.ext
    apply Units.ext
    apply split_injective_over_center τ hτ
    · exact congrArg Units.val hq
    · change q (involutionUnits τ R x.val : R ⊗[F] B) =
        q (involutionUnits τ R y.val : R ⊗[F] B)
      rw [involutionUnits_eq_inv τ x.property.1, involutionUnits_eq_inv τ y.property.1]
      have hinv : Units.map q.toMonoidHom x.val⁻¹ = Units.map q.toMonoidHom y.val⁻¹ := by
        rw [map_inv, map_inv, hq]
      exact congrArg Units.val hinv
  · intro u
    obtain ⟨y, hy₁, hy₂⟩ :=
      split_surjective_over_center τ hτ (u.val : R ⊗[E] B) (↑u.val⁻¹)
    have hright : y * τ.baseChange R y = 1 := by
      apply split_injective_over_center τ hτ
      · rw [map_mul, hy₁, hy₂, Units.mul_inv, map_one]
      · rw [FirstKindInvolution.map_mul, FirstKindInvolution.apply_apply,
          FirstKindInvolution.map_one, map_mul, hy₁, hy₂, Units.mul_inv, map_one]
    have hleft : τ.baseChange R y * y = 1 := by
      apply split_injective_over_center τ hτ
      · rw [map_mul, hy₁, hy₂, Units.inv_mul, map_one]
      · rw [FirstKindInvolution.map_mul, FirstKindInvolution.apply_apply,
          FirstKindInvolution.map_one, map_mul, hy₁, hy₂, Units.inv_mul, map_one]
    let x : (R ⊗[F] B)ˣ := ⟨y, τ.baseChange R y, hright, hleft⟩
    have hx : Units.map q.toMonoidHom x = u.val := Units.ext hy₁
    refine ⟨⟨x, hright, (relativeNorm_eq_one_iff τ hτ x hright).mpr ?_⟩, Subtype.ext hx⟩
    rw [hx]
    exact u.property

@[simp] theorem specialUnitaryEquivReducedNormOne_val (x : specialUnitaryPoints E τ R) :
    ((specialUnitaryEquivReducedNormOne τ hτ R x).val : R ⊗[E] B) =
      tensorQuotient F E B R x.val := rfl

end Langlands.CentralSimple.UnitaryPoints

namespace Langlands.GroupScheme.UnitaryAlgebra

open CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.CentralSimple Langlands.CentralSimple.UnitaryPoints
open Langlands.GroupScheme.Quaternionic Langlands.GroupScheme.SU3Root

variable {F E B : Type u} [Field F] [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
  [Ring B] [Algebra E B] [Algebra F B] [IsScalarTower F E B]
  [FiniteDimensional E B] [Algebra.IsCentral E B] [IsSimpleRing B]
  [FiniteDimensional F E] [FiniteDimensional F B]

variable (F E) in
/-- The extension of the base from the fixed field to the center. -/
abbrev centerBaseMap : Spec (CommRingCat.of E) ⟶ Spec (CommRingCat.of F) :=
  Spec.map (CommRingCat.ofHom (algebraMap F E))

private abbrev sections (T : Over (Spec (CommRingCat.of E))) : CommAlgCat (CommRingCat.of F) :=
  ((algΓ (CommRingCat.of F)).obj ((Over.map (centerBaseMap F E)).obj T)).unop

local instance sectionsAlgebra (T : Over (Spec (CommRingCat.of E))) :
    Algebra E (sections (F := F) T) :=
  inferInstanceAs (Algebra E ((algΓ (CommRingCat.of E)).obj T).unop)

local instance sectionsScalarTower (T : Over (Spec (CommRingCat.of E))) :
    IsScalarTower F E (sections (F := F) T) := by
  apply IsScalarTower.of_algebraMap_eq'
  apply RingHom.ext
  intro r
  change (T.hom ≫ centerBaseMap F E).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of F)).inv r) =
    T.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of E)).inv (algebraMap F E r))
  rw [Scheme.Hom.comp_appTop]
  exact congrArg T.hom.appTop
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (algebraMap F E))) r).symm

variable (τ : FirstKindInvolution F B)
  (hτ : ∀ e : E, τ (algebraMap E B e) = algebraMap E B (conjugation F E e))

set_option backward.isDefEq.respectTransparency false in
private def centerBasePointsEquiv (T : Over (Spec (CommRingCat.of E))) :
    (T ⟶ ((baseChange (centerBaseMap F E)).obj (groupScheme E τ)).X) ≃*
      reducedNormOne E B ((algΓ (CommRingCat.of E)).obj T).unop :=
  (baseChangePointsEquiv (centerBaseMap F E) (groupScheme E τ) T).trans
    ((pointsEquiv E τ ((Over.map (centerBaseMap F E)).obj T)).trans
      (specialUnitaryEquivReducedNormOne τ hτ (sections (F := F) T)))

set_option backward.isDefEq.respectTransparency false in
private theorem centerBasePointsEquiv_naturality
    {T T' : Over (Spec (CommRingCat.of E))} (a : T' ⟶ T)
    (x : T ⟶ ((baseChange (centerBaseMap F E)).obj (groupScheme E τ)).X) :
    centerBasePointsEquiv τ hτ T' (a ≫ x) =
      CentralSimpleUnits.normOneUnitsRestrict E B a (centerBasePointsEquiv τ hτ T x) := by
  simp only [centerBasePointsEquiv, MulEquiv.trans_apply, baseChangePointsEquiv_naturality,
    pointsEquiv_naturality]
  apply Subtype.ext
  apply Units.ext
  exact tensorQuotient_naturality (R := sections (F := F) T) (S := sections (F := F) T')
    (((algΓ (CommRingCat.of E)).map a).unop.hom) _

/-- Over its center, the special unitary scheme is the reduced-norm-one scheme. -/
def centerBaseChangeIso :
    (baseChange (centerBaseMap F E)).obj (groupScheme E τ) ≅
      CentralSimpleUnits.normOne E B :=
  isoOfPointModels (fun T => reducedNormOne E B ((algΓ (CommRingCat.of E)).obj T).unop)
    (fun a => CentralSimpleUnits.normOneUnitsRestrict E B a)
    (centerBasePointsEquiv τ hτ)
    (CentralSimpleUnits.normOnePointsEquiv E B)
    (centerBasePointsEquiv_naturality τ hτ)
    (fun a y => CentralSimpleUnits.normOnePointsEquiv_naturality E B a y)

include hτ in
/-- The special unitary scheme of a quadratic extension is connected reductive. -/
theorem isConnectedReductive_of_secondKind : IsConnectedReductive (groupScheme E τ) := by
  let L := finiteGaloisSplittingField E B
  let i : Fin (reducedDegree E B) := ⟨0, reducedDegree_pos E B⟩
  have hnorm : IsConnectedReductive (CentralSimpleUnits.normOne E B) :=
    IsConnectedReductive.of_fieldExtension (K := L) <|
      IsConnectedReductive.of_iso (CentralSimpleUnits.Splitting.splittingIso E B
        (finiteGaloisSplittingChart E B)) (SpecialLinear.isConnectedReductive L _ i)
  exact IsConnectedReductive.of_fieldExtension (K := E)
    (IsConnectedReductive.of_iso (centerBaseChangeIso τ hτ) hnorm)

end Langlands.GroupScheme.UnitaryAlgebra
