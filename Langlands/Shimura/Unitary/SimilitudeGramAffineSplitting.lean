import Langlands.AbelianScheme.AlgClosedIsogenyPointLifting
import Langlands.GroupScheme.Rational.FiniteGaloisCocycleValues
import Langlands.GroupScheme.Rational.NumberFieldHasseInflation
import Langlands.GroupScheme.SmoothProducts
import Langlands.Shimura.Unitary.SimilitudeGramCocycle
import Langlands.Shimura.Unitary.SimilitudeGramDescent

/-! # Affine Gram splittings and Galois descent -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry Opposite
open Langlands.GroupScheme
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj TensorProduct

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.AlgebraInvolution.SchemeModel

variable {k A : Type} [Field k] [Ring A] [Algebra k A] {d : ℕ}
  (b : Module.Basis (Fin d) k A) (σ : AlgebraInvolution k A)

local notation "S" => Spec (CommRingCat.of k)
local notation "B" => 𝟙_ (Over S)
local notation "V" => (FiniteAlgebraUnits.groupScheme b).X
local notation "H" => (gramActingGroup b).X
local notation "G" => groupScheme b σ
local notation "act" => (gramAction b σ).act
local notation "C₀" => CommAlgCat.of k k
local notation "Test(" C ")" => (algSpec (CommRingCat.of k)).obj (op C)

private def unitOver (C : CommAlgCat k) : Aˣ →* (C ⊗[k] A)ˣ :=
  Units.map (Algebra.TensorProduct.includeRight : A →ₐ[k] C ⊗[k] A).toMonoidHom

private def baseTestIso : Test(C₀) ≅ B := ringTestSelfIso k

/-- Regard a Gram unit over the base field as a section of the algebra-unit scheme. -/
def gramUnitPoint (m : Aˣ) : B ⟶ V :=
  (baseTestIso (k := k)).inv ≫ (FiniteAlgebraUnits.affinePointsEquiv b C₀).symm (unitOver C₀ m)

theorem gramUnitPoint_affine (C : CommAlgCat k) (m : Aˣ) :
    FiniteAlgebraUnits.affinePointsEquiv b C (toUnit (Test(C)) ≫ gramUnitPoint b m) =
      unitOver C m := by
  let f : C₀ ⟶ C := CommAlgCat.ofHom (Algebra.ofId k C)
  have hr : toUnit (Test(C)) =
      (algSpec (CommRingCat.of k)).map f.op ≫ (baseTestIso (k := k)).hom :=
    Subsingleton.elim _ _
  rw [hr, Category.assoc, gramUnitPoint, Iso.hom_inv_id_assoc,
    FiniteAlgebraUnits.affinePointsEquiv_naturality, MulEquiv.apply_symm_apply]
  apply Units.ext
  change Algebra.TensorProduct.map f.hom (AlgHom.id k A) ((1 : k) ⊗ₜ[k] (m : A)) = _
  rw [Algebra.TensorProduct.map_tmul, _root_.map_one]
  rfl

/-- The unit and multiplier in the tensor Gram equation give a splitting
on the corresponding affine test. -/
def gramSplittingOfTensorGram (C : CommAlgCat k) (m : Aˣ)
    (p : (C ⊗[k] A)ˣ) (a : Cˣ)
    (h : (1 : C) ⊗ₜ[k] (m : A) =
      (p⁻¹ * (σ.baseChange C).units p⁻¹ * scalarUnits a : (C ⊗[k] A)ˣ)) :
    GramSplitting b σ (gramUnitPoint b m) (Test(C)) where
  point := (gramActingAffinePoints b C).symm (p, a)
  trivializes := by
    apply (FiniteAlgebraUnits.affinePointsEquiv b C).injective
    have hu : unitOver C m = p⁻¹ * (σ.baseChange C).units p⁻¹ * scalarUnits a := Units.ext h
    rw [gramAction_affine, gramUnitPoint_affine, MulEquiv.apply_symm_apply, _root_.map_one,
      gramTransform_eq, hu]
    change p * (p⁻¹ * (σ.baseChange C).units p⁻¹ * scalarUnits a) *
      (σ.baseChange C).units p * (scalarUnits a)⁻¹ = 1
    rw [units_inv, ← mul_assoc, mul_inv_cancel_left, mul_assoc ((σ.baseChange C).units p)⁻¹,
      (scalarUnits_commute a ((σ.baseChange C).units p)).eq]
    group

theorem gramSplitting_of_gram_factor (C : CommAlgCat k) (m : Aˣ)
    (x : (C ⊗[k] A)ˣ) (c : Cˣ)
    (h : (1 : C) ⊗ₜ[k] (m : A) =
      (x : C ⊗[k] A) * (σ.baseChange C) x * algebraMap C (C ⊗[k] A) (c : C)) :
    Nonempty (GramSplitting b σ (gramUnitPoint b m) (Test(C))) :=
  ⟨gramSplittingOfTensorGram b σ C m x⁻¹ c (by rw [inv_inv]; exact h)⟩

section Galois

variable {L : Type} [Field L] [Algebra k L] [FiniteDimensional k L] [IsGalois k L]
  {ξ : Cocycle (groupScheme b σ) (GaloisCocycle.cover k L)}

/-- The Hilbert 90 primitives of a finite Galois cocycle split its
descended Gram unit. -/
def SimilitudeGramDescent.gramSplitting (q : SimilitudeGramDescent b σ ξ) :
    GramSplitting b σ (gramUnitPoint b q.gram) (GaloisCocycle.cover k L) :=
  gramSplittingOfTensorGram b σ (CommAlgCat.of k L) q.gram q.primitive
    q.multiplierPrimitive q.tensor_gram

theorem SimilitudeGramDescent.cohomologous_splitting (q : SimilitudeGramDescent b σ ξ) :
    ξ.Cohomologous (q.gramSplitting b σ).cocycle := by
  apply Cocycle.cohomologous_of_toFun_eq
  apply Cocycle.toFun_eq_of_galois_eq
  intro s
  let C := CommAlgCat.of k L
  let j : (G).X ⟶ H := (gramStabilizer b σ).hom.hom
  apply (cancel_mono j).mp
  apply (gramActingAffinePoints b C).injective
  change gramActingAffinePoints b C (GaloisCocycle.value ξ s ≫ j) =
    gramActingAffinePoints b C ((q.gramSplitting b σ).cocycle.toFun (𝟙 _)
      ((algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom s.toAlgHom).op) ≫ j)
  rw [gramStabilizer_affinePoints, GramSplitting.cocycle_points, Category.id_comp,
    _root_.map_mul, map_inv, gramActingAffinePoints_naturality]
  simp only [C, SimilitudeGramDescent.gramSplitting, gramSplittingOfTensorGram,
    MulEquiv.apply_symm_apply]
  exact Prod.ext (q.unit_coboundary s) (q.multiplier_coboundary s)

end Galois

/-- If a Gram unit splits over a field extension, the affine scheme of
splittings has a point over the algebraic closure. -/
theorem gramSplitting_algebraicClosure {L : Type} [Field L] [Algebra k L] (m : B ⟶ V)
    (x : GramSplitting b σ m (GaloisCocycle.cover k L)) :
    Nonempty (GramSplitting b σ m (GaloisCocycle.cover k (AlgebraicClosure k))) := by
  let f : H ⟶ V := act (𝟙 H) (toUnit H ≫ m)
  let e : B ⟶ V := 1
  let T : Scheme := pullback f.left e.left
  let p : T ⟶ S := pullback.snd f.left e.left
  have hs : Smooth (H).hom := GroupScheme.smooth_tensor _ _ inferInstance (GroupScheme.smooth_gm S)
  let : LocallyOfFiniteType (H).hom := inferInstance
  let : LocallyOfFiniteType (f.left ≫ (V).hom) :=
    (Over.w f).symm ▸ inferInstanceAs (LocallyOfFiniteType (H).hom)
  let : LocallyOfFiniteType f.left := locallyOfFiniteType_of_comp f.left (V).hom
  let : LocallyOfFiniteType p := inferInstanceAs (LocallyOfFiniteType (pullback.snd f.left e.left))
  have lift_triv {Z : Over S} (q : Z ⟶ H) :
      q ≫ f = act q (toUnit Z ≫ m) := by
    rw [PointwiseSchemeAction.naturality, Category.comp_id, comp_toUnit_assoc]
  have hpt : x.point ≫ f = toUnit _ ≫ e := by
    rw [lift_triv, x.trivializes]
    exact (MonObj.comp_one _).symm
  let u := pullback.lift x.point.left (GaloisCocycle.cover k L).hom
    (congrArg (fun z => z.left) hpt)
  have hsurj : Surjective p := ⟨fun z => ⟨u (IsLocalRing.closedPoint L), Subsingleton.elim _ _⟩⟩
  obtain ⟨v, hv⟩ :=
    Langlands.exists_point_lift_of_locallyOfFiniteType_surjective p
      (GaloisCocycle.cover k (AlgebraicClosure k)).hom
  have hπ : pullback.fst f.left e.left ≫ (H).hom = p := by
    rw [← Over.w f, ← Category.assoc, pullback.condition, Category.assoc, Over.w e]
    exact Category.comp_id _
  let w : GaloisCocycle.cover k (AlgebraicClosure k) ⟶ H :=
    Over.homMk (v ≫ pullback.fst f.left e.left) (by
      rw [Category.assoc, hπ, hv])
  refine ⟨⟨w, ?_⟩⟩
  rw [← lift_triv]
  apply Over.OverMorphism.ext
  change (v ≫ pullback.fst f.left e.left) ≫ f.left =
    (GaloisCocycle.cover k (AlgebraicClosure k)).hom ≫ e.left
  rw [Category.assoc, pullback.condition, ← Category.assoc, hv]

private theorem unitOver_base_bijective :
    Function.Bijective (unitOver (A := A) C₀) := by
  let e := (Units.mapEquiv (Algebra.TensorProduct.lid k A).toMulEquiv).symm
  exact e.bijective

private theorem unitOver_base_transform (q : Aˣ × kˣ) (m : Aˣ) :
    unitOver C₀ (σ.gramTransform q m) =
      (σ.baseChange k).gramTransform (unitOver C₀ q.1, q.2) (unitOver C₀ m) := by
  have hi : unitOver C₀ (σ.units q.1) = (σ.baseChange k).units (unitOver C₀ q.1) :=
    Units.ext (σ.baseChange_tmul k (1 : k) q.1.val).symm
  have hc : unitOver C₀ (scalarUnits (A := A) q.2) =
      scalarUnits (A := k ⊗[k] A) q.2 := by
    apply Units.ext
    apply (Algebra.TensorProduct.lid k A).injective
    change (Algebra.TensorProduct.lid k A) ((1 : k) ⊗ₜ[k] algebraMap k A (q.2 : k)) =
      (Algebra.TensorProduct.lid k A) ((q.2 : k) ⊗ₜ[k] (1 : A))
    simp [Algebra.smul_def]
  simp only [gramTransform_eq, _root_.map_mul, map_inv, hi, hc]

/-- Congruence of two base Gram points under a base scheme point is
congruence of their underlying units by an algebra unit and a scalar. -/
theorem exists_gramAction_base_iff (m n : Aˣ) :
    (∃ h : B ⟶ H, act h (gramUnitPoint b m) = gramUnitPoint b n) ↔
      ∃ q : Aˣ × kˣ, σ.gramTransform q m = n := by
  let e := baseTestIso (k := k)
  have he : e.hom = toUnit (Test(C₀)) := Subsingleton.elim _ _
  have hf (h : B ⟶ H) :
      FiniteAlgebraUnits.affinePointsEquiv b C₀ (e.hom ≫ act h (gramUnitPoint b m)) =
        (σ.baseChange k).gramTransform (gramActingAffinePoints b C₀ (e.hom ≫ h))
          (unitOver C₀ m) := by
    rw [PointwiseSchemeAction.naturality, gramAction_affine]
    rw [he, gramUnitPoint_affine]
  constructor
  · rintro ⟨h, hh⟩
    let w := gramActingAffinePoints b C₀ (e.hom ≫ h)
    obtain ⟨q, hq⟩ := unitOver_base_bijective (k := k) (A := A) |>.2 w.1
    refine ⟨(q, w.2), (unitOver_base_bijective (k := k) (A := A)).1 ?_⟩
    rw [unitOver_base_transform]
    change (σ.baseChange k).gramTransform (unitOver C₀ q, w.2) (unitOver C₀ m) = _
    rw [hq, Prod.eta, ← hf, hh, he, gramUnitPoint_affine]
  · rintro ⟨q, hq⟩
    let h₀ := (gramActingAffinePoints b C₀).symm (unitOver C₀ q.1, q.2)
    refine ⟨e.inv ≫ h₀, (cancel_epi e.hom).mp ?_⟩
    apply (FiniteAlgebraUnits.affinePointsEquiv b C₀).injective
    rw [hf, Iso.hom_inv_id_assoc, he, gramUnitPoint_affine]
    change (σ.baseChange k).gramTransform ((gramActingAffinePoints b C₀) h₀)
      (unitOver C₀ m) = _
    rw [show gramActingAffinePoints b C₀ h₀ = _ from MulEquiv.apply_symm_apply _ _,
      ← unitOver_base_transform, hq]

end Langlands.Shimura.AlgebraInvolution.SchemeModel
