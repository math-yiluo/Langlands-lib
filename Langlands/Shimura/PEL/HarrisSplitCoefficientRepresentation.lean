import Langlands.GroupScheme.GeneralLinearProduct
import Langlands.GroupScheme.IntegralModel.Multiplicative
import Langlands.GroupScheme.MatrixRepresentation.RationalIrreducibility
import Langlands.GroupScheme.ProductProperties
import Langlands.Representation.Filtration.CentralEigenspaceSplitting
import Langlands.Representation.Induction.OpenNormalRestrictionSemisimple
import Langlands.Shimura.PEL.HarrisEllipticCoefficientTrace
import Langlands.Shimura.Unitary.ComplexGroupPoints
import Langlands.Shimura.Unitary.RationalScalarExtension

/-! # Matrix realization of the Harris algebraic coefficients -/

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Algebra NumberField Matrix Module
open scoped CategoryTheory.MonObj Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w a

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W] {m : ℕ}
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)
  (b : Basis (Fin m) L W)

local notation "σ" => D.rationalInvolution
local notation "σL" => (σ).baseChange L
local notation "I" => (E →+* ℝ)
local notation "B" => Spec (CommRingCat.of ℂ)
local notation "Γc" => AlgebraInvolution.complexTestAlgebra
local notation "V" => (ℂ ⊗[L] W)

omit [Algebra ℚ L] [Algebra L ℂ] in
private theorem baseChange_repr_rTensor {S T : Type}
    [CommRing S] [Algebra L S] [CommRing T] [Algebra L T]
    (f : S →ₐ[L] T) (x : S ⊗[L] W) (i : Fin m) :
    (b.baseChange T).repr (f.toLinearMap.rTensor W x) i =
      f ((b.baseChange S).repr x i) := by
  induction x using TensorProduct.inductionOn with
  | tmul s w => simp [Algebra.smul_def]
  | add x y hx hy => simp [hx, hy]

private def coefficientMatrix (S : Type) [CommRing S] [Algebra L S] :
    AlgebraInvolution.Points σL S →* GL (Fin m) S :=
  (Units.map (LinearMap.toMatrixAlgEquiv (b.baseChange S)).toMonoidHom).comp
    (((LinearMap.GeneralLinearGroup.generalLinearEquiv S (S ⊗[L] W)).symm.toMonoidHom).comp
      (ρ.act S))

omit [IsScalarTower E F A] [Algebra L ℂ] in
private theorem coefficientMatrix_naturality {S T : Type}
    [CommRing S] [Algebra L S] [CommRing T] [Algebra L T]
    (f : S →ₐ[L] T) (g : AlgebraInvolution.Points σL S) :
    coefficientMatrix D ρ b T ((σL).pointsMap f g) =
      Matrix.GeneralLinearGroup.map f.toRingHom (coefficientMatrix D ρ b S g) := by
  apply Units.ext
  ext i j
  simp only [Matrix.GeneralLinearGroup.map_apply]
  change LinearMap.toMatrixAlgEquiv (b.baseChange T)
      ((ρ.act T ((σL).pointsMap f g)).toLinearMap) i j =
    f (LinearMap.toMatrixAlgEquiv (b.baseChange S) (ρ.act S g).toLinearMap i j)
  simp only [LinearMap.toMatrixAlgEquiv_apply]
  have hb : f.toLinearMap.rTensor W (b.baseChange S j) = b.baseChange T j := by simp
  have he := ρ.naturality f g (b.baseChange S j)
  rw [hb] at he
  exact (congrArg (fun x => (b.baseChange T).repr x i) he).trans
    (baseChange_repr_rTensor b f _ i)

variable (place : (E →+* ℝ) ≃ Fin (Nat.card (E →+* ℝ)))

/-- The split group over `ℂ`, with one general linear factor per real place and a multiplier. -/
abbrev harrisSplitGroup :=
  GroupScheme.GeneralLinearProduct.groupScheme n (Fin (Nat.card I)) (CommRingCat.of ℂ)

local notation "Split" => harrisSplitGroup (E := E) (n := n)

include C place in
private def splitPoint (S : Type) [CommRing S] [Algebra ℂ S] [Algebra ℝ S]
    [IsScalarTower ℝ ℂ S] [Algebra ℚ S] [IsScalarTower ℚ ℝ S] :
    ((Fin (Nat.card I) → GL (Fin n) S) × Sˣ) ≃* AlgebraInvolution.Points σ S := by
  change _ ≃* ((σ).baseChange S).similitudes
  exact ((MulEquiv.arrowCongr place.symm (MulEquiv.refl (GL (Fin n) S))).prodCongr
    (MulEquiv.refl Sˣ)).trans (C.scalarGroupSplitting D.totallyRealBasis S).symm

include C place in
private theorem splitPoint_naturality {S T : Type} [CommRing S] [CommRing T]
    [Algebra ℂ S] [Algebra ℂ T] [Algebra ℝ S] [Algebra ℝ T]
    [IsScalarTower ℝ ℂ S] [IsScalarTower ℝ ℂ T]
    [Algebra ℚ S] [Algebra ℚ T] [IsScalarTower ℚ ℝ S] [IsScalarTower ℚ ℝ T]
    (f : S →ₐ[ℂ] T) (g : (Fin (Nat.card I) → GL (Fin n) S) × Sˣ) :
    (σ).pointsMap ((f.restrictScalars ℝ).restrictScalars ℚ) (splitPoint D C place S g) =
      splitPoint D C place T
        ((fun i => Matrix.GeneralLinearGroup.map f.toRingHom (g.1 i)),
          Units.map f.toRingHom.toMonoidHom g.2) := by
  let eS := C.scalarGroupSplitting D.totallyRealBasis S
  let eT := C.scalarGroupSplitting D.totallyRealBasis T
  change (σ).pointsMap ((f.restrictScalars ℝ).restrictScalars ℚ)
      (eS.symm ((fun τ => g.1 (place τ)), g.2)) =
    eT.symm ((fun τ => Matrix.GeneralLinearGroup.map f.toRingHom (g.1 (place τ))),
      Units.map f.toRingHom.toMonoidHom g.2)
  apply eT.eq_symm_apply.mpr
  let z := ((fun τ => g.1 (place τ)), g.2)
  change eT ((σ).baseChangeMap (CommAlgCat.ofHom ((f.restrictScalars ℝ).restrictScalars ℚ))
    (eS.symm z)) = _
  calc
    _ = ComplexMatrix.splitGroupMap n I f.toRingHom (eS (eS.symm z)) :=
      C.scalarGroupSplitting_natural D.totallyRealBasis f (eS.symm z)
    _ = _ := by rw [eS.apply_symm_apply]; rfl

include C place in
private def splitCoefficientMatrix (S : Type) [CommRing S] [Algebra ℂ S] [Algebra ℝ S]
    [IsScalarTower ℝ ℂ S] [Algebra ℚ S] [IsScalarTower ℚ ℝ S] [Algebra L S] :
    ((Fin (Nat.card I) → GL (Fin n) S) × Sˣ) →* GL (Fin m) S :=
  (coefficientMatrix D ρ b S).comp
    (((σ).towerPoints L S).comp (splitPoint D C place S).toMonoidHom)

include C place in
private theorem splitCoefficientMatrix_naturality {S T : Type}
    [CommRing S] [CommRing T] [Algebra ℂ S] [Algebra ℂ T]
    [Algebra ℝ S] [Algebra ℝ T] [IsScalarTower ℝ ℂ S] [IsScalarTower ℝ ℂ T]
    [Algebra ℚ S] [Algebra ℚ T] [IsScalarTower ℚ ℝ S] [IsScalarTower ℚ ℝ T]
    [Algebra L S] [Algebra L T] [IsScalarTower L ℂ S] [IsScalarTower L ℂ T]
    [IsScalarTower ℚ L S] [IsScalarTower ℚ L T]
    (f : S →ₐ[ℂ] T) (g : (Fin (Nat.card I) → GL (Fin n) S) × Sˣ) :
    splitCoefficientMatrix D C ρ b place T
      ((fun i => Matrix.GeneralLinearGroup.map f.toRingHom (g.1 i)),
        Units.map f.toRingHom.toMonoidHom g.2) =
      Matrix.GeneralLinearGroup.map f.toRingHom (splitCoefficientMatrix D C ρ b place S g) := by
  have hf : ((f.restrictScalars L).restrictScalars ℚ) =
      (f.restrictScalars ℝ).restrictScalars ℚ := AlgHom.ext fun _ => rfl
  simp only [splitCoefficientMatrix, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [← splitPoint_naturality D C place f, ← hf,
    AlgebraInvolution.towerPoints_naturality, coefficientMatrix_naturality]
  rfl

local instance (T : Over B) : Algebra ℚ (Γc T) :=
  Algebra.compHom (Γc T) (algebraMap ℚ ℝ)

local instance (T : Over B) : IsScalarTower ℚ ℝ (Γc T) :=
  IsScalarTower.of_algebraMap_eq' rfl

local instance (T : Over B) : Algebra L (Γc T) :=
  Algebra.compHom (Γc T) (algebraMap L ℂ)

local instance (T : Over B) : IsScalarTower L ℂ (Γc T) :=
  IsScalarTower.of_algebraMap_eq' rfl

local instance (T : Over B) : IsScalarTower ℚ L (Γc T) :=
  IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)

include C place in
private def splitCoefficientSchemePoints (T : Over B) :
    (T ⟶ (Split).X) →*
      (T ⟶ (GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of ℂ)).X) :=
  (GroupScheme.GeneralLinear.pointsEquiv (Fin m) (CommRingCat.of ℂ) T).symm.toMonoidHom.comp
    ((splitCoefficientMatrix D C ρ b place (Γc T)).comp
      (GroupScheme.GeneralLinearProduct.pointsEquiv n (Fin (Nat.card I))
        (CommRingCat.of ℂ) T).toMonoidHom)

private theorem splitCoefficientSchemePoints_coordinates (T : Over B)
    (x : T ⟶ (Split).X) :
    GroupScheme.GeneralLinear.pointsEquiv (Fin m) (CommRingCat.of ℂ) T
      (splitCoefficientSchemePoints D C ρ b place T x) =
    splitCoefficientMatrix D C ρ b place (Γc T)
      (GroupScheme.GeneralLinearProduct.pointsEquiv n (Fin (Nat.card I)) (CommRingCat.of ℂ) T x) :=
  (GroupScheme.GeneralLinear.pointsEquiv (Fin m) (CommRingCat.of ℂ) T).apply_symm_apply _

include C place in
private theorem splitCoefficientSchemePoints_naturality {T T' : Over B} (f : T' ⟶ T)
    (x : T ⟶ (Split).X) :
    splitCoefficientSchemePoints D C ρ b place T' (f ≫ x) =
      f ≫ splitCoefficientSchemePoints D C ρ b place T x := by
  apply (GroupScheme.GeneralLinear.pointsEquiv (Fin m) (CommRingCat.of ℂ) T').injective
  rw [GroupScheme.GeneralLinear.pointsEquiv_naturality, splitCoefficientSchemePoints_coordinates,
    splitCoefficientSchemePoints_coordinates, GroupScheme.GeneralLinearProduct.pointsEquiv_naturality]
  exact splitCoefficientMatrix_naturality D C ρ b place
    (AlgebraInvolution.complexTestAlgebraMap f) _

include C place in
/-- The algebraic coefficient action, in coordinates, on the complex split group scheme. -/
def harrisSplitCoefficientRepresentation :
    GroupScheme.MatrixRepresentation Split (Fin m) :=
  GroupScheme.homOfPoints (splitCoefficientSchemePoints D C ρ b place)
    (splitCoefficientSchemePoints_naturality D C ρ b place)

/-- The split coordinates of an affine point, expressed over the test algebra. -/
def harrisSplitAffinePointCoordinates (S : CommAlgCat (CommRingCat.of ℂ)) :
    ((algSpec _).obj (op S) ⟶ (Split).X) ≃*
      ((Fin (Nat.card I) → GL (Fin n) S) × Sˣ) :=
  let e := GroupScheme.Corepresented.affineSectionsAlgEquiv S
  (GroupScheme.GeneralLinearProduct.pointsEquiv n (Fin (Nat.card I))
    (CommRingCat.of ℂ) ((algSpec _).obj (op S))).trans
    ((MulEquiv.piCongrRight fun _ =>
      Units.mapEquiv (e.toRingEquiv.mapMatrix (m := Fin n)).toMulEquiv).prodCongr
      (Units.mapEquiv e.toRingEquiv.toMulEquiv))

set_option maxRecDepth 1024 in
include C place in
/-- The matrix action on an affine test is the actual coefficient action in
the basis extended to that test algebra. -/
theorem harrisSplitCoefficientRepresentation_affineMatrix_mulVec
    (S : Type) [CommRing S] [Algebra ℂ S] [Algebra ℝ S] [IsScalarTower ℝ ℂ S]
    [Algebra ℚ S] [IsScalarTower ℚ ℝ S] [Algebra L S] [IsScalarTower L ℂ S]
    [IsScalarTower ℚ L S]
    (x : (algSpec (CommRingCat.of ℂ)).obj (op (CommAlgCat.of (CommRingCat.of ℂ) S)) ⟶
      (Split).X) (y : S ⊗[L] W) :
    let g := harrisSplitAffinePointCoordinates (E := E) (n := n) _ x
    (((harrisSplitCoefficientRepresentation D C ρ b place).affineMatrix _ x :
        GL (Fin m) S) : Matrix (Fin m) (Fin m) S) *ᵥ (b.baseChange S).repr y =
      (b.baseChange S).repr
        (ρ.act S ((σ).towerPoints L S ((C.scalarGroupSplitting D.totallyRealBasis S).symm
          ((fun τ => g.1 (place τ)), g.2))) y) := by
  let K := CommAlgCat.of (CommRingCat.of ℂ) S
  let T := (algSpec _).obj (op K)
  let e : Γc T ≃ₐ[ℂ] S := GroupScheme.Corepresented.affineSectionsAlgEquiv K
  let r := harrisSplitCoefficientRepresentation D C ρ b place
  let g := harrisSplitAffinePointCoordinates (E := E) (n := n) K x
  have hr : r.affineMatrix K x =
      Matrix.GeneralLinearGroup.map e.toAlgHom.toRingHom (r.pointMatrix T x) := by
    rw [r.pointMatrix_eq_affineMatrix]
    symm
    apply Units.ext
    ext i j
    change e (e.symm ((r.affineMatrix K x : Matrix (Fin m) (Fin m) S) i j)) = _
    exact e.apply_symm_apply _
  change (r.affineMatrix K x : Matrix (Fin m) (Fin m) S) *ᵥ (b.baseChange S).repr y = _
  have hm : r.affineMatrix K x = splitCoefficientMatrix D C ρ b place S g := by
    rw [hr]
    dsimp only [r]
    rw [GroupScheme.MatrixRepresentation.pointMatrix_apply, harrisSplitCoefficientRepresentation,
      GroupScheme.comp_homOfPoints, splitCoefficientSchemePoints_coordinates]
    exact (splitCoefficientMatrix_naturality D C ρ b place e.toAlgHom _).symm
  rw [hm]
  let f := (ρ.act S ((σ).towerPoints L S ((C.scalarGroupSplitting D.totallyRealBasis S).symm
    ((fun τ => g.1 (place τ)), g.2)))).toLinearMap
  change LinearMap.toMatrix (b.baseChange S) (b.baseChange S) f *ᵥ
    (b.baseChange S).repr y = (b.baseChange S).repr (f y)
  exact LinearMap.toMatrix_mulVec_repr (b.baseChange S) (b.baseChange S) f y

local notation "T₀" => Over.mk (𝟙 B)

private def complexPointSections : Γc T₀ ≃ₐ[ℂ] ℂ :=
  { (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv with
    commutes' := fun c => by
      change (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
        ((𝟙 B : B ⟶ B).appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)) = c
      rw [Scheme.Hom.id_appTop]
      exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv_hom_id c }

/-- Invertible matrices and the multiplier of an actual complex point of the split group. -/
def harrisSplitRationalPointCoordinates :
    (T₀ ⟶ (Split).X) ≃* ((Fin (Nat.card I) → GL (Fin n) ℂ) × ℂˣ) :=
  (GroupScheme.GeneralLinearProduct.pointsEquiv n (Fin (Nat.card I)) (CommRingCat.of ℂ) T₀).trans
    ((MulEquiv.piCongrRight fun _ =>
      Units.mapEquiv (complexPointSections.toRingEquiv.mapMatrix (m := Fin n)).toMulEquiv).prodCongr
      (Units.mapEquiv complexPointSections.toRingEquiv.toMulEquiv))

include C place in
private theorem harrisSplitCoefficientRepresentation_rationalMatrix (x : T₀ ⟶ (Split).X) :
    (harrisSplitCoefficientRepresentation D C ρ b place).rationalMatrix x =
      splitCoefficientMatrix D C ρ b place ℂ
        (harrisSplitRationalPointCoordinates (E := E) (n := n) x) := by
  rw [GroupScheme.MatrixRepresentation.rationalMatrix_apply, harrisSplitCoefficientRepresentation,
    GroupScheme.comp_homOfPoints, splitCoefficientSchemePoints_coordinates]
  exact (splitCoefficientMatrix_naturality D C ρ b place complexPointSections.toAlgHom _).symm

/-- The diagonal complex point listed in the real-place order of the Harris charts. -/
def harrisSplitDiagonalRationalPoint (d : I → Fin n → ℂˣ) (c : ℂˣ) : T₀ ⟶ (Split).X :=
  (harrisSplitRationalPointCoordinates (E := E) (n := n)).symm
    ((fun i => Units.map (Matrix.diagonalRingHom (Fin n) ℂ).toMonoidHom
      (MulEquiv.piUnits.symm (d (place.symm i)))), c)

include C place in
private theorem harrisSplitCoefficientRepresentation_diagonalTrace
    (d : I → Fin n → ℂˣ) (c : ℂˣ) :
    Matrix.trace ((harrisSplitCoefficientRepresentation D C ρ b place).rationalMatrix
      (harrisSplitDiagonalRationalPoint place d c) : Matrix (Fin m) (Fin m) ℂ) =
      harrisSplitDiagonalCoefficientTrace D C ρ d c := by
  rw [harrisSplitCoefficientRepresentation_rationalMatrix, harrisSplitDiagonalRationalPoint,
    MulEquiv.apply_symm_apply]
  let e := C.scalarGroupSplitting D.totallyRealBasis ℂ
  let M := fun τ => Units.map (Matrix.diagonalRingHom (Fin n) ℂ).toMonoidHom
    (MulEquiv.piUnits.symm (d τ))
  have h : splitPoint D C place ℂ ((fun i => M (place.symm i)), c) =
      e.symm (M, c) := by
    change e.symm ((fun τ => M (place.symm (place τ))), c) = e.symm (M, c)
    simp only [Equiv.symm_apply_apply]
  change Matrix.trace (coefficientMatrix D ρ b ℂ
    ((σ).towerPoints L ℂ (splitPoint D C place ℂ ((fun i => M (place.symm i)), c))) :
      Matrix (Fin m) (Fin m) ℂ) = _
  rw [h]
  let f := (ρ.act ℂ ((σ).towerPoints L ℂ (e.symm (M, c)))).toLinearMap
  exact (LinearMap.trace_eq_matrix_trace ℂ (b.baseChange ℂ) f).symm

set_option backward.isDefEq.respectTransparency false in
omit [NumberField E] [NumberField.IsTotallyReal E] in
/-- The split group's structure morphism is affine. -/
theorem harrisSplitGroup_isAffineHom : IsAffineHom (Split).X.hom := by
  let factors : Fin (Nat.card I) → GroupScheme B :=
    fun _ => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of ℂ)
  have h : IsAffineHom (GroupScheme.pi factors).X.hom :=
    GroupScheme.prop_pi_hom (@IsAffineHom : MorphismProperty Scheme.{0}) factors
      fun _ => inferInstance
  exact GroupScheme.prop_tensor_hom (@IsAffineHom : MorphismProperty Scheme.{0})
    (GroupScheme.pi factors).X (GroupScheme.Gm B).X h
    (GroupScheme.isAffineHom_gm B)

include C place in
private theorem harrisSplitCoefficientRepresentation_isIrreducible
    (hirr : IsIrreducibleCoefficient D ρ) :
    (harrisSplitCoefficientRepresentation D C ρ b place).IsIrreducible := by
  let : IsAffineHom (Split).X.hom := harrisSplitGroup_isAffineHom
  let r := harrisSplitCoefficientRepresentation D C ρ b place
  apply r.isIrreducible_of_rationalRepresentation
  let φ : (T₀ ⟶ (Split).X) →* AlgebraInvolution.Points σL ℂ :=
    ((σ).towerPoints L ℂ).comp ((splitPoint D C place ℂ).toMonoidHom.comp
      (harrisSplitRationalPointCoordinates (E := E) (n := n)).toMonoidHom)
  have hφ : Function.Surjective φ :=
    (AlgebraInvolution.towerPoints_bijective L ℂ σ).surjective.comp
      ((splitPoint D C place ℂ).surjective.comp
        (harrisSplitRationalPointCoordinates (E := E) (n := n)).surjective)
  let π : Representation ℂ (AlgebraInvolution.Points σL ℂ) V :=
    LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (ρ.act ℂ)
  let e : Representation.Equiv (π.comp φ) r.rationalRepresentation :=
    Representation.Equiv.mk (b.baseChange ℂ).equivFun fun g => by
      apply LinearMap.ext
      intro v
      change (b.baseChange ℂ).repr (ρ.act ℂ (φ g) v) =
        (r.rationalMatrix g : Matrix (Fin m) (Fin m) ℂ) *ᵥ (b.baseChange ℂ).repr v
      rw [harrisSplitCoefficientRepresentation_rationalMatrix]
      exact (LinearMap.toMatrix_mulVec_repr (b.baseChange ℂ) (b.baseChange ℂ)
        (ρ.act ℂ (φ g)).toLinearMap v).symm
  exact (CentralEigenspaceSplitting.isIrreducible_iff_of_equiv e).mp
    (Induction.isIrreducible_comp_of_surjective π φ hφ hirr)

include C place in
/-- The matrix realization preserves irreducibility and evaluates to the given
coefficient trace on every split diagonal point. -/
def HarrisSplitCoefficientRepresentationStatement : Prop :=
  (IsIrreducibleCoefficient D ρ →
    (harrisSplitCoefficientRepresentation D C ρ b place).IsIrreducible) ∧
  ∀ (d : I → Fin n → ℂˣ) (c : ℂˣ),
    Matrix.trace ((harrisSplitCoefficientRepresentation D C ρ b place).rationalMatrix
      (harrisSplitDiagonalRationalPoint place d c) : Matrix (Fin m) (Fin m) ℂ) =
      harrisSplitDiagonalCoefficientTrace D C ρ d c

theorem harrisSplitCoefficientRepresentationComparison :
    HarrisSplitCoefficientRepresentationStatement D C ρ b place :=
  ⟨harrisSplitCoefficientRepresentation_isIrreducible D C ρ b place,
    harrisSplitCoefficientRepresentation_diagonalTrace D C ρ b place⟩

end Langlands.Shimura.KottwitzReal
