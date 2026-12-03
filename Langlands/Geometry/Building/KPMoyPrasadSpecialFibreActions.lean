import Langlands.Geometry.Building.KPMoyPrasadModelActions
import Langlands.GroupScheme.AutomorphicAction.BaseChange
import Langlands.GroupScheme.IntegralModel.LieLatticeReduction
import Langlands.GroupScheme.Lie.ScalarExtensionCoordinates
import Langlands.GroupScheme.MatrixRepresentation.QuotientCoordinates
import Langlands.GroupScheme.MatrixRepresentation.StableComplements

/-! # The action on the special-fibre Moy–Prasad Lie quotient -/

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix NNReal ValuativeRel

namespace Langlands.GroupScheme.AutomorphicAction

private theorem baseChange_equivariant {S S' : Scheme.{u}} {H U V : GroupScheme S}
    (b : S' ⟶ S) (a : AutomorphicAction H U) (a' : AutomorphicAction H V) (f : U ⟶ V)
    (hf : ∀ (T : Over S) (g : T ⟶ H.X) (v : T ⟶ U.X),
      a.act g v ≫ f.hom.hom = a'.act g (v ≫ f.hom.hom))
    {T : Over S'} (g : T ⟶ ((GroupScheme.baseChange b).obj H).X)
    (v : T ⟶ ((GroupScheme.baseChange b).obj U).X) :
    (a.baseChange b).act g v ≫ ((GroupScheme.baseChange b).map f).hom.hom =
      (a'.baseChange b).act g (v ≫ ((GroupScheme.baseChange b).map f).hom.hom) := by
  apply (baseChangePointsEquiv b V T).injective
  rw [baseChangePointsEquiv_comp, baseChangePointsEquiv_act,
    baseChangePointsEquiv_act, baseChangePointsEquiv_comp]
  exact hf _ _ _

variable {k : Type u} [Field k] {H U V : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom U.X.hom] [IsAffineHom V.X.hom]

private theorem differential_equivariant
    (a : AutomorphicAction H U) (b : AutomorphicAction H V) (f : U ⟶ V)
    (hf : ∀ (T : Over (Spec (CommRingCat.of k))) (g : T ⟶ H.X) (v : T ⟶ U.X),
      a.act g v ≫ f.hom.hom = b.act g (v ≫ f.hom.hom))
    (A : CommAlgCat.{u} (CommRingCat.of k)) (g : H.affinePoints A)
    (X : Additive (lieKernel U A)) :
    Lie.targetMapLinear f A (a.differential g X) =
      b.differential g (Lie.targetMapLinear f A X) := by
  apply Additive.toMul.injective
  apply Subtype.ext
  exact hf _ (Lie.constant H g) X.toMul.val

end Langlands.GroupScheme.AutomorphicAction

namespace Langlands.GroupScheme.Lie.FiniteCoordinates

variable {k : Type u} [Field k] {U V H : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom U.X.hom] [IsAffineHom V.X.hom]
  {m n : ℕ} (c : Lie.FiniteCoordinates U m) (d : Lie.FiniteCoordinates V n) (f : U ⟶ V)

/-- The matrix of a group homomorphism's differential in natural Lie coordinates. -/
def targetMatrix (A : CommAlgCat.{u} (CommRingCat.of k)) : Matrix (Fin n) (Fin m) A :=
  LinearMap.toMatrix' ((d.equiv A).toLinearMap.comp
    ((Lie.targetMapLinear f A).comp (c.equiv A).symm.toLinearMap))

/-- The differential's matrix computes the map on tangent coordinates. -/
theorem targetMatrix_mulVec (A : CommAlgCat.{u} (CommRingCat.of k))
    (X : Additive (lieKernel U A)) :
    targetMatrix c d f A *ᵥ c.equiv A X = d.equiv A (Lie.targetMapLinear f A X) := by
  change (LinearMap.toMatrix'.symm (targetMatrix c d f A)) (c.equiv A X) = _
  rw [targetMatrix, LinearEquiv.symm_apply_apply]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

/-- The matrix of the tangent map on each test algebra is obtained by mapping the entries
of its matrix over the ground field. -/
theorem targetMatrix_map (A : CommAlgCat.{u} (CommRingCat.of k)) :
    (targetMatrix c d f (.of (CommRingCat.of k) k)).map (algebraMap k A) =
      targetMatrix c d f A := by
  let B := CommAlgCat.of (CommRingCat.of k) k
  let h : B ⟶ A := CommAlgCat.ofHom (Algebra.ofId k A)
  ext i j
  let X := (c.equiv B).symm (Pi.single j 1)
  have hX : lieKernelMapLinear U h.hom X = (c.equiv A).symm (Pi.single j 1) := by
    apply (c.equiv A).injective
    simp only [c.naturality, X, LinearEquiv.apply_symm_apply]
    funext l
    by_cases hl : l = j <;> simp [hl]
  change h.hom (d.equiv B (Lie.targetMapLinear f B X) i) =
    d.equiv A (Lie.targetMapLinear f A ((c.equiv A).symm (Pi.single j 1))) i
  rw [← hX, lieKernelTargetLinear_map]
  exact (congrFun (d.naturality h (Lie.targetMapLinear f B X)) i).symm

/-- An equivariant group morphism differentiates to an intertwiner on all affine tests. -/
theorem targetMatrix_intertwines [IsAffine H.X.left]
    (a : AutomorphicAction H U) (b : AutomorphicAction H V)
    (hf : ∀ (T : Over (Spec (CommRingCat.of k))) (g : T ⟶ H.X) (v : T ⟶ U.X),
      a.act g v ≫ f.hom.hom = b.act g (v ≫ f.hom.hom)) :
    MatrixRepresentation.Intertwines (a.finiteRepresentation c) (b.finiteRepresentation d)
      (targetMatrix c d f (.of (CommRingCat.of k) k)) := by
  intro A g
  rw [targetMatrix_map]
  apply Matrix.mulVec_injective
  funext v
  obtain ⟨X, rfl⟩ := (c.equiv A).surjective v
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  change targetMatrix c d f A *ᵥ (a.finiteRepresentation c).affineAction A g (c.equiv A X) =
    (b.finiteRepresentation d).affineAction A g (targetMatrix c d f A *ᵥ c.equiv A X)
  rw [a.finiteRepresentation_affineAction, targetMatrix_mulVec, targetMatrix_mulVec,
    b.finiteRepresentation_affineAction, a.differential_equivariant b f hf]

end Langlands.GroupScheme.Lie.FiniteCoordinates

namespace Langlands.Geometry.Building.ParahoricBuildingData

open Langlands.GroupScheme

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (P : ParahoricBuildingData G) (hG : MoyPrasadModelStatement.{u})
  (hP : P.SatisfiesApartmentAxioms) (h : P.MinimalCongruentCentralizerOrder)
  (x : P.Apartment)

local notation "𝒢" => P.moyPrasadModel hG hP h x
local notation "𝒢ₛ" => fun r => IntegralModel.specialFibre (𝒢 r)
set_option quotPrecheck false in
local notation "k" => 𝓀[F]
local notation "k₀" => CommAlgCat.of (CommRingCat.of k) k

instance moyPrasadSpecialFibre_locallyOfFiniteType (r : ℝ≥0) :
    LocallyOfFiniteType ((𝒢 r).specialFibre.X.hom) := by
  let : Smooth (𝒢 r).group.X.hom := P.moyPrasadModel_isSmooth hG hP h x r
  change LocallyOfFiniteType (Limits.pullback.snd (𝒢 r).group.X.hom
    (IntegralModel.residueBaseMap ↥𝒪[F]))
  infer_instance

private local instance (r : ℝ≥0) : IsAffine (𝒢 r).specialFibre.X.left :=
  isAffine_of_isAffineHom (𝒢 r).specialFibre.X.hom

/-- The integral conjugation action reduced to the special fibre. -/
def moyPrasadSpecialFibreAction (r : ℝ≥0) : AutomorphicAction (𝒢ₛ 0) (𝒢ₛ r) :=
  (P.moyPrasadModelAction hG hP h x r).baseChange (IntegralModel.residueBaseMap ↥𝒪[F])

/-- The dimension of the Lie algebra of the depth model's special fibre. -/
abbrev moyPrasadSpecialFibreLieDimension (r : ℝ≥0) : ℕ :=
  Module.finrank k (Additive (lieKernel (𝒢ₛ r) k))

/-- Natural coordinates on the Lie kernels of the depth model's special fibre. -/
def moyPrasadSpecialFibreLieCoordinates (r : ℝ≥0) :
    Lie.FiniteCoordinates (𝒢ₛ r) (P.moyPrasadSpecialFibreLieDimension hG hP h x r) :=
  Lie.finiteCoordinates (𝒢ₛ r)

local notation "c" => P.moyPrasadSpecialFibreLieCoordinates hG hP h x
local notation "d" => P.moyPrasadSpecialFibreLieDimension hG hP h x

/-- The special-fibre depth-zero group acts on the Lie algebra at depth `r`. -/
def moyPrasadSpecialFibreLieRepresentation (r : ℝ≥0) : MatrixRepresentation (𝒢ₛ 0) (Fin (d r)) :=
  (P.moyPrasadSpecialFibreAction hG hP h x r).finiteRepresentation (c r)

local notation "ρ" => P.moyPrasadSpecialFibreLieRepresentation hG hP h x
local notation "ι" => fun hrs => IntegralModel.Hom.specialFibreMap (P.moyPrasadModelHom hG hP h x hrs)

/-- The tangent map of a depth inclusion intertwines the special-fibre Lie actions. -/
theorem moyPrasadSpecialFibreLie_intertwines {r s : ℝ≥0} (hrs : r ≤ s) :
    MatrixRepresentation.Intertwines (ρ s) (ρ r) ((c s).targetMatrix (c r) (ι hrs) k₀) := by
  apply Lie.FiniteCoordinates.targetMatrix_intertwines
  intro T g v
  exact AutomorphicAction.baseChange_equivariant _ _ _ _
    (fun _ g v => P.moyPrasadModelAction_naturality hG hP h x hrs g v) g v

/-- The span of the images of all strictly deeper tangent maps in the special fibre. -/
def moyPrasadSpecialFibreDeeperLie (r : ℝ≥0) : Submodule k (Fin (d r) → k) :=
  ⨆ s : {s : ℝ≥0 // r < s},
    LinearMap.range (((c s.val).targetMatrix (c r) (ι s.property.le) k₀).mulVecLin)

/-- The strict-depth tangent subspace is invariant under the group-scheme action. -/
theorem moyPrasadSpecialFibreDeeperLie_isStable (r : ℝ≥0) :
    (ρ r).IsStableSubspace (P.moyPrasadSpecialFibreDeeperLie hG hP h x r) :=
  MatrixRepresentation.IsStableSubspace.iSup fun s =>
    (P.moyPrasadSpecialFibreLie_intertwines hG hP h x s.property.le).isStableSubspace_range

/-- An algebraic representation of the special-fibre group on the quotient by the
strict-depth tangent subspace, with its equivariant projection. -/
def moyPrasadSpecialFibreGradedQuotient (r : ℝ≥0) :
    MatrixRepresentation.QuotientRepresentation (ρ r)
      (P.moyPrasadSpecialFibreDeeperLie hG hP h x r) :=
  (MatrixRepresentation.nonempty_quotientRepresentation _ _
    (P.moyPrasadSpecialFibreDeeperLie_isStable hG hP h x r)).some

end Langlands.Geometry.Building.ParahoricBuildingData
