import Langlands.Endoscopy.Weighted.HyperspecialExponential
import Langlands.GroupScheme.Lie.AffineBracketAdjoint
import Langlands.GroupScheme.FlagCoreTorus

/-! # Adjoint coordinates from the model Lie lattice -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel Matrix TensorProduct

namespace Langlands.Endoscopy.Weighted.IntegralExponential

open GroupScheme GroupScheme.Lie

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] {d : ℕ}

local notation "V" => Additive (lieKernel G F)
local notation "A₀" => CommAlgCat.of (CommRingCat.of F) F
local notation "Mat" => Matrix (Fin d) (Fin d) F

variable (M : IntegralModel ↥𝒪[F] F G)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem lattice_basis [Submodule.IsLattice F M.lieLattice]
    (b : Module.Basis (Fin d) ↥𝒪[F] M.lieLattice) (v : GenericLie ↥𝒪[F] G) :
    v ∈ M.lieLattice ↔ ∀ j, (b.extendOfIsLattice F).equivFun v j ∈ 𝒪[F] := by
  let e := (b.extendOfIsLattice F).equivFun
  have hsum (c : Fin d → F) :
      e.symm c = ∑ j, c j • (b j : GenericLie ↥𝒪[F] G) := by
    simp [e, Module.Basis.equivFun_symm_apply, Module.Basis.extendOfIsLattice_apply]
  constructor
  · intro hv
    let x : M.lieLattice := ⟨v, hv⟩
    have hx : e.symm (fun j => algebraMap ↥𝒪[F] F (b.repr x j)) = v := by
      rw [hsum]
      conv_rhs => rw [show v = (x : GenericLie ↥𝒪[F] G) from rfl, ← b.sum_repr x]
      rw [Submodule.coe_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Submodule.coe_smul_of_tower, algebraMap_smul]
    change ∀ j, e v j ∈ 𝒪[F]
    rw [← hx, e.apply_symm_apply]
    exact fun j => (b.repr x j).2
  · intro h
    rw [← e.symm_apply_apply v, hsum]
    exact M.lieLattice.sum_mem fun j _ => M.lieLattice.smul_mem (⟨e v j, h j⟩ : 𝒪[F]) (b j).2

variable [LocallyOfFiniteType G.X.hom]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem base_coordinates (b : Module.Basis (Fin d) F V) (x : V) :
    (finiteCoordinatesOfBasis G b).equiv A₀ x = b.equivFun x := by
  have ht : kernelScalarExtension G F (1 ⊗ₜ[F] x) = x := by
    rw [kernelScalarExtension_tmul, one_smul]
    exact Additive.toMul.injective (lieKernelMap_id G x.toMul)
  change (b.baseChange F).equivFun ((kernelScalarExtension G F).symm x) = _
  rw [show (kernelScalarExtension G F).symm x = 1 ⊗ₜ[F] x from
    (kernelScalarExtension G F).symm_apply_eq.mpr ht.symm]
  funext i
  simp [Module.Basis.equivFun_apply, Module.Basis.baseChange_repr_tmul]

/-- Coordinates over the generic field in which the lattice is precisely
the set of integral coordinate vectors. -/
theorem exists_coordinates (hM : IsReductive M.group) :
    ∃ c : FiniteCoordinates G (Module.finrank F V),
      ∀ x : V, x ∈ hyperspecialLattice M ↔ ∀ j, c.equiv A₀ x j ∈ 𝒪[F] := by
  let : Submodule.IsLattice F M.lieLattice := IntegralModel.lieLattice_isLattice hM.smooth
  let b := Module.finBasis ↥𝒪[F] M.lieLattice
  let E := GenericLie.equiv ↥𝒪[F] G
  have hdim : Module.finrank ↥𝒪[F] M.lieLattice = Module.finrank F V := by
    rw [Module.finrank_eq_card_basis ((b.extendOfIsLattice F).map E), Fintype.card_fin]
  let b' := b.reindex (finCongr hdim)
  refine ⟨finiteCoordinatesOfBasis G ((b'.extendOfIsLattice F).map E), fun x => ?_⟩
  change E.symm x ∈ M.lieLattice ↔ _
  rw [lattice_basis M b']
  refine forall_congr' fun j => ?_
  rw [base_coordinates ((b'.extendOfIsLattice F).map E) x]
  simp only [Module.Basis.equivFun_apply, Module.Basis.map_repr, LinearEquiv.trans_apply]

variable (c : FiniteCoordinates G d)
    (hc : ∀ x : Additive (lieKernel G F), x ∈ hyperspecialLattice M ↔
      ∀ j, c.equiv (CommAlgCat.of (CommRingCat.of F) F) x j ∈ 𝒪[F])

include hc in
omit [LocallyOfFiniteType G.X.hom] in
private theorem integral_iff_preserves (P : Mat) (f : V → V)
    (hf : ∀ x, P *ᵥ c.equiv A₀ x = c.equiv A₀ (f x)) :
    (∀ i j, P i j ∈ 𝒪[F]) ↔ ∀ x ∈ hyperspecialLattice M, f x ∈ hyperspecialLattice M := by
  constructor
  · intro h x hx
    rw [hc, ← hf]
    intro i
    change ∑ j, P i j * c.equiv A₀ x j ∈ 𝒪[F]
    exact (𝒪[F]).sum_mem fun j _ => (𝒪[F]).mul_mem (h i j) ((hc x).mp hx j)
  · intro h i j
    let x := (c.equiv A₀).symm (Pi.single j 1)
    have he : c.equiv A₀ x = Pi.single j 1 := (c.equiv A₀).apply_symm_apply _
    have hx : x ∈ hyperspecialLattice M := by
      rw [hc, he]
      intro k
      by_cases hkj : k = j <;> simp [hkj]
    have hp := (hc (f x)).mp (h x hx) i
    rw [← hf, he, Matrix.mulVec_single_one] at hp
    exact hp

include hc in
omit [LocallyOfFiniteType G.X.hom] in
/-- Integral sections preserve the lattice in the chosen coordinates. -/
theorem integral_adjoint_of_mem (g : rationalPoints G) (hg : g ∈ M.integralPoints) :
    ∀ i j, ((adjointRepresentation c).rationalMatrix g : Mat) i j ∈ 𝒪[F] := by
  let h := AffineWeil.sectionsCoeffEquiv F G g
  apply (integral_iff_preserves M c hc _ (GroupScheme.adjoint G F h) ?_).mpr
  · exact fun _ hx => M.adjoint_mem_lieLattice hg hx
  intro x
  have he : FlagCore.baseAffineTestIso.hom ≫ h = g := by
    apply Over.OverMorphism.ext
    change 𝟙 _ ≫ (AffineWeil.sectionsCoeffEquiv F G g).left = g.left
    rw [Category.id_comp, AffineWeil.sectionsCoeffEquiv_left]
  have hm := FlagCore.rationalMatrix_baseAffineTestIso (adjointRepresentation c) h
  rw [he] at hm
  rw [hm]
  exact adjointRepresentation_affineAction c A₀ h x

local instance : LieRing (Additive (lieKernel G F)) :=
  instAffineKernelLieRing (R := CommRingCat.of F) (A := F) G

include hc in
/-- The integral differential condition in these coordinates is closure of
the lattice under bracketing with the tangent. -/
theorem integral_differential_iff (X : V) :
    (∀ i j, (adjointRepresentation c).kernelDifferential F X i j ∈ 𝒪[F]) ↔
      ∀ Y ∈ hyperspecialLattice M, ⁅X, Y⁆ ∈ hyperspecialLattice M :=
  integral_iff_preserves M c hc _ _ (fun Y => adjointDifferentialLieHom_apply_bracket c X Y)

end Langlands.Endoscopy.Weighted.IntegralExponential
