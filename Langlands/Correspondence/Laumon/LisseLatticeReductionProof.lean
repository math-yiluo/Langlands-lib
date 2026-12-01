import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.ConstantLatticeReduction
import Langlands.Correspondence.Laumon.IntegralMonodromyMatrices
import Langlands.Correspondence.Laumon.FiberAutomorphismTransport
import Langlands.Correspondence.Laumon.FieldMonodromy.GaloisAut
import Langlands.AlgebraicGeometry.GaloisCoverGenericModule
import Langlands.AlgebraicGeometry.GaloisCoverOfOpenSubgroup
import WeilConjectures.SixFunctors.ProEtale.Adic.LisseMonodromyExtension
import WeilConjectures.AlgebraicGeometry.Regular

/-!
# Lattice reductions of lisse `ℓ`-adic sheaves exist

This module proves `LisseLatticeReductionStatement` (module
`Langlands.Correspondence.Laumon.LisseTorsionModelInputs`): for a nonempty open `U` of a smooth
integral curve over a finite field and a prime `ℓ`, every lisse `ℓ`-adic sheaf `F` on `U` has a
finite locally constant lattice reduction over a finite field of characteristic `ℓ`
(`IsLatticeReduction`), and the constant sheaf `Λ_U` is a lattice reduction of `ℚ̄_ℓ`.

## Main results

* `exists_isFiniteLocallyConstant_isLatticeReduction`: the first clause, for a nonempty open `U`
  of an integral scheme `C` that is locally Noetherian, quasi-compact, regular and connected.
* `lisseLatticeReduction`: the statement. The hypotheses on `U` follow from those on the curve,
  and the second clause is `constantTorsionSheaf_isFiniteLocallyConstant_isLatticeReduction`
  (module `Langlands.Correspondence.Laumon.ConstantLatticeReduction`).

## The construction

Let `K = K(C)`, `K^sep` its separable closure, `Ω̄` the algebraic closure of `K^sep` and
`t̄ : Spec Ω̄ ⟶ Spec K ⟶ U` the geometric generic point (`fieldGeometricPoint`). weil-conjectures' universal monodromy of lisse sheaves on `U` at `t̄`
makes the stalk `F_t̄` a continuous representation of the compact group
`π₁(U, t̄) = Aut (fiber t̄)`.

1. `IntegralMatrices.exists_integral_matrices_isOpen_ker` gives a finite extension `L` of
   `ℚ_ℓ`, a basis of `F_t̄` and matrices `A g ∈ M_n(𝒪_L)` of `g ∈ π₁(U, t̄)` whose reduction
   `χ : π₁(U, t̄) → GL_n(Λ)`, `Λ = 𝒪_L/𝔪_L` (lifted to `Type (u + 1)`), has open kernel.
2. `exists_galoisCover_of_isOpen` gives a Galois cover `c` of `U` with finite group `P`, a
   surjection `φ : π₁(U, t̄) → P` with `ker φ ⊆ ker χ`, so `χ = χ' ∘ φ`, and a point `x` of the
   fibre at `t̄` with `g • x = x · (φ g)⁻¹`.
3. `F₀` is the sheaf associated with the representation `Λⁿ` of `P` through `χ'`
   (`unitsMatrixRep`); it is finite locally constant
   (`GaloisCover.isFiniteLocallyConstantSheaf_associatedModuleFunctorOver`).
4. Section `AdicSide`: in the transported basis, `σ ∈ Gal(K^sep/K)` acts on the generic
   monodromy of `F` by the matrix of its image `genericPathHom U σ` in `π₁(U, t̄)`
   (`toMatrix_genericMonodromy`), that is by `A (genericPathHom U σ)`.
5. Sections `GenericLift` and `TorsionSide`: `x` comes from a point `p₀ : Spec K^sep ⟶ P`
   (`exists_genericLift`), `σ` moves `p₀` by the deck transformation
   `(φ (genericPathHom U σ))⁻¹` (`galoisOverHom_left_comp_eq`), and in the basis of the generic
   Galois module of `F₀` given by evaluation at `p₀` (`torsionGenericBasis`), `σ` acts by
   `χ (genericPathHom U σ)`, the reduction of `A (genericPathHom U σ)`
   (`toMatrix_torsionGenericBasis`).

## Implementation notes

The file sets `backward.isDefEq.respectTransparency false`, as does
`Langlands.AlgebraicGeometry.GaloisCoverGenericModule`, whose germ computations it uses.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory Limits AlgebraicGeometry Scheme.FiniteEtale

namespace Langlands.Henniart.Laumon

section GenericLift

variable {V : Scheme.{u}} (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  [IsSepClosed Ω] (η : Spec (.of K) ⟶ V)

omit [IsSepClosure K Ω] [IsSepClosed Ω] in
/-- The geometric point `Spec Ω̄ → Spec K → V` factors through `Spec Ω → Spec K → V`. -/
lemma specMap_comp_specAlgebraMap_comp :
    Spec.map (CommRingCat.ofHom (algebraMap Ω (AlgebraicClosure Ω))) ≫
      (Scheme.specAlgebraMap K Ω ≫ η) = fieldGeometricPoint K Ω ≫ η := by
  rw [← Category.assoc]
  exact congrArg (· ≫ η) (specAlgebraMap_comp_specAlgebraMap_eq_fieldGeometricPoint K Ω)

omit [IsSepClosed Ω] in
/-- `pullbackPathHom η (fieldGaloisToAut K Ω σ)` acts on a point of a fibre at
`Spec Ω̄ → Spec K → V` by precomposition with the spectrum of the extension of `σ` to `Ω̄`. -/
lemma pullbackPathHom_fieldGaloisToAut_smul_left (σ : Gal(Ω/K)) (Q : V.FiniteEtale)
    (x : (fiber (fieldGeometricPoint K Ω ≫ η)).obj Q) :
    (pullbackPathHom η (fieldGeometricPoint K Ω) (fieldGaloisToAut K Ω σ) • x).left =
      Spec.map (CommRingCat.ofHom (fieldGaloisLift K Ω σ : AlgebraicClosure Ω →+*
        AlgebraicClosure Ω)) ≫ x.left := by
  rw [pullbackPathHom_smul_left]
  change ((fieldGaloisToAut K Ω σ).asIso.hom.app _ _).left ≫ _ = _
  rw [fieldGaloisToAut_hom_app_left, pullbackFiberIso_inv_app_left, Category.assoc]
  exact congrArg (Spec.map _ ≫ ·) (pullback.lift_fst _ _ _)

omit [IsSepClosure K Ω] in
/-- A point of a fibre at a geometric point equal to `Spec ψ ≫ s` factors through a point of
the fibre at `s`. -/
lemma exists_fiber_specMap_comp_left_of_eq {Ω' : Type u} [Field Ω'] [IsSepClosed Ω']
    (ψ : Ω →+* Ω') (s : Spec (.of Ω) ⟶ V) (s' : Spec (.of Ω') ⟶ V)
    (h : Spec.map (CommRingCat.ofHom ψ) ≫ s = s') (Q : V.FiniteEtale) (x : (fiber s').obj Q) :
    ∃ z : (fiber s).obj Q, Spec.map (CommRingCat.ofHom ψ) ≫ z.left = x.left := by
  subst h
  obtain ⟨z, hz, -⟩ := existsUnique_specMap_comp_left ψ s Q x
  exact ⟨z, hz⟩

variable {P : Type u} [Group P] [Finite P] (c : V.GaloisCover (ULift.{u + 1} P))

omit [IsSepClosure K Ω] [IsSepClosed Ω] in
/-- A point of the fibre of a Galois cover at `Spec Ω̄ → Spec K → V` lies above
`Spec Ω̄ → Spec Ω → Spec K → V`. -/
lemma fiber_left_comp_eq (x : (fiber (fieldGeometricPoint K Ω ≫ η)).obj c.toFiniteEtale) :
    x.left ≫ c.toFiniteEtale.obj.hom =
      Spec.map (CommRingCat.ofHom (algebraMap Ω (AlgebraicClosure Ω))) ≫
        (Scheme.specAlgebraMap K Ω ≫ η) :=
  (fiber_left_comp _ x).trans (specMap_comp_specAlgebraMap_comp K Ω η).symm

omit [IsSepClosure K Ω] in
/-- A point of the fibre of a Galois cover at `Spec Ω̄ → Spec K → V` factors through a point of
its fibre at `Spec Ω → Spec K → V`. -/
lemma exists_fiber_specMap_comp_left
    (x : (fiber (fieldGeometricPoint K Ω ≫ η)).obj c.toFiniteEtale) :
    ∃ z : (fiber (Scheme.specAlgebraMap K Ω ≫ η)).obj c.toFiniteEtale,
      Spec.map (CommRingCat.ofHom (algebraMap Ω (AlgebraicClosure Ω))) ≫ z.left = x.left :=
  exists_fiber_specMap_comp_left_of_eq (ψ := algebraMap Ω (AlgebraicClosure Ω))
    (s := Scheme.specAlgebraMap K Ω ≫ η) (h := specMap_comp_specAlgebraMap_comp K Ω η)
    (Q := c.toFiniteEtale) (x := x)

omit [IsSepClosure K Ω] in
/-- A point of the fibre of a Galois cover at `Spec Ω → Spec K → V` lies above it. -/
lemma galoisCover_fiber_left_comp (z : (fiber (Scheme.specAlgebraMap K Ω ≫ η)).obj c.toFiniteEtale) :
    z.left ≫ c.π = Scheme.specAlgebraMap K Ω ≫ η :=
  fiber_left_comp _ z

omit [IsSepClosure K Ω] in
/-- A point of the fibre of a Galois cover at `Spec Ω̄ → Spec K → V` comes from a point
`p₀ : Spec Ω → P` above `Spec Ω → Spec K → V`. -/
lemma exists_genericLift (x : (fiber (fieldGeometricPoint K Ω ≫ η)).obj c.toFiniteEtale) :
    ∃ p₀ : Spec (.of Ω) ⟶ c.P, p₀ ≫ c.π = Scheme.specAlgebraMap K Ω ≫ η ∧
      Spec.map (CommRingCat.ofHom (algebraMap Ω (AlgebraicClosure Ω))) ≫ p₀ = x.left := by
  obtain ⟨z, hz⟩ := exists_fiber_specMap_comp_left K Ω η c x
  exact ⟨z.left, galoisCover_fiber_left_comp K Ω η c z, hz⟩

/-- If `σ ∈ Gal(Ω/K)` moves the point `x` of the fibre at `Spec Ω̄ → V` by the deck
transformation `γ`, it moves the point `p₀ : Spec Ω → P` below `x` by `γ`. -/
lemma galoisOverHom_left_comp_eq (x : (fiber (fieldGeometricPoint K Ω ≫ η)).obj c.toFiniteEtale)
    (p₀ : Spec (.of Ω) ⟶ c.P) (hp₀ : p₀ ≫ c.π = Scheme.specAlgebraMap K Ω ≫ η)
    (hx : Spec.map (CommRingCat.ofHom (algebraMap Ω (AlgebraicClosure Ω))) ≫ p₀ = x.left)
    (σ : Gal(Ω/K)) (γ : P)
    (hγ : (pullbackPathHom η (fieldGeometricPoint K Ω) (fieldGaloisToAut K Ω σ) • x).left =
      x.left ≫ c.smul ⟨γ⟩) :
    (Scheme.galoisOverHom σ).left ≫ p₀ = p₀ ≫ c.smul ⟨γ⟩ := by
  have h₁ : ((Scheme.galoisOverHom σ).left ≫ p₀) ≫ c.toFiniteEtale.obj.hom =
      Scheme.specAlgebraMap K Ω ≫ η := by
    change ((Scheme.galoisOverHom σ).left ≫ p₀) ≫ c.π = _
    rw [Category.assoc, hp₀, ← Category.assoc]
    exact congrArg (· ≫ η) (Over.w (Scheme.galoisOverHom σ))
  have h₂ : (p₀ ≫ c.smul ⟨γ⟩) ≫ c.toFiniteEtale.obj.hom = Scheme.specAlgebraMap K Ω ≫ η := by
    change (p₀ ≫ c.smul ⟨γ⟩) ≫ c.π = _
    rw [Category.assoc, c.smul_π, hp₀]
  have hcomm : Spec.map (CommRingCat.ofHom (algebraMap Ω (AlgebraicClosure Ω))) ≫
      Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) =
      Spec.map (CommRingCat.ofHom (fieldGaloisLift K Ω σ : AlgebraicClosure Ω →+*
        AlgebraicClosure Ω)) ≫ Spec.map (CommRingCat.ofHom (algebraMap Ω (AlgebraicClosure Ω))) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext a
    exact (fieldGaloisLift_algebraMap K Ω σ a).symm
  have key := left_injective_of_specMap_comp (algebraMap Ω (AlgebraicClosure Ω))
    (Scheme.specAlgebraMap K Ω ≫ η) c.toFiniteEtale
    (z₁ := fiberMk _ c.toFiniteEtale _ h₁) (z₂ := fiberMk _ c.toFiniteEtale _ h₂) (by
      change Spec.map _ ≫ ((Scheme.galoisOverHom σ).left ≫ p₀) =
        Spec.map _ ≫ (p₀ ≫ c.smul ⟨γ⟩)
      rw [Scheme.galoisOverHom_left, ← Category.assoc, hcomm,
        Category.assoc, hx, ← Category.assoc, hx, ← hγ,
        pullbackPathHom_fieldGaloisToAut_smul_left])
  exact congrArg (fun z ↦ z.left) key

end GenericLift

section MatrixRep

variable {Λ : Type*} [CommRing Λ] {G : Type*} [Group G] {n : ℕ}

/-- The representation of `G` on `Λⁿ` given by a homomorphism to the invertible `n × n`
matrices. -/
def unitsMatrixRep (χ : G →* (Matrix (Fin n) (Fin n) Λ)ˣ) : Representation Λ G (Fin n → Λ) :=
  (MonoidHom.ofClass (Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) Λ ≃ₐ[Λ] _)).comp
    ((Units.coeHom _).comp χ)

lemma unitsMatrixRep_apply (χ : G →* (Matrix (Fin n) (Fin n) Λ)ˣ) (g : G) (v : Fin n → Λ) :
    unitsMatrixRep χ g v = Matrix.mulVec (χ g : Matrix (Fin n) (Fin n) Λ) v :=
  rfl

end MatrixRep

section TorsionSide

open Langlands.Sheaf.PointActionModules

variable {C : Scheme.{u}} [IsIntegral C] (U : C.Opens) [Nonempty U] {Λ : Type (u + 1)} [Field Λ]
  [Finite Λ] {P : Type u} [Group P] [Finite P] (c : (U : Scheme.{u}).GaloisCover (ULift.{u + 1} P))
  {n : ℕ} (χ : P →* (Matrix (Fin n) (Fin n) Λ)ˣ)
  (p₀ : Spec (.of (SeparableClosure C.functionField)) ⟶ c.P)
  (hp₀ : p₀ ≫ c.π = Scheme.specAlgebraMap C.functionField (SeparableClosure C.functionField) ≫
    curveGenericPoint C U)

/-- The basis of the generic Galois module of the sheaf associated with the matrix
representation `unitsMatrixRep χ` of the deck group, corresponding to the standard basis of
`Λⁿ` under evaluation of germs at `p₀`. -/
def torsionGenericBasis : Module.Basis (Fin n) Λ (torsionGenericMonodromy Λ U
    ((c.associatedModuleFunctorOver Λ).obj (Rep.of (unitsMatrixRep χ)))) :=
  (Pi.basisFun Λ (Fin n)).map (c.genericFiberEquiv Λ (Rep.of (unitsMatrixRep χ)) p₀ hp₀).symm

omit [Finite Λ] in
lemma torsionGenericMonodromy_ρ (F₀ : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ))
    (σ : Gal(SeparableClosure C.functionField/C.functionField)) :
    (torsionGenericMonodromy Λ U F₀).ρ σ =
      fiberRepresentation (Scheme.galoisPoint C.functionField (SeparableClosure C.functionField))
        (Scheme.galoisPointAct C.functionField (SeparableClosure C.functionField)) Λ
        ((Etale.upperStar (ModuleCat.{u + 1} Λ) (curveGenericPoint C U)).obj F₀).obj σ :=
  rfl

/-- If `σ` moves `p₀` by the deck transformation `γ⁻¹`, then `σ` acts on the generic Galois
module by the matrix `χ γ` in the basis `torsionGenericBasis`. -/
lemma toMatrix_torsionGenericBasis (σ : Gal(SeparableClosure C.functionField/C.functionField))
    (γ : P) (hγ : (Scheme.galoisOverHom σ).left ≫ p₀ = p₀ ≫ c.smul ⟨γ⁻¹⟩) :
    LinearMap.toMatrix (torsionGenericBasis U c χ p₀ hp₀) (torsionGenericBasis U c χ p₀ hp₀)
      ((torsionGenericMonodromy Λ U
        ((c.associatedModuleFunctorOver Λ).obj (Rep.of (unitsMatrixRep χ)))).ρ σ) =
      (χ γ : Matrix (Fin n) (Fin n) Λ) := by
  ext i j
  have h := c.genericFiberEquiv_fiberRepresentation Λ (Rep.of (unitsMatrixRep χ)) p₀ hp₀ σ γ⁻¹ hγ
    ((c.genericFiberEquiv Λ (Rep.of (unitsMatrixRep χ)) p₀ hp₀).symm (Pi.single j 1))
  rw [inv_inv, LinearEquiv.apply_symm_apply] at h
  rw [LinearMap.toMatrix_apply, torsionGenericBasis, Module.Basis.map_repr, Module.Basis.map_apply,
    LinearEquiv.trans_apply, LinearEquiv.symm_symm, Pi.basisFun_apply, torsionGenericMonodromy_ρ,
    Pi.basisFun_repr]
  refine (congrFun h i).trans ?_
  change (Matrix.mulVec (χ γ : Matrix (Fin n) (Fin n) Λ) (Pi.single j 1)) i = _
  rw [Matrix.mulVec_single_one]
  rfl

end TorsionSide

section AdicSide

variable {C : Scheme.{u}} [IsIntegral C] (U : C.Opens) [Nonempty U]

/-- The homomorphism `Gal(K(C)^sep/K(C)) → π₁(U, Spec Ω̄ → U)` at the geometric generic point,
through `π₁(Spec K(C), Spec Ω̄)`. -/
def genericPathHom : Gal(SeparableClosure C.functionField/C.functionField) →*
    Aut (fiber (fieldGeometricPoint C.functionField (SeparableClosure C.functionField) ≫
      curveGenericPoint C U)) :=
  (pullbackPathHom (curveGenericPoint C U) _).comp
    (fieldGaloisToAut C.functionField (SeparableClosure C.functionField))

variable [IsLocallyNoetherian U] [CompactSpace (U : Scheme.{u})] [IsRegular U]
  [ConnectedSpace (U : Scheme.{u})] (ℓ : ℕ) [Fact ℓ.Prime]

/-- In the basis of the generic monodromy transported from a basis `b` of the stalk at
`Spec Ω̄ → U`, `σ` acts by the matrix of the monodromy of its image in `π₁(U)`. -/
lemma toMatrix_genericMonodromy (F : ProEtale.LisseSheaf ℓ U) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι (PadicAlgCl ℓ) (ProEtale.LisseMonodromy.StalkSpace
      (fieldGeometricPoint C.functionField (SeparableClosure C.functionField) ≫
        curveGenericPoint C U) F))
    (σ : Gal(SeparableClosure C.functionField/C.functionField)) :
    LinearMap.toMatrix (b.map (ProEtale.LisseMonodromy.upperStarStalkLinearEquiv
        (curveGenericPoint C U) (fieldGeometricPoint C.functionField
          (SeparableClosure C.functionField)) F))
      (b.map (ProEtale.LisseMonodromy.upperStarStalkLinearEquiv
        (curveGenericPoint C U) (fieldGeometricPoint C.functionField
          (SeparableClosure C.functionField)) F))
      ((genericMonodromy C U ℓ F).representation σ) =
    LinearMap.toMatrix b b ((ProEtale.universalLisseMonodromy ℓ U
      (SeparableClosure C.functionField)).rep
        (fieldGeometricPoint C.functionField (SeparableClosure C.functionField) ≫
          curveGenericPoint C U) F (genericPathHom U σ)) := by
  ext i j
  have : IsRegular (Spec C.functionField) := IsRegular.spec_field C.functionField
  have key : (genericMonodromy C U ℓ F).representation σ
      (ProEtale.LisseMonodromy.upperStarStalkLinearEquiv (curveGenericPoint C U)
        (fieldGeometricPoint C.functionField (SeparableClosure C.functionField)) F (b j)) =
      ProEtale.LisseMonodromy.upperStarStalkLinearEquiv (curveGenericPoint C U)
        (fieldGeometricPoint C.functionField (SeparableClosure C.functionField)) F
        ((ProEtale.universalLisseMonodromy ℓ U (SeparableClosure C.functionField)).rep
          (fieldGeometricPoint C.functionField (SeparableClosure C.functionField) ≫
            curveGenericPoint C U) F (genericPathHom U σ) (b j)) :=
    ((ProEtale.isCompatible_universalLisseMonodromy ℓ (SeparableClosure C.functionField)
      (curveGenericPoint C U)).rep_apply
        (fieldGaloisToAut C.functionField (SeparableClosure C.functionField) σ) F (b j)).symm
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, Module.Basis.map_repr,
    Module.Basis.map_apply, LinearEquiv.trans_apply]
  refine (congrArg (fun w ↦ b.repr ((ProEtale.LisseMonodromy.upperStarStalkLinearEquiv
    (curveGenericPoint C U) (fieldGeometricPoint C.functionField
      (SeparableClosure C.functionField)) F).symm w) i) key).trans ?_
  rw [LinearEquiv.symm_apply_apply]

end AdicSide

section Main

open IntegralMatrices

variable {C : Scheme.{u}} [IsIntegral C] (U : C.Opens) [Nonempty U]
  [IsLocallyNoetherian U] [CompactSpace (U : Scheme.{u})] [IsRegular U]
  [ConnectedSpace (U : Scheme.{u})] (ℓ : ℕ) [Fact ℓ.Prime]

/-- **Lattice reductions of lisse sheaves exist** on a nonempty connected regular Noetherian open
`U` of an integral scheme. -/
theorem exists_isFiniteLocallyConstant_isLatticeReduction (F : ProEtale.LisseSheaf ℓ U) :
    ∃ (Λ : Type (u + 1)) (_ : Field Λ) (_ : Finite Λ), ringChar Λ = ℓ ∧
      ∃ F₀ : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ),
        Scheme.IsFiniteLocallyConstantSheaf F₀ ∧ IsLatticeReduction Λ U ℓ F F₀ := by
  classical
  have hM := ProEtale.universalLisseMonodromy_isEquivalenceAt ℓ U
    (SeparableClosure C.functionField)
    (fieldGeometricPoint C.functionField (SeparableClosure C.functionField) ≫
      curveGenericPoint C U)
  obtain ⟨L, hL, bU, A, hA, hopen⟩ := exists_integral_matrices_isOpen_ker ℓ
    ((ProEtale.universalLisseMonodromy ℓ U (SeparableClosure C.functionField)).rep
      (fieldGeometricPoint C.functionField (SeparableClosure C.functionField) ≫
        curveGenericPoint C U) F) (hM.continuous_rep F)
  have := hL
  -- the reduction modulo `𝔪_L`, with values in `Λ = 𝒪_L/𝔪_L` lifted to `Type (u + 1)`
  let φΛ : PadicAlgCl.integers ℓ L →+*
      ULift.{u + 1} (IsLocalRing.ResidueField (PadicAlgCl.integers ℓ L)) :=
    ULift.ringEquiv.symm.toRingHom.comp (IsLocalRing.residue _)
  let χ := (Units.map (RingHom.mapMatrix (ULift.ringEquiv.symm.toRingHom :
      IsLocalRing.ResidueField (PadicAlgCl.integers ℓ L) →+*
        ULift.{u + 1} (IsLocalRing.ResidueField (PadicAlgCl.integers ℓ L)))).toMonoidHom).comp
    (residueMatrixHom A)
  have hχ (g) : (χ g : Matrix _ _ _) = (A g).map φΛ := rfl
  have hker : (residueMatrixHom A).ker ≤ χ.ker := fun g hg ↦ by
    rw [MonoidHom.mem_ker] at hg ⊢
    rw [MonoidHom.comp_apply, hg, map_one]
  -- the Galois cover of `U` trivializing the reduction
  obtain ⟨P, _, _, c, φ, x, hsurj, hφker, hx⟩ := exists_galoisCover_of_isOpen
    (fieldGeometricPoint C.functionField (SeparableClosure C.functionField) ≫
      curveGenericPoint C U) χ.ker (Subgroup.isOpen_mono hker hopen)
  let χ' := φ.liftOfRightInverse (Function.surjInv hsurj) (Function.rightInverse_surjInv hsurj)
    ⟨χ, hφker⟩
  have hχ' (g) : χ' (φ g) = χ g :=
    φ.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hsurj) ⟨χ, hφker⟩ g
  -- the point `p₀` of the cover above `Spec K(C)^sep → U`
  obtain ⟨p₀, hp₀, hx₀⟩ := exists_genericLift C.functionField (SeparableClosure C.functionField)
    (curveGenericPoint C U) c x
  refine ⟨ULift.{u + 1} (IsLocalRing.ResidueField (PadicAlgCl.integers ℓ L)), inferInstance,
    inferInstance, ?_, (c.associatedModuleFunctorOver _).obj (Rep.of (unitsMatrixRep χ')),
    c.isFiniteLocallyConstantSheaf_associatedModuleFunctorOver _ _, L, hL, φΛ, _,
    bU.map (ProEtale.LisseMonodromy.upperStarStalkLinearEquiv (curveGenericPoint C U)
      (fieldGeometricPoint C.functionField (SeparableClosure C.functionField)) F),
    torsionGenericBasis U c χ' p₀ hp₀, fun σ ↦ A (genericPathHom U σ), fun σ ↦
      ⟨(toMatrix_genericMonodromy U ℓ F bU σ).trans (hA _), ?_⟩⟩
  · have : CharP (IsLocalRing.ResidueField (PadicAlgCl.integers ℓ L)) ℓ :=
      ringChar.of_eq (ringChar_residueField ℓ L)
    exact ringChar.eq _ ℓ
  · rw [toMatrix_torsionGenericBasis U c χ' p₀ hp₀ σ (φ (genericPathHom U σ))
      (galoisOverHom_left_comp_eq _ _ _ c x p₀ hp₀ hx₀ σ _ (hx (genericPathHom U σ))), hχ', hχ]

end Main

/-- **Lattice reductions of lisse sheaves on a curve exist**, and constant sheaves are lattice
reductions of `ℚ̄_ℓ`. -/
theorem lisseLatticeReduction : LisseLatticeReductionStatement.{u} := by
  intro k _ _ ℓ _ _ X _ _ _ _ _ U _
  refine ⟨fun F ↦ ?_, fun Λ _ _ hΛ ↦
    constantTorsionSheaf_isFiniteLocallyConstant_isLatticeReduction Λ U ℓ hΛ⟩
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : IsNoetherian X.left := {}
  have : CompactSpace (U : Scheme.{u}) :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact (U : Set X.left))
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  have : IsRegular (U : Scheme.{u}) := IsRegular.of_smooth (U.ι ≫ X.hom)
  have : IsIntegral (U : Scheme.{u}) := isIntegral_of_isOpenImmersion U.ι
  exact exists_isFiniteLocallyConstant_isLatticeReduction U ℓ F

end Langlands.Henniart.Laumon
