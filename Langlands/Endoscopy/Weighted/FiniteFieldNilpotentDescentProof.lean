import Langlands.Endoscopy.Weighted.FacetNilpotentLeading
import Langlands.GroupScheme.MatrixRepresentation.FiniteFieldHilbertMumford.RationalContraction
import Langlands.GroupScheme.MatrixRepresentation.IntertwinerTransport
import Langlands.GroupScheme.Lie.ElementCentralizerRepresentability
import Langlands.GroupScheme.Lie.ScalarExtensionCoordinates
import Langlands.GroupScheme.Lie.Functoriality
import Langlands.GroupScheme.Lie.CocharacterGrading
import Langlands.GroupScheme.Dynamic.LieProof
import Langlands.Geometry.Building.KPParahoricContractionProof

/-! # Finite-field descent of contraction for Lie vectors -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Endoscopy.Weighted.Facet

open Langlands.GroupScheme Langlands.Geometry.Building

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 100000

/-- The base change of an affine group scheme along a field extension is affine. -/
local instance nilpotentDescentAffineBaseChange {k K : Type u} [Field k] [Field K] [Algebra k K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap k K)).obj G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap k K))
  infer_instance

namespace NilpotentDescent

section Laurent

variable (F : Type u) [Field F]

/-- The power character `t ↦ t ^ n` takes the value `T ^ n` at the Laurent point. -/
theorem characterValue_powerHom_laurentGmPoint (n : ℤ) :
    (Lie.characterValue (Gm.powerHom (Spec (CommRingCat.of F)) n)
        (Dynamic.CocharacterWeights.laurentGmPoint (k := F) F) : LaurentPolynomial F) =
      LaurentPolynomial.T n := by
  have h1 : Dynamic.CocharacterWeights.laurentGmPoint (k := F) F ≫
      (CommGroupScheme.groupHom (Gm.powerHom (Spec (CommRingCat.of F)) n)).hom.hom =
      Dynamic.CocharacterWeights.laurentGmPoint (k := F) F ^ n := by
    rw [Gm.powerHom_apply, comp_groupHom_zsmul]
    congr 1
  rw [Lie.characterValue, h1, map_zpow, Dynamic.CocharacterWeights.affinePointsEquiv_laurentGmPoint]
  exact Gm.relativeCoordUnit_zpow_val F n

/-- The coefficient of `T ^ m` in `T ^ n * C a`. -/
theorem coeff_T_mul_C (n m : ℤ) (a : F) :
    (LaurentPolynomial.T n * LaurentPolynomial.C a : LaurentPolynomial F).coeff m =
      if m = n then a else 0 := by
  rw [mul_comm, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  by_cases h : m = n
  · subst h
    simp
  · simp [h, Ne.symm h]

variable {F} {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

/-- On a weight vector of weight `t ↦ t ^ n`, the Laurent point of the cocharacter acts by
`T ^ n`. -/
theorem adjoint_laurent_of_mem (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) (n : ℤ)
    {X : Additive (lieKernel G F)} (hX : X ∈ weightSpace χ (Gm.powerHom _ n)) :
    adjoint G (LaurentPolynomial F)
        (Dynamic.CocharacterWeights.laurentGmPoint (k := F) F ≫ χ.hom.hom)
        (lieKernelMapLinear G (Algebra.ofId F (LaurentPolynomial F)) X) =
      (LaurentPolynomial.T n : LaurentPolynomial F) •
        lieKernelMapLinear G (Algebra.ofId F (LaurentPolynomial F)) X := by
  have h := (mem_weightSpace.mp hX) (LaurentPolynomial F)
    (Dynamic.CocharacterWeights.laurentGmPoint (k := F) F)
  rw [characterValue_powerHom_laurentGmPoint] at h
  exact h

end Laurent

section Coordinates

variable {R : CommRingCat.{u}} {H : GroupScheme (Spec R)} [IsAffineHom H.X.hom] {d : ℕ}

/-- Natural Lie coordinates of a scalar multiple, read at one index. -/
theorem equiv_smul_apply (c : Lie.FiniteCoordinates H d) (A : CommAlgCat.{u} R) (a : A)
    (Z : Additive (lieKernel H A)) (j : Fin d) :
    c.equiv A (a • Z) j = a * c.equiv A Z j :=
  congrFun ((c.equiv A).map_smul a Z) j

end Coordinates

section Coefficients

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {d : ℕ} (c : Lie.FiniteCoordinates G d)

local notation "LF" => CommAlgCat.of (CommRingCat.of F) (LaurentPolynomial F)
local notation "FF" => CommAlgCat.of (CommRingCat.of F) F

/-- The natural coordinates of a base-field Lie vector, extended to Laurent polynomials, are
constant. -/
theorem equiv_laurent_base (X : Additive (lieKernel G F)) :
    c.equiv LF (lieKernelMapLinear G (Algebra.ofId F (LaurentPolynomial F)) X) =
      fun i => LaurentPolynomial.C (c.equiv FF X i : F) :=
  c.naturality (CommAlgCat.ofHom (Algebra.ofId F (LaurentPolynomial F))) X

/-- The Laurent orbit vector of the adjoint representation in natural coordinates is the
coordinate vector of the adjoint action of the Laurent point of the cocharacter. -/
theorem cocharacterOrbitVector_adjoint (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (X : Additive (lieKernel G F)) :
    (Lie.adjointRepresentation c).cocharacterOrbitVector χ (c.equiv FF X) =
      c.equiv LF (adjoint G (LaurentPolynomial F)
        (Dynamic.CocharacterWeights.laurentGmPoint (k := F) F ≫ χ.hom.hom)
        (lieKernelMapLinear G (Algebra.ofId F (LaurentPolynomial F)) X)) := by
  have h := Lie.adjointRepresentation_affineAction c LF
    (Dynamic.CocharacterWeights.laurentGmPoint (k := F) F ≫ χ.hom.hom)
    (lieKernelMapLinear G (Algebra.ofId F (LaurentPolynomial F)) X)
  rw [equiv_laurent_base] at h
  exact h

/-- The coefficient of `T ^ m` in the Laurent orbit of a Lie vector is the coordinate vector of
its weight-`m` component. -/
theorem coeff_adjoint_laurent [LocallyOfFiniteType G.X.hom]
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) (X : Additive (lieKernel G F))
    (j : Fin d) (m : ℤ) :
    (c.equiv LF (adjoint G (LaurentPolynomial F)
        (Dynamic.CocharacterWeights.laurentGmPoint (k := F) F ≫ χ.hom.hom)
        (lieKernelMapLinear G (Algebra.ofId F (LaurentPolynomial F)) X)) j :
          LaurentPolynomial F).coeff m =
      c.equiv FF (DynamicLie.weightCoeffs F G χ X (fun _ => m)) j := by
  have hX : X ∈ ⨆ n : ℤ, weightSpace χ (Gm.powerHom (Spec (CommRingCat.of F)) n) := by
    rw [Lie.iSup_weightSpace_powerHom_eq_top χ]
    exact Submodule.mem_top
  refine Submodule.iSup_induction _ (motive := fun Y =>
    (c.equiv LF (adjoint G (LaurentPolynomial F)
        (Dynamic.CocharacterWeights.laurentGmPoint (k := F) F ≫ χ.hom.hom)
        (lieKernelMapLinear G (Algebra.ofId F (LaurentPolynomial F)) Y)) j :
          LaurentPolynomial F).coeff m =
      c.equiv FF (DynamicLie.weightCoeffs F G χ Y (fun _ => m)) j) hX ?_ ?_ ?_
  · intro n Y hY
    beta_reduce at hY ⊢
    have h1 : c.equiv LF (adjoint G (LaurentPolynomial F)
        (Dynamic.CocharacterWeights.laurentGmPoint (k := F) F ≫ χ.hom.hom)
        (lieKernelMapLinear G (Algebra.ofId F (LaurentPolynomial F)) Y)) j =
        (LaurentPolynomial.T n : LaurentPolynomial F) *
          LaurentPolynomial.C (c.equiv FF Y j : F) := by
      rw [adjoint_laurent_of_mem χ n hY]
      exact (equiv_smul_apply c LF _ _ j).trans
        (congrArg (fun v : Fin d → LF => (LaurentPolynomial.T n : LF) * v j)
          (equiv_laurent_base c Y))
    rw [h1, coeff_T_mul_C, DynamicLie.weightCoeffs_apply_of_mem F G χ Y n m hY]
    by_cases hmn : m = n
    · rw [ite_eq_left hmn, ite_eq_left hmn]
    · rw [ite_eq_right hmn, ite_eq_right hmn]
      exact (congrFun (c.equiv FF).map_zero j).symm
  · have hw : DynamicLie.weightCoeffs F G χ 0 = 0 := LinearMap.map_zero _
    rw [hw, Finsupp.zero_apply, LinearEquiv.map_zero (c.equiv FF),
      LinearMap.map_zero (lieKernelMapLinear G (Algebra.ofId F (LaurentPolynomial F))),
      LinearMap.map_zero (adjoint G (LaurentPolynomial F) _), LinearEquiv.map_zero (c.equiv LF)]
    rfl
  · intro Y Z hY hZ
    have hw : DynamicLie.weightCoeffs F G χ (Y + Z) =
        DynamicLie.weightCoeffs F G χ Y + DynamicLie.weightCoeffs F G χ Z :=
      LinearMap.map_add _ Y Z
    rw [hw, Finsupp.add_apply, LinearEquiv.map_add (c.equiv FF), Pi.add_apply,
      LinearMap.map_add (lieKernelMapLinear G (Algebra.ofId F (LaurentPolynomial F))),
      LinearMap.map_add (adjoint G (LaurentPolynomial F) _), LinearEquiv.map_add (c.equiv LF),
      Pi.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact congrArg₂ (fun a b : F => a + b) hY hZ

/-- A Lie vector whose Laurent orbit under a cocharacter has no coefficient of nonpositive
degree lies in the positive Lie algebra of the cocharacter. -/
theorem mem_cocharacterPositiveLie_of_coeff [LocallyOfFiniteType G.X.hom]
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) (X : Additive (lieKernel G F))
    (h : ∀ (j : Fin d) (m : ℤ), m ≤ 0 →
      ((Lie.adjointRepresentation c).cocharacterOrbitVector χ (c.equiv FF X) j).coeff m = 0) :
    X ∈ cocharacterPositiveLie χ := by
  rw [cocharacterPositiveLie_eq_iSup_succ]
  refine (DynamicLie.mem_iSup_weightSpace_iff F G χ (fun n : ℕ => (n : ℤ) + 1) X).mpr ?_
  intro n hn
  have hn0 : n ≤ 0 := by
    by_contra hpos
    refine hn ⟨(n - 1).toNat, ?_⟩
    show ((n - 1).toNat : ℤ) + 1 = n
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  have hz : c.equiv FF (DynamicLie.weightCoeffs F G χ X (fun _ => n)) = 0 := by
    funext j
    rw [← coeff_adjoint_laurent c χ X j n, ← cocharacterOrbitVector_adjoint c χ X]
    exact h j n hn0
  exact (c.equiv FF).map_eq_zero_iff.mp hz

end Coefficients

section Seed

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G : GroupScheme (Spec (CommRingCat.of k))}

local notation "GK" => Functor.obj (GroupScheme.baseChange (algebraBaseMap k K)) G

set_option backward.isDefEq.respectTransparency true in
private theorem laurentGmPoint_eq_universalPoint :
    Dynamic.CocharacterWeights.laurentGmPoint (k := K) K =
      (GaloisCocharacterDescent.laurentAffineIso K).hom ≫ Gm.laurentPoint K := by
  let R := CommRingCat.of K
  let B := CommRingCat.of (LaurentPolynomial K)
  let f : Spec B ⟶ Spec R := Dynamic.CocharacterWeights.testMap (k := K) (LaurentPolynomial K)
  let g : Spec B ⟶ Spec R := Gm.laurentStructure R
  let h : Over.mk f ⟶ Over.mk g := (GaloisCocharacterDescent.laurentAffineIso K).hom
  have hl : h.left = Spec.map (𝟙 B) := by
    change 𝟙 (Spec B) = Spec.map (𝟙 B)
    exact (Spec.map_id B).symm
  change Dynamic.CocharacterWeights.laurentGmPoint (k := K) K = h ≫ Gm.laurentPoint K
  apply (Gm.affinePointsEquiv f).injective
  have hv := Gm.affinePointsEquiv_naturality_of_left (𝟙 B) h hl (Gm.laurentPoint K)
  rw [hv]
  apply Units.ext
  exact (congrArg Units.val (Dynamic.CocharacterWeights.affinePointsEquiv_laurentGmPoint K)).trans
    (Gm.affinePointsEquiv_universalPoint R).symm

set_option backward.isDefEq.respectTransparency true in
private theorem affineBaseChangeEquiv_laurentGmPoint
    (χ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ GK) :
    Lie.affineBaseChangeEquiv k K G (LaurentPolynomial K)
      (Dynamic.CocharacterWeights.laurentGmPoint (k := K) K ≫ χ.hom.hom) =
        GaloisCocharacterDescent.universalValue k K G χ := by
  apply Over.OverMorphism.ext
  rw [Lie.affineBaseChangeEquiv_left, laurentGmPoint_eq_universalPoint]
  change _ =
    𝟙 _ ≫ (Gm.laurentPoint K ≫ χ.hom.hom).left ≫
      Limits.pullback.fst G.X.hom (algebraBaseMap k K)
  simp only [Over.comp_left]
  rfl

variable [IsAffineHom G.X.hom] {d : ℕ} (c : Lie.FiniteCoordinates G d)

local notation "LK" => CommAlgCat.of (CommRingCat.of k) (LaurentPolynomial K)
local notation "FK" => CommAlgCat.of (CommRingCat.of k) K
local notation "Fk" => CommAlgCat.of (CommRingCat.of k) k

/-- If the extension of a ground-field Lie vector lies in the positive Lie algebra of a
cocharacter over the extension field, then the orbit of its coordinate vector under that
cocharacter has order at least one in the base-changed adjoint representation. -/
theorem orbitOrderAtLeast_one_of_extension (χ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ GK) (X : Additive (lieKernel G k))
    (hX : (Lie.kernelBaseChangeLinearEquiv k K G K).symm
      (lieKernelMapLinear G (Algebra.ofId k K) X) ∈ cocharacterPositiveLie χ) :
    ((Lie.adjointRepresentation c).baseChange (algebraBaseMap k K)).CocharacterOrbitOrderAtLeast
      χ (fun i => algebraMap k K (c.equiv Fk X i)) 1 := by
  intro j m hm
  have hv : (fun i => algebraMap k (LaurentPolynomial K) (c.equiv Fk X i)) =
      c.equiv LK (Lie.kernelBaseChangeLinearEquiv k K G (LaurentPolynomial K)
        (lieKernelMapLinear GK (Algebra.ofId K (LaurentPolynomial K))
          ((Lie.kernelBaseChangeLinearEquiv k K G K).symm
            (lieKernelMapLinear G (Algebra.ofId k K) X)))) := by
    rw [Lie.kernelBaseChangeLinearEquiv_naturality, LinearEquiv.apply_symm_apply,
      Lie.lieKernelMapLinear_base]
    exact (c.naturality (CommAlgCat.ofHom (Algebra.ofId k (LaurentPolynomial K))) X).symm
  have horbit :
      ((Lie.adjointRepresentation c).baseChange (algebraBaseMap k K)).cocharacterOrbitVector χ
        (fun i => algebraMap k K (c.equiv Fk X i)) =
      c.equiv LK (Lie.kernelBaseChangeLinearEquiv k K G (LaurentPolynomial K)
        (adjoint GK (LaurentPolynomial K)
          (Dynamic.CocharacterWeights.laurentGmPoint (k := K) K ≫ χ.hom.hom)
          (lieKernelMapLinear GK (Algebra.ofId K (LaurentPolynomial K))
            ((Lie.kernelBaseChangeLinearEquiv k K G K).symm
              (lieKernelMapLinear G (Algebra.ofId k K) X))))) := by
    rw [MatrixRepresentation.cocharacterOrbitVector_eq_universalValue
        (Lie.adjointRepresentation c) χ (c.equiv Fk X),
      ← affineBaseChangeEquiv_laurentGmPoint, hv, Lie.adjointRepresentation_affineAction,
      Lie.kernelBaseChangeLinearEquiv_adjoint]
  rw [horbit]
  rw [cocharacterPositiveLie_eq_iSup_succ] at hX
  refine Submodule.iSup_induction _ (motive := fun Y =>
    (c.equiv LK (Lie.kernelBaseChangeLinearEquiv k K G (LaurentPolynomial K)
      (adjoint GK (LaurentPolynomial K)
        (Dynamic.CocharacterWeights.laurentGmPoint (k := K) K ≫ χ.hom.hom)
        (lieKernelMapLinear GK (Algebra.ofId K (LaurentPolynomial K)) Y))) j :
          LaurentPolynomial K).coeff m = 0) hX ?_ ?_ ?_
  · intro n Y hY
    beta_reduce at hY ⊢
    have key : c.equiv LK (Lie.kernelBaseChangeLinearEquiv k K G (LaurentPolynomial K)
        (adjoint GK (LaurentPolynomial K)
          (Dynamic.CocharacterWeights.laurentGmPoint (k := K) K ≫ χ.hom.hom)
          (lieKernelMapLinear GK (Algebra.ofId K (LaurentPolynomial K)) Y))) j =
        (LaurentPolynomial.T ((n : ℤ) + 1) : LaurentPolynomial K) *
          LaurentPolynomial.C (c.equiv FK (Lie.kernelBaseChangeLinearEquiv k K G K Y) j : K) := by
      rw [adjoint_laurent_of_mem χ ((n : ℤ) + 1) hY, LinearEquiv.map_smul,
        Lie.kernelBaseChangeLinearEquiv_naturality]
      exact (equiv_smul_apply c LK _ _ j).trans
        (congrArg (fun v : Fin d → LK => (LaurentPolynomial.T ((n : ℤ) + 1) : LK) * v j)
          (c.naturality (CommAlgCat.ofHom
            ((Algebra.ofId K (LaurentPolynomial K)).restrictScalars k))
            (Lie.kernelBaseChangeLinearEquiv k K G K Y)))
    rw [key, coeff_T_mul_C, ite_eq_right (show ¬ m = (n : ℤ) + 1 by omega)]
  · rw [LinearMap.map_zero (lieKernelMapLinear GK (Algebra.ofId K (LaurentPolynomial K))),
      LinearMap.map_zero (adjoint GK (LaurentPolynomial K) _),
      LinearEquiv.map_zero (Lie.kernelBaseChangeLinearEquiv k K G (LaurentPolynomial K)),
      LinearEquiv.map_zero (c.equiv LK)]
    rfl
  · intro Y Z hY hZ
    rw [LinearMap.map_add (lieKernelMapLinear GK (Algebra.ofId K (LaurentPolynomial K))),
      LinearMap.map_add (adjoint GK (LaurentPolynomial K) _),
      LinearEquiv.map_add (Lie.kernelBaseChangeLinearEquiv k K G (LaurentPolynomial K)),
      LinearEquiv.map_add (c.equiv LK), Pi.add_apply, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply]
    exact (congrArg₂ (fun a b : K => a + b) hY hZ).trans (add_zero (0 : K))

end Seed

section Transport

variable {F : Type u} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

/-- The Lie map of an isomorphism followed by that of its inverse is the identity. -/
theorem targetMapLinear_inv_hom (ψ : G ≅ H) (Y : Additive (lieKernel G F)) :
    Lie.targetMapLinear ψ.inv F (Lie.targetMapLinear ψ.hom F Y) = Y := by
  apply Additive.toMul.injective
  apply Subtype.ext
  change (Y.toMul.val ≫ ψ.hom.hom.hom) ≫ ψ.inv.hom.hom = Y.toMul.val
  rw [Category.assoc, ← Grp.comp_hom_hom, Iso.hom_inv_id, Grp.id_hom_hom, Category.comp_id]

/-- A Lie vector whose image under an isomorphism lies in the positive Lie algebra of a
cocharacter lies in the positive Lie algebra of the transported cocharacter. -/
theorem mem_cocharacterPositiveLie_of_iso (ψ : G ≅ H)
    (ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ H) {Y : Additive (lieKernel G F)}
    (hY : Lie.targetMapLinear ψ.hom F Y ∈ cocharacterPositiveLie ν) :
    Y ∈ cocharacterPositiveLie (ν ≫ ψ.inv) := by
  have hle : ∀ n : ℕ, weightSpace ν (Gm.powerHom _ (n + 1)) ≤
      (weightSpace (ν ≫ ψ.inv) (Gm.powerHom _ (n + 1))).comap (Lie.targetMapLinear ψ.inv F) :=
    fun n _ hx => lieKernelHomLinear_mem_weightSpace ψ.inv ν _ hx
  have key : (⨆ n : ℕ, weightSpace ν (Gm.powerHom _ (n + 1))) ≤
      (⨆ n : ℕ, weightSpace (ν ≫ ψ.inv) (Gm.powerHom _ (n + 1))).comap
        (Lie.targetMapLinear ψ.inv F) :=
    iSup_le fun n => (hle n).trans (Submodule.comap_mono
      (le_iSup (fun n : ℕ => weightSpace (ν ≫ ψ.inv) (Gm.powerHom _ (n + 1))) n))
  rw [cocharacterPositiveLie_eq_iSup_succ] at hY ⊢
  have h := key hY
  rwa [Submodule.mem_comap, targetMapLinear_inv_hom] at h

end Transport

end NilpotentDescent

open NilpotentDescent in
/-- **Finite-field descent of contraction for Lie vectors.** Over a finite field `k`, a Lie
vector of a connected reductive group that becomes contracted by a cocharacter over an
algebraic closure, after an isomorphism of the base change with another group, is contracted
by a cocharacter defined over `k`. -/
theorem finiteFieldNilpotentDescent : FiniteFieldNilpotentDescentStatement.{u} := by
  rintro k _ _ G _ hG H _ ψ X ⟨ν, hν⟩
  have : LocallyOfFiniteType G.X.hom := by
    have := hG.smooth
    infer_instance
  let c := Lie.finiteCoordinates G
  have hXK : (Lie.kernelBaseChangeLinearEquiv k (AlgebraicClosure k) G (AlgebraicClosure k)).symm
      (lieKernelMapLinear G (Algebra.ofId k (AlgebraicClosure k)) X) ∈
        cocharacterPositiveLie (ν ≫ ψ.inv) :=
    mem_cocharacterPositiveLie_of_iso ψ ν hν
  obtain ⟨χ, hχ⟩ := MatrixRepresentation.hasRationalLaurentContraction_of_geometricContraction hG
    (Lie.adjointRepresentation c) (c.equiv (CommAlgCat.of (CommRingCat.of k) k) X)
    ⟨ν ≫ ψ.inv, orbitOrderAtLeast_one_of_extension c (ν ≫ ψ.inv) X hXK⟩
  exact ⟨χ, mem_cocharacterPositiveLie_of_coeff c χ X fun j m hm => hχ j m hm⟩

end Langlands.Endoscopy.Weighted.Facet
