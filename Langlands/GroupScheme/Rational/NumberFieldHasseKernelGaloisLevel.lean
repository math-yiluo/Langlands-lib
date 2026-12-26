import Langlands.GroupScheme.Rational.NumberFieldHasseKernelGalois
import Langlands.GroupScheme.Rational.NumberFieldFiniteGaloisRepresentative
import Langlands.GroupScheme.GaloisCocycleRefinement
import Langlands.GroupScheme.GaloisCocycleLocalTrivialization
import Langlands.GroupScheme.GaloisCocycleFiniteRecovery
import Langlands.Endoscopy.LocalDuality.InnerFormH1FiniteGalois

/-! # Finite Galois levels of everywhere locally trivial torsor classes -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain Opposite
open Langlands.Endoscopy Langlands.Galois
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.GroupScheme.NumberFieldHasseKernelGaloisLevel

open NumberFieldHasseKernel GaloisCocycle

section Embedding

variable {F L M : Type} [Field F] [Field L] [Field M] [Algebra F L] [Algebra F M]

/-- The algebra embedding underlying a morphism of field covers. -/
def coverEmbedding (r : cover F M ⟶ cover F L) : L →ₐ[F] M :=
  ((algSpec.fullyFaithful (R := CommRingCat.of F)).preimage r).unop.hom

theorem map_coverEmbedding (r : cover F M ⟶ cover F L) :
    (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom (coverEmbedding r)).op = r := by
  conv_rhs => rw [← (algSpec.fullyFaithful (R := CommRingCat.of F)).map_preimage r]
  rfl

/-- A morphism of field covers as the refinement map of the algebra structure it induces. -/
theorem coverMap_eq (r : cover F M ⟶ cover F L) :
    letI : Algebra L M := (coverEmbedding r).toAlgebra
    haveI : IsScalarTower F L M :=
      IsScalarTower.of_algebraMap_eq fun x => ((coverEmbedding r).commutes x).symm
    coverMap F L M = r := by
  let _ : Algebra L M := (coverEmbedding r).toAlgebra
  have : IsScalarTower F L M :=
    IsScalarTower.of_algebraMap_eq fun x => ((coverEmbedding r).commutes x).symm
  exact map_coverEmbedding r

end Embedding

section Restriction

variable {F L M : Type} [Field F] [Field L] [Field M] [Algebra F L] [Algebra F M]
  [Algebra L M] [IsScalarTower F L M] [FiniteDimensional F L] [Normal F L]

/-- Restriction of automorphisms to a finite normal subextension is locally constant. -/
theorem isLocallyConstant_restrictNormal :
    IsLocallyConstant (fun σ : M ≃ₐ[F] M => σ.restrictNormal L) := by
  have hcont : Continuous (AlgEquiv.restrictNormalHom (F := F) (K₁ := M) L) := by
    apply continuous_of_continuousAt_one _ (continuousAt_def.mpr _)
    intro N hN
    rw [krullTopology_mem_nhds_one_iff]
    let E : IntermediateField F M := (IsScalarTower.toAlgHom F L M).fieldRange
    have : FiniteDimensional F E :=
      (IsScalarTower.toAlgHom F L M).equivFieldRange.toLinearEquiv.finiteDimensional
    refine ⟨E, inferInstance, fun σ hσ => ?_⟩
    have h1 : AlgEquiv.restrictNormalHom (F := F) (K₁ := M) L σ = 1 := by
      ext x
      apply (algebraMap L M).injective
      change algebraMap L M (σ.restrictNormal L x) = algebraMap L M x
      rw [AlgEquiv.restrictNormal_commutes]
      exact hσ ⟨algebraMap L M x, x, rfl⟩
    have hN1 := mem_of_mem_nhds hN
    rw [map_one] at hN1
    change AlgEquiv.restrictNormalHom (F := F) (K₁ := M) L σ ∈ N
    rw [h1]
    exact hN1
  exact (IsLocallyConstant.of_discrete id).comp_continuous hcont

end Restriction

section Level

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- The Galois class of a torsor class, computed from any cohomologous cocycle. -/
theorem galoisClass_mk_of_cohomologous (ξ : Cocycle G (cover F (AlgebraicClosure F)))
    (hξ : ξ.LocallyTrivial) (ζ : Cocycle G (cover F (AlgebraicClosure F)))
    (h : ξ.Cohomologous ζ) :
    galoisClass G (NumberFieldHasseKernel.mk ξ hξ) =
      Quotient.mk _ (TwistedConjugacy.schemeValues ζ) :=
  congrArg TwistedConjugacy.schemeClasses
    (Quotient.sound (s := Cocycle.cohomologySetoid G (cover F (AlgebraicClosure F))) h)

/-- **Finite Galois level.** Every everywhere locally trivial cocycle on the algebraic-closure
cover is cohomologous to the refinement of an everywhere locally trivial cocycle on the cover
of a finite Galois subextension. -/
theorem exists_level [IsAffineHom G.X.hom] [Smooth G.X.hom]
    (ξ : Cocycle G (cover F (AlgebraicClosure F))) (hξ : ξ.LocallyTrivial) :
    ∃ (E : IntermediateField F (AlgebraicClosure F)) (_ : FiniteDimensional F E)
      (_ : IsGalois F E) (ν : Cocycle G (cover F E)),
      ν.LocallyTrivial ∧ ξ.Cohomologous (ν.refine (coverMap F E (AlgebraicClosure F))) := by
  obtain ⟨R⟩ := Cocycle.exists_finiteGaloisRepresentative ξ hξ
  let r : cover F (AlgebraicClosure F) ⟶ cover F R.field := R.refinement
  let i := coverEmbedding r
  let E : IntermediateField F (AlgebraicClosure F) := i.fieldRange
  let e : R.field ≃ₐ[F] E := i.equivFieldRange
  have : FiniteDimensional F E := e.toLinearEquiv.finiteDimensional
  have : IsGalois F E := IsGalois.of_algEquiv e
  let q : cover F E ⟶ cover F R.field :=
    (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom e.toAlgHom).op
  have hq : coverMap F E (AlgebraicClosure F) ≫ q = R.refinement := by
    change _ = r
    rw [← map_coverEmbedding r]
    change (algSpec (CommRingCat.of F)).map _ ≫ (algSpec (CommRingCat.of F)).map _ = _
    rw [← Functor.map_comp]
    rfl
  refine ⟨E, inferInstance, inferInstance, R.cocycle.refine q, R.locallyTrivial.refine q, ?_⟩
  obtain ⟨f, hf⟩ := R.cohomologous
  refine ⟨f, fun a b => ?_⟩
  change R.cocycle.toFun ((a ≫ coverMap F E (AlgebraicClosure F)) ≫ q)
    ((b ≫ coverMap F E (AlgebraicClosure F)) ≫ q) = _
  rw [Category.assoc, Category.assoc, hq]
  exact hf a b

omit [NumberField F] in
/-- The values of a refined finite-level cocycle are locally constant. -/
theorem isLocallyConstant_value_refine (E : IntermediateField F (AlgebraicClosure F))
    [FiniteDimensional F E] [IsGalois F E] (ν : Cocycle G (cover F E)) :
    IsLocallyConstant (value (ν.refine (coverMap F E (AlgebraicClosure F)))) := by
  have h : value (ν.refine (coverMap F E (AlgebraicClosure F))) =
      (fun σ : E ≃ₐ[F] E => GaloisPoint.relativeExtend F E (AlgebraicClosure F) G (value ν σ)) ∘
        (fun σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F => σ.restrictNormal E) := by
    funext σ
    exact value_refine F E (AlgebraicClosure F) ν σ
  rw [h]
  exact isLocallyConstant_restrictNormal.comp _

end Level

section Local

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  (K : Type) [Field K] [Algebra F K] (j : AlgebraicClosure F →ₐ[F] AlgebraicClosure K)
  (E : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F E] [IsGalois F E]

omit [FiniteDimensional F E] in
/-- Restriction through the embedding `j` of the decomposition map. -/
theorem restrictNormal_decompositionMonoidHom (σ : Gal(AlgebraicClosure K/K)) :
    letI : Algebra E (AlgebraicClosure K) := (j.comp (IsScalarTower.toAlgHom F E _)).toAlgebra
    haveI : IsScalarTower F E (AlgebraicClosure K) := IsScalarTower.of_algebraMap_eq fun x =>
      ((j.comp (IsScalarTower.toAlgHom F E _)).commutes x).symm
    (decompositionMonoidHom K j σ).restrictNormal E = (σ.restrictScalars F).restrictNormal E := by
  let _ : Algebra E (AlgebraicClosure K) := (j.comp (IsScalarTower.toAlgHom F E _)).toAlgebra
  have : IsScalarTower F E (AlgebraicClosure K) := IsScalarTower.of_algebraMap_eq fun x =>
    ((j.comp (IsScalarTower.toAlgHom F E _)).commutes x).symm
  refine AlgEquiv.ext fun x => ?_
  apply (algebraMap E (AlgebraicClosure K)).injective
  rw [AlgEquiv.restrictNormal_commutes]
  change j (algebraMap E (AlgebraicClosure F) _) = _
  rw [AlgEquiv.restrictNormal_commutes, decompositionMonoidHom_apply]
  rfl

omit [NumberField F] [FiniteDimensional F E] [IsGalois F E] in
/-- Extension of coefficient points through `j`. -/
theorem affineMap_relativeExtend (g : G.affinePoints (CommAlgCat.of F E)) :
    letI : Algebra E (AlgebraicClosure K) := (j.comp (IsScalarTower.toAlgHom F E _)).toAlgebra
    haveI : IsScalarTower F E (AlgebraicClosure K) := IsScalarTower.of_algebraMap_eq fun x =>
      ((j.comp (IsScalarTower.toAlgHom F E _)).commutes x).symm
    Lie.affineMap G j (GaloisPoint.relativeExtend F E (AlgebraicClosure F) G g) =
      GaloisPoint.relativeExtend F E (AlgebraicClosure K) G g := by
  let _ : Algebra E (AlgebraicClosure K) := (j.comp (IsScalarTower.toAlgHom F E _)).toAlgebra
  have : IsScalarTower F E (AlgebraicClosure K) := IsScalarTower.of_algebraMap_eq fun x =>
    ((j.comp (IsScalarTower.toAlgHom F E _)).commutes x).symm
  change Lie.affineMap G j (Lie.affineMap G (IsScalarTower.toAlgHom F E (AlgebraicClosure F)) g) =
    Lie.affineMap G (IsScalarTower.toAlgHom F E (AlgebraicClosure K)) g
  rw [← Lie.affineMap_comp]
  rfl

omit [FiniteDimensional F E] in
/-- **Local triviality gives the Galois condition.** If a finite-level cocycle becomes trivial
over `K`, the values of its refinement to the algebraic closure are a coboundary after
restriction along the decomposition map of any embedding `j`. -/
theorem isLocallyTrivialAt_of_isTrivial (ν : Cocycle G (cover F E))
    (h : (ν.baseChangePullback (Spec.algebraMap F K)).IsTrivial) :
    IsLocallyTrivialAt G K j
      (TwistedConjugacy.schemeValues (ν.refine (coverMap F E (AlgebraicClosure F)))) := by
  let _ : Algebra E (AlgebraicClosure K) := (j.comp (IsScalarTower.toAlgHom F E _)).toAlgebra
  have : IsScalarTower F E (AlgebraicClosure K) := IsScalarTower.of_algebraMap_eq fun x =>
    ((j.comp (IsScalarTower.toAlgHom F E _)).commutes x).symm
  obtain ⟨a, ha⟩ := exists_galois_coboundary_of_baseChange_isTrivial (K := K)
    (M := AlgebraicClosure K) ν h
  refine ⟨a, fun σ => ?_⟩
  change Lie.affineMap G j (value (ν.refine (coverMap F E (AlgebraicClosure F)))
    (decompositionMonoidHom K j σ)) = _
  rw [value_refine, affineMap_relativeExtend, restrictNormal_decompositionMonoidHom]
  exact ha σ

end Local

section Range

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- **The Galois class lies in the Galois kernel.** -/
theorem galoisClass_mem_galoisKernel [IsAffineHom G.X.hom] [Smooth G.X.hom]
    (a : NumberFieldHasseKernel F G) : galoisClass G a ∈ GaloisKernel G := by
  obtain ⟨⟨ξ, hξ⟩⟩ := a
  obtain ⟨E, _, _, ν, hν, hc⟩ := exists_level ξ hξ
  refine ⟨TwistedConjugacy.schemeValues (ν.refine (coverMap F E (AlgebraicClosure F))),
    isLocallyConstant_value_refine E ν, (galoisClass_mk_of_cohomologous ξ hξ _ hc).symm,
    fun v => ?_, fun w _ => ?_⟩
  · exact isLocallyTrivialAt_of_isTrivial (v.adicCompletion F)
      ((PlaceEmbeddings.standard F).finite v) E ν (hν (.inr v))
  · exact isLocallyTrivialAt_of_isTrivial w.Completion
      ((PlaceEmbeddings.standard F).infinite w) E ν (hν (.inl w))

end Range

section Tower

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {E M : IntermediateField F (AlgebraicClosure F)} (h : E ≤ M)

/-- Refinement through an intermediate finite level. -/
theorem coverMap_comp_coverMap :
    letI : Algebra E M := (IntermediateField.inclusion h).toAlgebra
    haveI : IsScalarTower F E M := IsScalarTower.of_algebraMap_eq fun _ => rfl
    coverMap F M (AlgebraicClosure F) ≫ coverMap F E M = coverMap F E (AlgebraicClosure F) := by
  let _ : Algebra E M := (IntermediateField.inclusion h).toAlgebra
  have : IsScalarTower F E M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  change (algSpec (CommRingCat.of F)).map _ ≫ (algSpec (CommRingCat.of F)).map _ = _
  rw [← Functor.map_comp]
  rfl

/-- A cocycle refined through an intermediate level has the same values on every test
scheme. -/
theorem refine_refine_toFun (ν : Cocycle G (cover F E)) {Z : Over (Spec (CommRingCat.of F))}
    (a b : Z ⟶ cover F (AlgebraicClosure F)) :
    letI : Algebra E M := (IntermediateField.inclusion h).toAlgebra
    haveI : IsScalarTower F E M := IsScalarTower.of_algebraMap_eq fun _ => rfl
    ((ν.refine (coverMap F E M)).refine (coverMap F M (AlgebraicClosure F))).toFun a b =
      (ν.refine (coverMap F E (AlgebraicClosure F))).toFun a b := by
  let _ : Algebra E M := (IntermediateField.inclusion h).toAlgebra
  have : IsScalarTower F E M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  change ν.toFun ((a ≫ coverMap F M _) ≫ coverMap F E M) ((b ≫ coverMap F M _) ≫ coverMap F E M) =
    ν.toFun (a ≫ coverMap F E _) (b ≫ coverMap F E _)
  rw [Category.assoc, Category.assoc, coverMap_comp_coverMap h]

end Tower

section Injective

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}

omit [NumberField F] in
/-- Cohomologous cocycles stay cohomologous when either side is replaced by a cocycle with the
same values on every test scheme. -/
theorem cohomologous_congr {U : Over (Spec (CommRingCat.of F))} {ξ ξ' ζ ζ' : Cocycle G U}
    (hξ : ∀ {Z : Over (Spec (CommRingCat.of F))} (a b : Z ⟶ U), ξ.toFun a b = ξ'.toFun a b)
    (hζ : ∀ {Z : Over (Spec (CommRingCat.of F))} (a b : Z ⟶ U), ζ.toFun a b = ζ'.toFun a b)
    (h : ξ.Cohomologous ζ) : ξ'.Cohomologous ζ' := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f, fun a b => ?_⟩
  rw [← hζ, hf]
  change (a ≫ f)⁻¹ * ξ.toFun a b * (b ≫ f) = (a ≫ f)⁻¹ * ξ'.toFun a b * (b ≫ f)
  rw [hξ]

/-- **Comparison of two finite levels.** Two refined finite-level cocycles whose values differ
by a point of `G(F̄)` are cohomologous. -/
theorem cohomologous_of_value_eq [IsAffineHom G.X.hom] [Smooth G.X.hom]
    (E E' : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F E] [IsGalois F E]
    [FiniteDimensional F E'] [IsGalois F E'] (ν : Cocycle G (cover F E))
    (ν₂ : Cocycle G (cover F E')) (d : GeometricPoints G)
    (hd : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      value (ν₂.refine (coverMap F E' (AlgebraicClosure F))) σ =
        d⁻¹ * value (ν.refine (coverMap F E (AlgebraicClosure F))) σ * σ • d) :
    (ν.refine (coverMap F E (AlgebraicClosure F))).Cohomologous
      (ν₂.refine (coverMap F E' (AlgebraicClosure F))) := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  -- an open subgroup fixing `d`
  have hopen : IsOpen {σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F | σ • d = d} :=
    (Langlands.Endoscopy.LocalDuality.InnerFormGalois.isLocallyConstant_smul d).isOpen_fiber d
  have hnhds : {σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F | σ • d = d} ∈ nhds 1 :=
    hopen.mem_nhds (one_smul _ d)
  obtain ⟨L₀, hL₀f, hL₀n, hL₀⟩ := (krullTopology_mem_nhds_one_iff_of_normal F
    (AlgebraicClosure F) _).mp hnhds
  let M : IntermediateField F (AlgebraicClosure F) := E ⊔ E' ⊔ L₀
  have : FiniteDimensional F M := inferInstance
  have : Normal F M := inferInstance
  have : IsGalois F M := IsGalois.mk
  have hEM : E ≤ M := le_sup_left.trans le_sup_left
  have hE'M : E' ≤ M := le_sup_right.trans le_sup_left
  have hL₀M : L₀ ≤ M := le_sup_right
  let _ : Algebra E M := (IntermediateField.inclusion hEM).toAlgebra
  have : IsScalarTower F E M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : Algebra E' M := (IntermediateField.inclusion hE'M).toAlgebra
  have : IsScalarTower F E' M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let νM := ν.refine (coverMap F E M)
  let ν₂M := ν₂.refine (coverMap F E' M)
  have hfix : d ∈ GaloisPoint.relativeFixedSubgroup F M (AlgebraicClosure F) G := by
    intro σ
    exact hL₀ ((IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun x hx =>
      σ.commutes ⟨x, hL₀M hx⟩)
  let dM := GaloisPoint.relativeAlgebraicDescend F M (AlgebraicClosure F) G ⟨d, hfix⟩
  have hdM : GaloisPoint.relativeExtend F M (AlgebraicClosure F) G dM = d :=
    GaloisPoint.relativeExtend_relativeAlgebraicDescend F M (AlgebraicClosure F) G ⟨d, hfix⟩
  have hval : ∀ τ : M ≃ₐ[F] M, value ν₂M τ = value (νM.twist dM) τ := by
    intro τ
    obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := F)
      (K₁ := M) (E := AlgebraicClosure F) τ
    change value ν₂M (σ.restrictNormal M) = value (νM.twist dM) (σ.restrictNormal M)
    rw [value_twist]
    apply GaloisPoint.relativeExtend_injective F M (AlgebraicClosure F) G
    have h1 := value_refine F M (AlgebraicClosure F) ν₂M σ
    have h2 := value_refine F M (AlgebraicClosure F) νM σ
    have h3 := refine_refine_toFun hE'M ν₂ (𝟙 _) (arrow F (AlgebraicClosure F) σ)
    have h4 := refine_refine_toFun hEM ν (𝟙 _) (arrow F (AlgebraicClosure F) σ)
    have h5 := GaloisPoint.relativeExtend_conjugate F M (AlgebraicClosure F) G σ dM
    change value (ν₂M.refine _) σ = _ at h3
    change value (νM.refine _) σ = _ at h4
    rw [map_mul, map_mul, map_inv, h5, hdM]
    change GaloisPoint.relativeExtend F M (AlgebraicClosure F) G (value ν₂M (σ.restrictNormal M)) =
      d⁻¹ * GaloisPoint.relativeExtend F M (AlgebraicClosure F) G
        (value νM (σ.restrictNormal M)) * GaloisPoint.conjugate F (AlgebraicClosure F) G σ d
    rw [← h1, ← h2, h3, h4]
    exact hd σ
  have hcoh : νM.Cohomologous ν₂M := ⟨dM, fun a b => toFun_eq_of_value_eq ν₂M (νM.twist dM) hval a b⟩
  exact cohomologous_congr (refine_refine_toFun hEM ν) (refine_refine_toFun hE'M ν₂)
    (hcoh.refine (coverMap F M (AlgebraicClosure F)))

/-- **Injectivity of the Galois class.** -/
theorem galoisClass_injective [IsAffineHom G.X.hom] [Smooth G.X.hom] :
    Function.Injective (galoisClass G) := by
  rintro ⟨⟨ξ, hξ⟩⟩ ⟨⟨ζ, hζ⟩⟩ h
  obtain ⟨E, _, _, ν, -, hcξ⟩ := exists_level ξ hξ
  obtain ⟨E', _, _, ν₂, -, hcζ⟩ := exists_level ζ hζ
  have h' : (Quotient.mk _ (TwistedConjugacy.schemeValues
        (ν.refine (coverMap F E (AlgebraicClosure F)))) :
        TwistedConjugacy.H1 Gal(AlgebraicClosure F/F) (GeometricPoints G)) =
      Quotient.mk _ (TwistedConjugacy.schemeValues
        (ν₂.refine (coverMap F E' (AlgebraicClosure F)))) :=
    (galoisClass_mk_of_cohomologous ξ hξ _ hcξ).symm.trans
      (h.trans (galoisClass_mk_of_cohomologous ζ hζ _ hcζ))
  obtain ⟨d, hd⟩ := Quotient.exact h'
  have hcoh := cohomologous_of_value_eq E E' ν ν₂ d hd
  exact Quot.sound ((hcξ.trans hcoh).trans hcζ.symm)

end Injective

end Langlands.GroupScheme.NumberFieldHasseKernelGaloisLevel
