import Langlands.Shimura.LevelHeckeNumberFieldModelStatement
import Langlands.Shimura.LevelHeckeIrreducible
import Langlands.Shimura.LevelHeckeBasis
import Langlands.LinearAlgebra.MatrixActionFiniteFieldModel
import Langlands.Representation.Smooth.OrbitFieldModel
import Mathlib.Algebra.FreeAlgebra
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Langlands.Shimura.LevelHeckeAbsoluteIrreducibility

/-! # Number field models from rational Hecke structures -/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct
open Langlands.Compact.CharZero
open scoped Matrix

universe uG uV uK uM

namespace Langlands.Shimura.LevelHecke

section Complex

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V : Type uV} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V) (U : CompactOpenLevel G)

/-- The double coset operators span the endomorphisms of a nonzero finite-dimensional space of
fixed vectors of an irreducible smooth complex representation. -/
theorem span_heckeOperator_eq_top (hπ : IsSmooth π) (hirr : π.IsIrreducible)
    [Module.Finite ℂ (fixedVectors π U.subgroup)] (hfix : fixedVectors π U.subgroup ≠ ⊥) :
    Submodule.span ℂ (Set.range fun g : G => heckeOperator π U U g) = ⊤ := by
  have : IsSimpleModule (LevelHeckeAlgebra ℂ U.subgroup) (fixedVectors π U.subgroup) :=
    isSimpleModule_fixedVectors U π hπ hirr hfix
  have hs := surjective_action_of_simple_of_isAlgClosed (k := ℂ)
    (A := LevelHeckeAlgebra ℂ U.subgroup) (P := fixedVectors π U.subgroup)
  have hrange : (Set.range fun g : G => heckeOperator π U U g) =
      (Algebra.lsmul ℂ ℂ (fixedVectors π U.subgroup)
        (A := LevelHeckeAlgebra ℂ U.subgroup)).toLinearMap ''
        Set.range (fun g : G => (doubleCoset U g : LevelHeckeAlgebra ℂ U.subgroup)) := by
    rw [← Set.range_comp]
    congr 1
    funext g
    ext v
    simp [doubleCoset_smul]
  rw [hrange, ← Submodule.map_span, span_doubleCoset, Submodule.map_top,
    LinearMap.range_eq_top.mpr hs]

private theorem heckeOperator_equivFun_symm {I : Type*} [Fintype I] [DecidableEq I]
    (b : Module.Basis I ℂ (fixedVectors π U.subgroup)) (g : G) (y : I → ℂ) :
    heckeOperator π U U g (b.equivFun.symm y) =
      b.equivFun.symm (LinearMap.toMatrix b b (heckeOperator π U U g) *ᵥ y) := by
  have h := LinearMap.toMatrix_mulVec_repr b b (heckeOperator π U U g) (b.equivFun.symm y)
  have hy : ⇑(b.repr (b.equivFun.symm y)) = y := by
    rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  rw [hy] at h
  apply b.equivFun.injective
  rw [LinearEquiv.apply_symm_apply, Module.Basis.equivFun_apply, ← h]

/-- A Hecke-equivariant embedding of the fixed space into the scalar extension of a
finite-dimensional space over `K₀` produces matrices of the double coset operators, in one basis
of the fixed space, with entries in a field finite over a field finite over `K₀`. -/
private theorem exists_finiteField_heckeMatrices (hπ : IsSmooth π) (hirr : π.IsIrreducible)
    (hfix : fixedVectors π U.subgroup ≠ ⊥) {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (b : Module.Basis I ℂ (fixedVectors π U.subgroup))
    {K₀ : Type*} [Field K₀] [Algebra K₀ ℂ]
    {M : Type*} [AddCommGroup M] [Module K₀ M] [FiniteDimensional K₀ M]
    (T : G → Module.End K₀ M) (ι : fixedVectors π U.subgroup →ₗ[ℂ] ℂ ⊗[K₀] M)
    (hι : Function.Injective ι)
    (hT : ∀ g v, ι (heckeOperator π U U g v) = (T g).baseChange ℂ (ι v)) :
    ∃ (K : IntermediateField K₀ ℂ), FiniteDimensional K₀ K ∧
      ∃ (L : Type) (_ : Field L) (_ : Algebra K L), Module.Finite K L ∧
        ∃ (j : L →ₐ[K] ℂ) (N : G → Matrix I I L) (Uu : (Matrix I I ℂ)ˣ),
          ∀ g, (N g).map j = (Uu : Matrix I I ℂ) *
            LinearMap.toMatrix b b (heckeOperator π U U g) *
              ((Uu⁻¹ : (Matrix I I ℂ)ˣ) : Matrix I I ℂ) := by
  classical
  have : Module.Finite ℂ (fixedVectors π U.subgroup) := Module.Finite.of_injective ι hι
  let gen : G → Matrix I I ℂ := fun g => LinearMap.toMatrix b b (heckeOperator π U U g)
  let ρ₀ : FreeAlgebra K₀ G →ₐ[K₀] Matrix I I ℂ := FreeAlgebra.lift K₀ gen
  let a₀ : FreeAlgebra K₀ G →ₐ[K₀] Module.End K₀ M := FreeAlgebra.lift K₀ T
  let e : (I → ℂ) →ₗ[ℂ] ℂ ⊗[K₀] M := ι ∘ₗ b.equivFun.symm.toLinearMap
  have he : Function.Injective e := hι.comp b.equivFun.symm.injective
  have h₀ : ∀ x v, e (Matrix.toLin' (ρ₀ x) v) = (a₀ x).baseChange ℂ (e v) := by
    intro x
    induction x using FreeAlgebra.induction with
    | grade0 r =>
      intro v
      rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one (A := Matrix I I ℂ) r,
        Algebra.algebraMap_eq_smul_one (A := Module.End K₀ M) r, LinearMap.baseChange_smul,
        ← algebraMap_smul ℂ r (1 : Matrix I I ℂ), map_smul, Matrix.toLin'_one,
        LinearMap.smul_apply, LinearMap.id_apply, map_smul, LinearMap.smul_apply,
        Module.End.one_eq_id, LinearMap.baseChange_id, LinearMap.id_apply, algebraMap_smul]
    | grade1 g =>
      intro v
      simp only [ρ₀, a₀, FreeAlgebra.lift_ι_apply, e, LinearMap.comp_apply, LinearEquiv.coe_coe,
        Matrix.toLin'_apply]
      rw [← hT, heckeOperator_equivFun_symm]
    | mul x y hx hy =>
      intro v
      rw [map_mul, Matrix.toLin'_mul,
        LinearMap.comp_apply (Matrix.toLin' (ρ₀ x)) (Matrix.toLin' (ρ₀ y)) v, hx, hy, map_mul,
        LinearMap.baseChange_mul, Module.End.mul_apply]
    | add x y hx hy =>
      intro v
      rw [map_add, map_add, LinearMap.add_apply, map_add, hx, hy, map_add,
        LinearMap.baseChange_add, LinearMap.add_apply]
  let J : Ideal (FreeAlgebra K₀ G) := RingHom.ker a₀
  have hJ : ∀ x ∈ J, ρ₀ x = 0 := by
    intro x hx
    have hx' : a₀ x = 0 := hx
    have h1 : Matrix.toLin' (ρ₀ x) = 0 := by
      refine LinearMap.ext fun v => he ?_
      rw [h₀, hx', LinearMap.baseChange_zero, LinearMap.zero_apply, LinearMap.zero_apply,
        map_zero]
    simpa using h1
  let ρ : (FreeAlgebra K₀ G ⧸ J) →ₐ[K₀] Matrix I I ℂ := Ideal.Quotient.liftₐ J ρ₀ hJ
  let a : (FreeAlgebra K₀ G ⧸ J) →ₐ[K₀] Module.End K₀ M :=
    Ideal.Quotient.liftₐ J a₀ (fun x hx => hx)
  have ha : Function.Injective a := by
    refine (injective_iff_map_eq_zero a).mpr fun x hx => ?_
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact hx
  have : FiniteDimensional K₀ (FreeAlgebra K₀ G ⧸ J) :=
    Module.Finite.of_injective a.toLinearMap ha
  have hρ : ∀ y, ρ (Ideal.Quotient.mk J y) = ρ₀ y := fun y => rfl
  have hrel : ∀ x, ∀ v, e (Matrix.toLin' (ρ x) v) = (a x).baseChange ℂ (e v) := by
    intro x v
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact h₀ y v
  have hgen : ∀ g, ρ (Ideal.Quotient.mk J (FreeAlgebra.ι K₀ g)) = gen g := by
    intro g
    rw [hρ]
    exact FreeAlgebra.lift_ι_apply gen g
  have hspan : Submodule.span ℂ (Set.range ρ) = ⊤ := by
    apply top_unique
    have h1 : Set.range gen ⊆ Set.range ρ := by
      rintro _ ⟨g, rfl⟩
      exact ⟨_, hgen g⟩
    calc (⊤ : Submodule ℂ (Matrix I I ℂ))
        = Submodule.map (LinearMap.toMatrix b b).toLinearMap ⊤ := by
          rw [Submodule.map_top, LinearEquiv.range]
      _ = Submodule.map (LinearMap.toMatrix b b).toLinearMap
            (Submodule.span ℂ (Set.range fun g : G => heckeOperator π U U g)) := by
          rw [span_heckeOperator_eq_top π U hπ hirr hfix]
      _ = Submodule.span ℂ (Set.range gen) := by
          rw [Submodule.map_span, ← Set.range_comp]
          rfl
      _ ≤ Submodule.span ℂ (Set.range ρ) := Submodule.span_mono h1
  obtain ⟨K, hK, L, _, _, hL, j, ρL, Uu, hU⟩ :=
    Langlands.LinearAlgebra.exists_finiteField_matrixAction_of_intertwines_baseChange
      ρ a hspan e he hrel
  refine ⟨K, hK, L, inferInstance, inferInstance, hL, j,
    fun g => ρL (Ideal.Quotient.mk J (FreeAlgebra.ι K₀ g)), Uu, fun g => ?_⟩
  rw [hU, hgen]

/-- Matrices of the double coset operators that, after one change of basis of the fixed space,
have entries in a field `L ⊆ ℂ` give a model of the representation over `L`: the `L`-span of the
translates of the `L`-span of the new basis. -/
private theorem exists_model_of_heckeMatrices (hπ : IsSmooth π) (hirr : π.IsIrreducible)
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (b : Module.Basis I ℂ (fixedVectors π U.subgroup))
    {L : Type*} [Field L] [Algebra L ℂ] (N : G → Matrix I I L) (Uu : (Matrix I I ℂ)ˣ)
    (hN : ∀ g, (N g).map (algebraMap L ℂ) = (Uu : Matrix I I ℂ) *
      LinearMap.toMatrix b b (heckeOperator π U U g) *
        ((Uu⁻¹ : (Matrix I I ℂ)ˣ) : Matrix I I ℂ)) :
    ∃ (W : Type uV) (_ : AddCommGroup W) (_ : Module L W) (πK : Representation L G W)
      (e : ℂ ⊗[L] W ≃ₗ[ℂ] V),
        ∀ h : G, e.toLinearMap ∘ₗ (πK h).baseChange ℂ = π h ∘ₗ e.toLinearMap := by
  classical
  let : Module L V := Module.compHom V (algebraMap L ℂ)
  have : IsScalarTower L ℂ V := ⟨fun x y z => by
    change (x • y) • z = algebraMap L ℂ x • (y • z)
    rw [Algebra.smul_def, mul_smul]⟩
  have : π.IsIrreducible := hirr
  let Uinv : Matrix I I ℂ := ((Uu⁻¹ : (Matrix I I ℂ)ˣ) : Matrix I I ℂ)
  have hUU : Uinv * (Uu : Matrix I I ℂ) = 1 := Uu.inv_mul
  have hUU' : (Uu : Matrix I I ℂ) * Uinv = 1 := Uu.mul_inv
  let E : (I → ℂ) →ₗ[ℂ] fixedVectors π U.subgroup :=
    b.equivFun.symm.toLinearMap ∘ₗ Matrix.toLin' Uinv
  have hEapply : ∀ c, E c = b.equivFun.symm (Uinv *ᵥ c) := fun c => rfl
  have hE : Function.Injective E := by
    intro x y hxy
    rw [hEapply, hEapply] at hxy
    have h1 := congrArg (fun z => (Uu : Matrix I I ℂ) *ᵥ z) (b.equivFun.symm.injective hxy)
    simpa only [Matrix.mulVec_mulVec, hUU', Matrix.one_mulVec] using h1
  have hEhecke : ∀ g c, heckeOperator π U U g (E c) = E ((N g).map (algebraMap L ℂ) *ᵥ c) := by
    intro g c
    rw [hEapply, hEapply, heckeOperator_equivFun_symm, hN, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, ← mul_assoc, ← mul_assoc, hUU, one_mul]
  let jL := algebraMap L ℂ
  let s : (I → L) →ₗ[L] V :=
    { toFun := fun c => (E (fun i => jL (c i)) : V)
      map_add' := fun c c' => by
        have h : (fun i => jL ((c + c') i)) = (fun i => jL (c i)) + (fun i => jL (c' i)) :=
          funext fun i => map_add jL _ _
        change (E (fun i => jL ((c + c') i)) : V) = _
        rw [h, map_add, Submodule.coe_add]
      map_smul' := fun l c => by
        have h : (fun i => jL ((l • c) i)) = jL l • (fun i => jL (c i)) :=
          funext fun i => map_mul jL _ _
        change (E (fun i => jL ((l • c) i)) : V) = jL l • (E (fun i => jL (c i)) : V)
        rw [h, map_smul, Submodule.coe_smul] }
  have hs : ∀ c, s c = (E (fun i => jL (c i)) : V) := fun c => rfl
  have hs_inj : Function.Injective s := by
    intro c c' h
    rw [hs, hs] at h
    have h1 := hE (Subtype.ext h)
    funext i
    exact jL.injective (congrFun h1 i)
  let W : Submodule L V := LinearMap.range s
  have hW : W ≠ ⊥ := by
    intro hW
    have h1 : s (fun _ => 1) ∈ W := LinearMap.mem_range_self s _
    rw [hW, Submodule.mem_bot] at h1
    have h2 := hs_inj (h1.trans (map_zero s).symm)
    obtain ⟨i⟩ := ‹Nonempty I›
    exact one_ne_zero (congrFun h2 i)
  let P : V →ₗ[ℂ] V :=
    (fixedVectors π U.subgroup).subtype ∘ₗ fixedProjection π hπ U.openSubgroup U.isCompact
  have hPfix : ∀ v : fixedVectors π U.subgroup, P v = v := fun v => by
    simp only [P, LinearMap.comp_apply, fixedProjection_fixed, Submodule.subtype_apply]
  have hne : P ≠ 0 := by
    intro h0
    obtain ⟨i⟩ := ‹Nonempty I›
    apply b.ne_zero i
    apply Subtype.ext
    rw [← hPfix, h0, LinearMap.zero_apply, Submodule.coe_zero]
  have hP : ∀ (g : G) (w : W), P (π g w.val) ∈ W := by
    rintro g ⟨_, c, rfl⟩
    refine ⟨((Fintype.card (HeckeCosets U U g) : L)⁻¹) • (N g *ᵥ c), ?_⟩
    have hfun : (fun i => jL ((((Fintype.card (HeckeCosets U U g) : L)⁻¹) • (N g *ᵥ c)) i)) =
        ((Fintype.card (HeckeCosets U U g) : ℂ)⁻¹) •
          ((N g).map (algebraMap L ℂ) *ᵥ fun i => jL (c i)) := by
      funext i
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, map_inv₀,
        map_natCast, RingHom.map_mulVec]
      rfl
    change s _ = P (π g (s c))
    rw [hs, hs]
    simp only [P, LinearMap.comp_apply, Submodule.subtype_apply]
    rw [← inv_card_smul_doubleCoset_apply U π hπ g (E fun i => jL (c i)), smul_assoc,
      doubleCoset_smul, hEhecke, ← map_smul, hfun]
  let sW : (I → L) ≃ₗ[L] W := LinearEquiv.ofInjective s hs_inj
  have hcomp : (W.subtype.liftBaseChange ℂ).comp (LinearEquiv.baseChange L ℂ _ _ sW).toLinearMap =
      ((fixedVectors π U.subgroup).subtype ∘ₗ E) ∘ₗ
        (TensorProduct.piScalarRight L ℂ ℂ I).toLinearMap := by
    refine LinearMap.ext fun z => ?_
    induction z using TensorProduct.inductionOn with
    | tmul z c =>
      have hfun : (fun i => c i • z) = z • (fun i => jL (c i)) := by
        funext i
        rw [Algebra.smul_def, Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
        LinearEquiv.baseChange_tmul, LinearMap.liftBaseChange_tmul,
        TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul, hfun,
        LinearMap.comp_apply, map_smul, Submodule.subtype_apply, Submodule.subtype_apply,
        Submodule.coe_smul, LinearEquiv.ofInjective_apply, hs]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hseed : Function.Injective (W.subtype.liftBaseChange ℂ) := by
    rw [← Function.Injective.of_comp_iff' _ (LinearEquiv.baseChange L ℂ _ _ sW).bijective]
    have h := congrArg DFunLike.coe hcomp
    rw [LinearMap.coe_comp, LinearEquiv.coe_coe] at h
    rw [h]
    exact (Subtype.coe_injective.comp hE).comp (TensorProduct.piScalarRight L ℂ ℂ I).injective
  let φ := Langlands.orbitGroundModel_equiv π W P hP hW hne hseed
  exact ⟨_, inferInstance, inferInstance, (Langlands.orbitGroundModel π W).toRepresentation,
    φ.toLinearEquiv, fun h => φ.isIntertwining' h⟩

/-- **Number field models from rational Hecke structures.** Let `π` be an irreducible smooth
complex representation of `G` whose space of `U`-fixed vectors is nonzero, for a compact open
subgroup `U`. Suppose that the fixed space embeds `ℂ`-linearly into `ℂ ⊗_{K₀} M`, for a number
field `K₀ ⊆ ℂ` and a finite-dimensional `K₀`-vector space `M` carrying `K₀`-linear operators
`T g`, so that the double coset operator `[U g U]` corresponds to `1 ⊗ T g`. Then `π` has a model
over a number field `K` containing `K₀`: a representation `π_K` of `G` on a `K`-vector space `W`
with `ℂ ⊗_K W ≅ π`. -/
theorem exists_numberField_model_of_heckeEmbedding (hπ : IsSmooth π) (hirr : π.IsIrreducible)
    (hfix : fixedVectors π U.subgroup ≠ ⊥) {K₀ : Type*} [Field K₀] [NumberField K₀]
    [Algebra K₀ ℂ] {M : Type*} [AddCommGroup M] [Module K₀ M] [FiniteDimensional K₀ M]
    (T : G → Module.End K₀ M) (ι : fixedVectors π U.subgroup →ₗ[ℂ] ℂ ⊗[K₀] M)
    (hι : Function.Injective ι)
    (hT : ∀ g v, ι (heckeOperator π U U g v) = (T g).baseChange ℂ (ι v)) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (ι' : K₀ →+* K) (j : K →+* ℂ),
      j.comp ι' = algebraMap K₀ ℂ ∧
      ∃ (W : Type uV) (_ : AddCommGroup W) (_ : Module K W) (πK : Representation K G W),
        letI : Algebra K ℂ := j.toAlgebra
        ∃ e : ℂ ⊗[K] W ≃ₗ[ℂ] V,
          ∀ h : G, e.toLinearMap ∘ₗ (πK h).baseChange ℂ = π h ∘ₗ e.toLinearMap := by
  classical
  have : Module.Finite ℂ (fixedVectors π U.subgroup) := Module.Finite.of_injective ι hι
  have : Nontrivial (fixedVectors π U.subgroup) := Submodule.nontrivial_iff_ne_bot.mpr hfix
  let b := Module.finBasis ℂ (fixedVectors π U.subgroup)
  have : Nonempty (Fin (Module.finrank ℂ (fixedVectors π U.subgroup))) :=
    ⟨⟨0, Module.finrank_pos⟩⟩
  obtain ⟨K, hK, L, _, _, hL, j, N, Uu, hN⟩ :=
    exists_finiteField_heckeMatrices π U hπ hirr hfix b T ι hι hT
  have : NumberField K := NumberField.of_module_finite K₀ K
  have : NumberField L := NumberField.of_module_finite K L
  let : Algebra L ℂ := j.toRingHom.toAlgebra
  obtain ⟨W, _, _, πK, e, he⟩ := exists_model_of_heckeMatrices π U hπ hirr b N Uu hN
  refine ⟨L, inferInstance, inferInstance, (algebraMap K L).comp (algebraMap K₀ K), j.toRingHom,
    ?_, W, inferInstance, inferInstance, πK, e, he⟩
  ext x
  rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    AlgHom.commutes, ← IsScalarTower.algebraMap_apply]

end Complex

/-- The statement `NumberFieldModelOfHeckeEmbeddingStatement` holds: it is
`exists_numberField_model_of_heckeEmbedding`. -/
theorem numberFieldModelOfHeckeEmbedding :
    NumberFieldModelOfHeckeEmbeddingStatement.{uG, uV, uK, uM} := by
  intro G _ _ _ U V _ _ π hπ hirr hfix K₀ _ _ _ M _ _ _ T ι hι hT
  exact exists_numberField_model_of_heckeEmbedding π U hπ hirr hfix T ι hι hT

end Langlands.Shimura.LevelHecke
