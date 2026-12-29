import Langlands.Endoscopy.Parameter.ArthurDecomposition
import Langlands.Endoscopy.Parameter.CompleteReducibilityProof
import Langlands.Endoscopy.CoTempered.MixedBlockDecomposition
import Langlands.Endoscopy.CoTempered.MixedSymmetricTrace
import Langlands.Endoscopy.CoTempered.MixedBlockShapeProof
import Langlands.Endoscopy.CoTempered.VirtualGammaProof
import Mathlib.Algebra.DirectSum.LinearMap
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Langlands.Representation.Clifford.TensorFactor
import Langlands.BushnellKutzko.BetaExtensionTwist.Algebra
import Langlands.Representation.Finite.CharacterTheoryProof

/-! # Decomposition into tempered L-parameters times symmetric powers -/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open LocalKind Langlands.LocalFactor CommonClosure
open CoTempered CoTempered.MixedOperators CoTempered.MixedBlockShape GlobalGL
open _root_.Matrix Module
open scoped TensorProduct
universe u

namespace ArthurDecomposition
set_option maxHeartbeats 1200000

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {n : ℕ}
local notation "W" => weilSubgroup F E

section Recognition

private def firstPart {G : Type*} [Group G] [TopologicalSpace G]
    (ψ : ARep nonarchimedean G n) : LRep nonarchimedean G n :=
  ⟨restrictHom ψ.val, ψ.property.1.1, ψ.property.1.2.1, ψ.property.1.2.2.restrictHom⟩

/-- Keep only the special linear group of an L-parameter. -/
private def onlySL (χ : LRep nonarchimedean W n) : LRep nonarchimedean W n := by
  refine ⟨χ.val.comp ((MonoidHom.inr W SL₂).comp (MonoidHom.snd W SL₂)),
    fun _ => χ.property.1 1, ?_, χ.property.2.2⟩
  exact continuous_const (y := χ.val (1,1))

private def trivialL (r : ℕ) : LRep nonarchimedean W r := by
  refine ⟨1, fun _ => ?_, continuous_const, fun i j => ?_⟩
  · change Module.End.IsSemisimple (toLin' (1 : Matrix (Fin r) (Fin r) ℂ))
    rw [toLin'_one]
    exact Module.End.isSemisimple_id
  · exact ⟨MvPolynomial.C ((1 : Matrix (Fin r) (Fin r) ℂ) i j), fun d =>
      (MvPolynomial.eval_C (f := entries d) _).symm⟩

/-- On the special linear group each Artin block has the character of as many
copies of a symmetric power as the rank of the Weil representation. -/
private def copies (X : ArtinBlock.{u,0} F E) : LRep nonarchimedean W X.rank :=
  firstPart (baseRep (trivialL X.weil.rank) (by
    change IsCompact (closure (Set.range (fun _ : W => (1 : ComplexGL X.weil.rank))))
    rw [Set.range_const, closure_singleton]
    exact isCompact_singleton) X.m.succPNat)

private theorem copies_trace (X : ArtinBlock.{u,0} F E) (w : W) (d : SL₂) :
    Matrix.trace ((copies X).val (w,d)).val = Matrix.trace (X.rep.val (1,d)).val := by
  change Matrix.trace (tensorMatrix (1 : Matrix (Fin X.weil.rank) (Fin X.weil.rank) ℂ)
    (arthurHom X.m.succPNat d).val) = _
  rw [ShapeParity.trace_tensorMatrix, Matrix.trace_one, Fintype.card_fin, X.trace]
  have h : X.weilTrace 1 = (X.weil.rank : ℂ) := by
    unfold ArtinBlock.weilTrace
    rw [map_one, inv_one, map_one, LinearMap.trace_one]
    rfl
  rw [h, map_one, Complex.ofReal_one, one_pow, one_mul]
  exact congrArg (fun z => (X.weil.rank : ℂ) * z) (BlockLift.symChar_inv d X.m).symm

private theorem symmSum (χ : LRep nonarchimedean W n) (B : BlockDecomposition.{u,0} χ) :
    ∃ g : ComplexGL n, ∀ d : SL₂,
      (χ.val (1,d)).val * g.val = g.val * reindex B.e B.e
        (blockDiagonal' fun i => ((copies (B.X i)).val (1,d)).val) := by
  obtain ⟨ρ,hρ⟩ := directSumL (fun i => copies (B.X i)) B.e
  have hs := (completeReducibility F E n).1
  have he : lClassOf ρ = lClassOf (onlySL χ) := by
    apply StandardParameter.class_eq_of_character_eq (hs _) (hs _)
    rintro ⟨w,d⟩
    change Matrix.trace (ρ.val (w,d)).val = Matrix.trace (χ.val (1,d)).val
    rw [B.trace, hρ]
    simp_rw [← copies_trace (w := w)]
    rw [← trace_blockDiagonal']
    exact Equiv.sum_comp B.e.symm (fun z => (blockDiagonal' fun i =>
      ((copies (B.X i)).val (w,d)).val) z z)
  obtain ⟨g,hg⟩ := Quotient.exact he
  refine ⟨g, fun d => ?_⟩
  rw [← hρ]
  exact congrArg Units.val (hg (1,d)).symm

/-- The inclusion of one copy in a reindexed block sum intertwines the action. -/
private theorem include_copy {r : ℕ} (m b : Fin r → ℕ)
    (e : (Σ i, Fin (m i * b i)) ≃ Fin n) (i : Fin r) (a : Fin (m i)) :
    ∃ J : Matrix (Fin n) (Fin (b i)) ℂ, Function.Injective J.mulVec ∧
      ∀ A : ∀ j, Matrix (Fin (b j)) (Fin (b j)) ℂ,
        reindex e e (blockDiagonal' fun j => tensorMatrix
          (1 : Matrix (Fin (m j)) (Fin (m j)) ℂ) (A j)) * J = J * A i := by
  let f := fun l : Fin (b i) => e ⟨i, finProdFinEquiv (a,l)⟩
  have hf : Function.Injective f := by
    intro l k h
    have he := sigma_mk_injective (e.injective h)
    exact (Prod.mk.inj (finProdFinEquiv.injective he)).2
  let J : Matrix (Fin n) (Fin (b i)) ℂ := of fun x l => if x = f l then 1 else 0
  have hJ (v : Fin (b i) → ℂ) (l : Fin (b i)) : (J *ᵥ v) (f l) = v l := by
    simp [J, mulVec, dotProduct, hf.eq_iff, ite_mul]
  refine ⟨J, fun v v' h => funext fun l => (hJ v l).symm.trans
    ((congrFun h (f l)).trans (hJ v' l)), fun A => ?_⟩
  ext x l
  obtain ⟨⟨j,k⟩,rfl⟩ := e.surjective x
  rw [mul_apply, mul_apply]
  simp only [J, of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, f, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, e.injective.eq_iff]
  by_cases hj : j = i
  · subst j
    obtain ⟨⟨c,t⟩,rfl⟩ := finProdFinEquiv.surjective k
    rw [blockDiagonal'_apply_eq]
    change (1 : Matrix (Fin (m i)) (Fin (m i)) ℂ)
      (finProdFinEquiv.symm (finProdFinEquiv (c,t))).1
      (finProdFinEquiv.symm (finProdFinEquiv (a,l))).1 * A i
      (finProdFinEquiv.symm (finProdFinEquiv (c,t))).2
      (finProdFinEquiv.symm (finProdFinEquiv (a,l))).2 = _
    simp only [sigma_mk_injective.eq_iff, finProdFinEquiv.injective.eq_iff, Prod.mk.injEq,
      Equiv.symm_apply_apply, Matrix.one_apply]
    by_cases h : c = a <;> simp [h, ite_mul]
  · rw [blockDiagonal'_apply_ne _ _ _ hj]
    simp [hj]

private theorem exists_symmetric (χ : LRep nonarchimedean W n) (hn : 0 < n) :
    ∃ (b : ℕ+) (J : (Fin b → ℂ) →ₗ[ℂ] (Fin n → ℂ)), Function.Injective J ∧
      ∀ d v, J ((arthurHom b d).val *ᵥ v) = (χ.val (1,d)).val *ᵥ J v := by
  obtain ⟨B⟩ := BlockDecomposition.exists_decomposition.{u,0} χ hn
  obtain ⟨g,hg⟩ := symmSum χ B
  let i := (B.e.symm ⟨0,hn⟩).1
  let a := (finProdFinEquiv.symm (B.e.symm ⟨0,hn⟩).2 : Fin (B.X i).weil.rank ×
    Fin ((B.X i).m + 1)).1
  let b := fun j => (B.X j).m.succPNat
  obtain ⟨J,hJ,hA⟩ := include_copy (fun j => (B.X j).weil.rank) (fun j => (b j : ℕ)) B.e i a
  refine ⟨b i, (g.val * J).mulVecLin, ?_, fun d v => ?_⟩
  · intro x y h
    apply hJ
    apply Matrix.mulVec_injective_of_isUnit g.isUnit
    rw [mulVec_mulVec, mulVec_mulVec]
    exact h
  · rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, hg,
      Matrix.mul_assoc, Matrix.mul_assoc]
    exact congrArg (fun M => (g.val * M) *ᵥ v) (hA (fun j => (arthurHom (b j) d).val)).symm

end Recognition

section Subspaces
variable {m : ℕ} {G : Type*} [Group G] [TopologicalSpace G]

/-- Semisimplicity descends along an injective intertwiner. -/
private theorem sub_semisimple (A : Module.End ℂ (Fin n → ℂ)) (B : Module.End ℂ (Fin m → ℂ))
    (J : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (hi : Function.Injective J)
    (he : ∀ v, J (B v) = A (J v)) (hs : A.IsSemisimple) : B.IsSemisimple := by
  have hr : LinearMap.range J ∈ A.invtSubmodule := by
    rintro _ ⟨v,rfl⟩
    exact ⟨B v, he v⟩
  refine (LinearEquiv.isSemisimple_iff B
    (A.restrict (p := LinearMap.range J) (q := LinearMap.range J) hr) (LinearEquiv.ofInjective J hi)
    ?_).mpr (hs.restrict hr)
  exact LinearMap.ext fun v => Subtype.ext (he v)

/-- A representation embedded in a tempered L-parameter inherits all the tests
for a tempered L-parameter in the given coordinates. -/
private theorem sub_parameter (τ : LRep nonarchimedean G n) (ht : TemperedL τ)
    (ρ : Representation ℂ (G × SL₂) (Fin m → ℂ))
    (J : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (hi : Function.Injective J)
    (he : ∀ z v, J (ρ z v) = (τ.val z).val *ᵥ J v) :
    ∃ φ : LRep nonarchimedean G m, TemperedL φ ∧ ∀ z, toLin' (φ.val z).val = ρ z := by
  let φ : LHom nonarchimedean G m := (toLinAlgEquiv'.symm.toMonoidHom.comp ρ).toHomUnits
  have hφ (z : G × SL₂) : toLin' (φ z).val = ρ z := toLin'_toMatrix' _
  obtain ⟨L,hL⟩ := J.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let Q := fun M : Matrix (Fin n) (Fin n) ℂ => LinearMap.toMatrix' L * M * LinearMap.toMatrix' J
  have hQ : Continuous Q := (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have hM (z : G × SL₂) : Q (τ.val z).val = (φ z).val := by
    apply toLin'.injective
    rw [hφ]
    apply LinearMap.ext
    intro v
    change (LinearMap.toMatrix' L * (τ.val z).val * LinearMap.toMatrix' J) *ᵥ v = ρ z v
    rw [← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec,
      LinearMap.toMatrix'_mulVec, ← he]
    exact LinearMap.congr_fun hL _
  have hWeil (w : G) : (lWeil φ w).val = Q (lWeil τ.val w).val := (hM (w,1)).symm
  have hInv (w : G) : ((lWeil φ w)⁻¹).val = Q ((lWeil τ.val w)⁻¹).val := by
    unfold lWeil
    rw [← map_inv φ, ← map_inv τ.val, hM]
  have hp : IsL φ := by
    refine ⟨fun w => ?_, Units.continuous_iff.mpr ⟨?_,?_⟩, fun i j => ?_⟩
    · change Module.End.IsSemisimple (toLin' (φ (w,1)).val)
      rw [hφ]
      exact sub_semisimple (toLin' (τ.val (w,1)).val) (ρ (w,1)) J hi (he (w,1))
        (τ.property.1 w)
    · change Continuous fun w => (lWeil φ w).val
      simp only [hWeil]
      exact hQ.comp (Units.continuous_val.comp τ.property.2.1)
    · change Continuous fun w => ((lWeil φ w)⁻¹).val
      simp only [hInv]
      exact hQ.comp (Units.continuous_coe_inv.comp τ.property.2.1)
    · have ha := τ.property.2.2
      unfold AlgebraicL at ha
      choose q hq using ha
      refine ⟨∑ l : Fin n, (∑ k : Fin n, MvPolynomial.C (LinearMap.toMatrix' L i k) * q k l) *
        MvPolynomial.C (LinearMap.toMatrix' J l j), fun d => ?_⟩
      rw [← hM]
      simp only [Q, Matrix.mul_apply, hq, map_sum, map_mul, MvPolynomial.eval_C]
  exact ⟨⟨φ,hp⟩, boundedOnWeil_of_continuous (φ.comp (MonoidHom.inl G SL₂))
    (τ.val.comp (MonoidHom.inl G SL₂)) Q hQ ht (fun w => hM (w,1)), hφ⟩

end Subspaces

section Factor

/-- Extract the multiplicity representation from an irreducible representation
of a product once one symmetric power occurs on the second factor. -/
private theorem factor {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (τ : Representation ℂ (G × SL₂) V) (ht : τ.IsIrreducible)
    (b : ℕ+) (J : (Fin b → ℂ) →ₗ[ℂ] V) (hi : Function.Injective J)
    (hj : ∀ d v, J ((arthurHom b d).val *ᵥ v) = τ (1,d) (J v)) :
    ∃ (m : ℕ) (ρ : Representation ℂ G (Fin m → ℂ)), 0 < m ∧ ρ.IsIrreducible ∧
      ∃ f : ((Fin b → ℂ) ⊗[ℂ] (Fin m → ℂ)) ≃ₗ[ℂ] V,
        ∀ z d x y, τ (z,d) (f (x ⊗ₜ[ℂ] y)) = f (((arthurHom b d).val *ᵥ x) ⊗ₜ[ℂ] ρ z y) := by
  let ι := MonoidHom.inr G SL₂
  let κ : Representation ℂ (G × SL₂) (Fin b → ℂ) :=
    (Langlands.LinearAlgebra.matrixAction (arthurHom b)).comp (MonoidHom.snd G SL₂)
  have : ι.range.Normal := by
    constructor
    rintro _ ⟨a,rfl⟩ ⟨g,d⟩
    exact ⟨d * a * d⁻¹, by simp [ι]⟩
  let P : Representation.IntertwiningMap (κ.comp ι) (τ.comp ι) :=
    ⟨J, fun d => LinearMap.ext (hj d)⟩
  have hp : P ≠ 0 := by
    intro h
    let x := Pi.basisFun ℂ (Fin b) ⟨0,b.pos⟩
    have h0 : x ≠ 0 := (Pi.basisFun ℂ (Fin b)).ne_zero _
    apply h0
    apply hi
    change P x = P 0
    rw [h]
    rfl
  obtain ⟨m,ξ,hξ,htriv,_,T,hT⟩ := Clifford.exists_irreducible_tensor_intertwining ι κ τ P hp
  have hk : Representation.IsIrreducible (κ.comp ι) :=
    ShapeParity.isIrreducible_of_submodule b.pos (arthurHom b) (arthur_irreducible b)
  have : (κ.tprod ξ).IsIrreducible :=
    BushnellKutzko.isIrreducible_tensor_of_irreducible_restriction ι κ ξ hk hξ htriv
  have hbij := (Representation.IsIrreducible.bijective_or_eq_zero T).resolve_right hT
  let f := LinearEquiv.ofBijective T.toLinearMap hbij
  have he (z : G) (d : SL₂) : ξ (z,d) = ξ (z,1) := by
    have ha : (z,d) = (z,(1 : SL₂)) * ι d := by simp [ι]
    rw [ha, map_mul, htriv, mul_one]
  let ρ : Representation ℂ G (Fin m → ℂ) := ξ.comp (MonoidHom.inl G SL₂)
  have hρ : ρ.IsIrreducible := (Clifford.isIrreducible_comp_iff ξ (MonoidHom.inl G SL₂)
    (fun g => ⟨g.1, he g.1 g.2⟩)).mpr hξ
  obtain ⟨v,hv⟩ := FiniteIndexRestriction.exists_ne_zero ρ hρ
  obtain ⟨i,_⟩ := Function.ne_iff.mp hv
  refine ⟨m, ρ, lt_of_le_of_lt (Nat.zero_le i.val) i.isLt, hρ, f, fun z d x y => ?_⟩
  have h := Representation.IntertwiningMap.isIntertwining _ _ T (z,d) (x ⊗ₜ[ℂ] y)
  rw [Representation.tprod_apply, TensorProduct.map_tmul, he] at h
  exact h.symm

private theorem inject_tensor (b : ℕ+) (m : ℕ) (k : Fin b) :
    Function.Injective (TensorProduct.mk ℂ (Fin b → ℂ) (Fin m → ℂ) (Pi.single k 1)) := by
  let L := (TensorProduct.lid ℂ (Fin m → ℂ)).toLinearMap ∘ₗ
    TensorProduct.map (LinearMap.proj k : (Fin b → ℂ) →ₗ[ℂ] ℂ)
      (LinearMap.id : Module.End ℂ (Fin m → ℂ))
  intro x y h
  change (Pi.single k 1 : Fin b → ℂ) ⊗ₜ[ℂ] x = (Pi.single k 1 : Fin b → ℂ) ⊗ₜ[ℂ] y at h
  simpa [L] using congrArg L h

private theorem tensor_basis {V : Type*} [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ ((W × SL₂) × SL₂) V) {m : ℕ} (φ : LRep nonarchimedean W m)
    (b : ℕ+) (f : ((Fin b → ℂ) ⊗[ℂ] (Fin m → ℂ)) ≃ₗ[ℂ] V)
    (he : ∀ z d x y, τ (z,d) (f (x ⊗ₜ[ℂ] y)) =
      f (((arthurHom b d).val *ᵥ x) ⊗ₜ[ℂ] ((φ.val z).val *ᵥ y))) :
    ∃ B : Basis (Fin m × Fin b) ℂ V,
      ∀ t, LinearMap.toMatrix B B (τ t) = of (temperedArthurBlock φ b t) := by
  let D := (Pi.basisFun ℂ (Fin b)).tensorProduct (Pi.basisFun ℂ (Fin m))
  refine ⟨(D.map f).reindex (Equiv.prodComm _ _), ?_⟩
  rintro ⟨z,d⟩
  ext ⟨i,r⟩ ⟨j,s⟩
  rw [LinearMap.toMatrix_apply, Basis.repr_reindex_apply, Basis.reindex_apply, Basis.map_apply]
  change D.repr (f.symm (τ (z,d) (f (D (s,j))))) (r,i) =
    (φ.val z).val i j * (arthurHom b d).val r s
  rw [show D (s,j) = Pi.basisFun ℂ (Fin b) s ⊗ₜ[ℂ] Pi.basisFun ℂ (Fin m) j from
    Basis.tensorProduct_apply _ _ _ _, he, f.symm_apply_apply]
  simp only [D, Basis.tensorProduct_repr_tmul_apply, Pi.basisFun_repr, Pi.basisFun_apply,
    mulVec_single_one, col_apply, smul_eq_mul]

end Factor

/-- Each irreducible summand has a basis with the required product entries. -/
private theorem oneBlock (ψ : ARep nonarchimedean W n)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (τ : Representation ℂ ((W × SL₂) × SL₂) V) (ht : τ.IsIrreducible)
    (ι : V →ₗ[ℂ] (Fin n → ℂ)) (hi : Function.Injective ι)
    (hι : ∀ t v, ι (τ t v) = (ψ.val t).val *ᵥ ι v) :
    ∃ (m : ℕ) (φ : LRep nonarchimedean W m) (b : ℕ+) (B : Basis (Fin m × Fin b) ℂ V),
      0 < m ∧ TemperedL φ ∧
      (∀ U : Submodule ℂ (Fin m → ℂ),
        (∀ z, ∀ v ∈ U, (φ.val z).val *ᵥ v ∈ U) → U = ⊥ ∨ U = ⊤) ∧
      ∀ t, LinearMap.toMatrix B B (τ t) = of (temperedArthurBlock φ b t) := by
  obtain ⟨v,hv⟩ := FiniteIndexRestriction.exists_ne_zero τ ht
  have : Nontrivial V := ⟨v,0,hv⟩
  let j : W × SL₂ →* (W × SL₂) × SL₂ :=
    ((MonoidHom.inl W SL₂).comp (MonoidHom.fst W SL₂)).prod (MonoidHom.snd W SL₂)
  let σ := τ.comp j
  let e := (Clifford.coordinateEquiv σ).symm
  have hσ (z : W × SL₂) (x : Fin (finrank ℂ V) → ℂ) :
      e (Clifford.coordinateRep σ z x) = τ (j z) (e x) :=
    Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap z x
  obtain ⟨χ,_,hχ⟩ := sub_parameter (firstPart (swapRep ψ)) ψ.property.2
    (Clifford.coordinateRep σ) (ι.comp e.toLinearMap) (hi.comp e.toLinearEquiv.injective)
    (fun z x => (congrArg ι (hσ z x)).trans (hι (j z) _))
  obtain ⟨b,J,hJ,hj⟩ := exists_symmetric χ (finrank_pos)
  have hP (d : SL₂) (x : Fin b → ℂ) :
      e (J ((arthurHom b d).val *ᵥ x)) = τ (1,d) (e (J x)) := by
    rw [hj, ← toLin'_apply (χ.val (1,d)).val, hχ]
    exact hσ (1,d) _
  obtain ⟨m,ρ,hm,hρ,f,hf⟩ := factor τ ht b (e.toLinearMap.comp J)
    (e.toLinearEquiv.injective.comp hJ) hP
  let k : Fin b := ⟨0,b.pos⟩
  let I := TensorProduct.mk ℂ (Fin b → ℂ) (Fin m → ℂ) (Pi.single k 1)
  let L := ι.comp (f.toLinearMap.comp I)
  have hL : Function.Injective L := hi.comp (f.injective.comp (inject_tensor b m k))
  have hρL (z : W × SL₂) (y : Fin m → ℂ) : L (ρ z y) = ((firstPart ψ).val z).val *ᵥ L y := by
    have h := hf z 1 (Pi.single k 1) y
    rw [map_one, Units.val_one, one_mulVec] at h
    exact (congrArg ι h.symm).trans (hι (z,1) _)
  obtain ⟨φ,hφ,he⟩ := sub_parameter (firstPart ψ) ψ.property.2 ρ L hL hρL
  obtain ⟨B,hB⟩ := tensor_basis τ φ b f (by
    intro z d x y
    rw [← toLin'_apply (φ.val z).val, he]
    exact hf z d x y)
  refine ⟨m,φ,b,B,hm,hφ,fun U hU => ?_,hB⟩
  let S : Subrepresentation ρ := ⟨U, fun z x hx => by
    rw [← he z]
    exact hU z x hx⟩
  exact (hρ.eq_bot_or_eq_top S).imp (congrArg Subrepresentation.toSubmodule)
    (congrArg Subrepresentation.toSubmodule)

/-- Finite-dimensional semisimplicity supplies an internal sum of simple
subrepresentations, including the empty family in dimension zero. -/
private theorem summands {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (hs : ρ.IsSemisimpleRepresentation) :
    ∃ (r : ℕ) (S : Fin r → Subrepresentation ρ),
      (∀ i, (S i).toRepresentation.IsIrreducible) ∧
      DirectSum.IsInternal (fun i => (S i).toSubmodule) := by
  classical
  have : IsSemisimpleModule (MonoidAlgebra ℂ G) ρ.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp hs
  have : IsNoetherian (MonoidAlgebra ℂ G) ρ.asModule := isNoetherian_of_tower ℂ inferInstance
  obtain ⟨s, hind, htop, hsimple⟩ :=
    IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top (R := MonoidAlgebra ℂ G)
      (M := ρ.asModule)
  have hfin : s.Finite := WellFoundedGT.finite_of_sSupIndep hind
  have := hfin.to_subtype
  let e := Finite.equivFin s
  let O := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)
  let S := fun i => O.symm (e.symm i).1
  have hI : iSupIndep S := (((sSupIndep_iff s).mp hind).comp e.symm.injective).map_orderIso O.symm
  refine ⟨Nat.card s,S,fun i => ?_,DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (FiniteCharacter.iSupIndep_toSubmodule hI) ?_⟩
  · apply FiniteIndexRestriction.isIrreducible_toRepresentation_of_isAtom
    exact (O.symm.isAtom_iff _).mpr (isSimpleModule_iff_isAtom.mp (hsimple _ (e.symm i).2))
  · have h : ⨆ i, S i = ⊤ := by
      unfold S
      rw [← O.symm.map_iSup (fun i => (e.symm i).1), e.symm.iSup_comp (g := fun m : s => m.1),
        ← sSup_eq_iSup', htop, O.symm.map_top]
    rw [← Langlands.Subrepresentation.toSubmodule_iSup, h]
    rfl

private theorem changeBasis {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : Basis ι ℂ (Fin n → ℂ)) :
    ∃ (σ : ι ≃ Fin n) (g : ComplexGL n), ∀ A : Matrix (Fin n) (Fin n) ℂ,
      g.val * A = reindex σ σ (LinearMap.toMatrix B B (toLin' A)) * g.val := by
  let D := Pi.basisFun ℂ (Fin n)
  let σ := B.indexEquiv D
  let C := B.reindex σ
  let g : ComplexGL n := ⟨C.toMatrix D,D.toMatrix C,C.toMatrix_mul_toMatrix_flip D,
    D.toMatrix_mul_toMatrix_flip C⟩
  refine ⟨σ,g,fun A => ?_⟩
  have hr : reindex σ σ (LinearMap.toMatrix B B (toLin' A)) =
      LinearMap.toMatrix C C (toLin' A) := by
    ext i j
    simp only [C, reindex_apply, submatrix_apply, LinearMap.toMatrix_apply, Basis.reindex_apply,
      Basis.repr_reindex_apply]
  have hd : A = LinearMap.toMatrix D D (toLin' A) := (LinearMap.toMatrix'_toLin' _).symm
  rw [hr]
  change C.toMatrix D * A = _ * C.toMatrix D
  conv_lhs => rw [hd]
  rw [basis_toMatrix_mul_linearMap_toMatrix, linearMap_toMatrix_mul_basis_toMatrix]

end ArthurDecomposition

open ArthurDecomposition in
set_option maxHeartbeats 1600000 in
/-- A common basis for all values of the Arthur parameter, in the prescribed
order of the Weil, Deligne and Arthur factors. -/
theorem arthurDecomposition : ArthurDecompositionStatement.{u} := by
  intro p _ F E n ψ
  let τ : Representation ℂ ((weilSubgroup F E × SL₂) × SL₂) (Fin n → ℂ) :=
    (matrixObject ψ.val).representation
  obtain ⟨r,S,hirr,hS⟩ := summands τ ((completeReducibility F E n).2 ψ)
  choose m φ b B hm ht hi hB using fun i : Fin r =>
    oneBlock ψ (S i).toRepresentation (hirr i) (S i).toSubmodule.subtype
      (Submodule.subtype_injective _) (fun _ _ => rfl)
  obtain ⟨σ,g,hg⟩ := ArthurDecomposition.changeBasis (hS.collectedBasis B)
  refine ⟨r,m,φ,b,σ,g,hm,ht,hi,fun t => ?_⟩
  have he : LinearMap.toMatrix (hS.collectedBasis B) (hS.collectedBasis B) (τ t) =
      blockDiagonal' (fun i => LinearMap.toMatrix (B i) (B i) ((S i).toRepresentation t)) :=
    LinearMap.toMatrix_directSum_collectedBasis_eq_blockDiagonal' hS hS B B
      (f := τ t) (fun i => (S i).apply_mem_toSubmodule t)
  simp_rw [hB] at he
  refine (hg (ψ.val t).val).trans ?_
  exact congrArg (fun M => reindex σ σ M * g.val) he

end Langlands.Endoscopy.Parameter
