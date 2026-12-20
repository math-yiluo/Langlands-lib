import Langlands.Endoscopy.Weighted.ToralIntegral
import Langlands.LocalField.AlgebraicExtensionValuation
import Langlands.GaloisCohomology.Local.Arithmetic.SeparableClosure
import Langlands.Endoscopy.Weighted.HyperspecialExponential.LieFibre
import Langlands.GroupScheme.IntegralLinearEmbedding.ClosedEmbedding
import Langlands.GroupScheme.Lie.SplitTorusSemisimple
import Langlands.GroupScheme.Rational.TorusWeightLie
import Langlands.GroupScheme.Torus.CocharacterDatum
import Langlands.GroupScheme.Rational.IndependentWeightProductProof
import Langlands.GroupScheme.SubgroupBaseChange
import Langlands.GroupScheme.Lie.PrimePowerFieldExtension

/-!
# Integrality of toral differentials on the model Lie lattice

This module proves `ToralIntegralStatement`. The tangent matrix of a Lie lattice vector in a
closed linear embedding of the integral model has entries in the valuation ring, so its
characteristic polynomial is monic with integral coefficients. Conjugation and base change to
the separable closure keep this polynomial. On the split torus the same tangent matrix is a
linear combination of the weight projectors; the coefficient of a nonzero projector is an
eigenvalue, hence a root of that polynomial, hence integral. These coefficients are the
differentials of the characters with the projector weights as exponent vectors, and these
weights generate the character lattice.
-/

noncomputable section

namespace Langlands.Endoscopy.Weighted.ToralIntegral

open _root_.Polynomial
open scoped ValuativeRel NNReal

universe u v

section Valuation

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {L : Type v} [Field L] [Algebra F L] [Algebra.IsAlgebraic F L]

/-- A root, in an algebraic extension `L`, of a monic polynomial over `F` with coefficients in
the valuation ring has nonnegative normalized additive valuation. -/
theorem nonneg_of_aeval_eq_zero {p : F[X]} (hp : p.Monic) (hc : ∀ n, p.coeff n ∈ 𝒪[F])
    {y : L} (hy : aeval y p = 0) :
    0 ≤ LocalField.algebraicExtensionAddValuation F L y := by
  let _ : NontriviallyNormedField F := LocalGalois.localNormedField F
  let _ : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  let _ : CompleteSpace F := LocalGalois.localNormedField_complete F
  let v := LocalGalois.spectralValuation F L
  have hbase (a : F) (ha : a ∈ 𝒪[F]) : v (algebraMap F L a) ≤ 1 := by
    change spectralNorm F L (algebraMap F L a) ≤ 1
    rw [spectralNorm_extends]
    have h1 : ValuativeRel.valuation F a ≤ 1 := (Valuation.mem_integer_iff _ _).mp ha
    have h2 : ‖a‖ ≤ ‖(1 : F)‖ := by
      rw [GaloisCohomology.Local.localNormedField_le_iff_vle,
        (ValuativeRel.valuation F).vle_iff_le, map_one]
      exact h1
    simpa using h2
  have hv : v y ≤ 1 := by
    by_contra h
    push Not at h
    set d := p.natDegree
    have hsum : aeval y p = y ^ d + ∑ i ∈ Finset.range d, algebraMap F L (p.coeff i) * y ^ i := by
      rw [aeval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_smul, add_comm]
      simp only [Algebra.smul_def]
      rfl
    rw [hsum, add_eq_zero_iff_eq_neg] at hy
    have hy0 : v y ^ d ≠ 0 := pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one h))
    have hlt : v (∑ i ∈ Finset.range d, algebraMap F L (p.coeff i) * y ^ i) < v y ^ d := by
      refine Valuation.map_sum_lt _ hy0 fun i hi => ?_
      rw [map_mul, map_pow]
      calc v (algebraMap F L (p.coeff i)) * v y ^ i ≤ 1 * v y ^ i :=
            mul_le_mul_left (hbase _ (hc i)) _
        _ = v y ^ i := one_mul _
        _ < v y ^ d := pow_lt_pow_right₀ h (Finset.mem_range.mp hi)
    rw [← map_pow, hy, Valuation.map_neg] at hlt
    exact lt_irrefl _ hlt
  have h := (LocalField.logAdditiveValuation_le_iff v (LocalField.localLogScale F)
    (LocalField.localLogScale_pos F) 1 y).mpr (by rw [Valuation.map_one]; exact hv)
  rw [AddValuation.map_one] at h
  exact h

end Valuation

section Main

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped CategoryTheory.MonObj Matrix

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

/-- **Toral integrality.** For a vector of the model Lie lattice that is geometrically conjugate
to the differential of a toral tangent vector `ξ`, every character differential of `ξ` has
nonnegative valuation. -/
theorem toralIntegralStatement : ToralIntegralStatement.{u} := by
  intro F _ _ _ _ G _ B T _ j K TK ht hj x hx ξ g hg χ
  classical
  obtain ⟨D⟩ := IntegralLinearEmbedding.exists_closedEmbedding B.group
  let ρ := D.representation
  let ρF := B.genericRep ρ
  obtain ⟨X, hX⟩ := hx
  have hxX : IntegralExponential.modelTangent B X = x := by
    unfold IntegralExponential.modelTangent
    rw [hX]
    exact LinearEquiv.apply_symm_apply _ _
  let Mo := ρ.kernelDifferential (CommRingCat.of ↥𝒪[F]) X
  have hMF : ρF.tangentMatrix F x.toMul = (algebraMap ↥𝒪[F] F).mapMatrix Mo := by
    rw [← hxX]
    exact IntegralExponential.modelTangent_matrix B ρ X
  -- the characteristic polynomial of the tangent matrix over `K`
  let p : F[X] := Mo.charpoly.map (algebraMap ↥𝒪[F] F)
  have hMK : ρF.tangentMatrix K (GeometricLie.extend K G x).val.toMul =
      ((algebraMap ↥𝒪[F] F).mapMatrix Mo).map (algebraMap F K) := by
    change ρF.tangentMatrix K (lieKernelMap G (Algebra.ofId F K) x.toMul) = _
    rw [ρF.tangentMatrix_naturality, hMF]
    rfl
  let DK := ρF.tangentMatrix K (adjoint G K g (GeometricLie.extend K G x).val).toMul
  have hcp : DK.charpoly = p.map (algebraMap F K) := by
    change (ρF.tangentMatrix K (adjoint G K g (GeometricLie.extend K G x).val).toMul).charpoly = _
    rw [adjoint_toMul, ρF.tangentMatrix_conjugation, Matrix.charpoly_mul_comm, ← mul_assoc,
      Units.inv_mul, one_mul]
    change (ρF.tangentMatrix K (GeometricLie.extend K G x).val.toMul).charpoly = _
    rw [hMK, Matrix.charpoly_map, RingHom.mapMatrix_apply, Matrix.charpoly_map]
  have hpm : p.Monic := (Matrix.charpoly_monic Mo).map _
  have hpc : ∀ n, p.coeff n ∈ 𝒪[F] := fun n => by
    rw [Polynomial.coeff_map]
    exact (Mo.charpoly.coeff n).2
  -- the same tangent matrix through the torus
  let σ : MatrixRepresentation TK.toGrp (Fin D.rank) :=
    (ρF.restrict j).baseChange (algebraBaseMap F K)
  have hDK : DK = σ.tangentMatrix K ξ := by
    symm
    rw [MatrixRepresentation.tangentMatrix_baseChange, MatrixRepresentation.tangentMatrix_restrict]
    change _ = ρF.tangentMatrix K (adjoint G K g (GeometricLie.extend K G x).val).toMul
    rw [hg]
    rfl
  -- the weight decomposition on the split torus
  obtain ⟨I, hI, ⟨φ⟩⟩ := ht
  let _ : Fintype I := Fintype.ofFinite I
  have hξφ : Lie.targetMap φ.inv K (Lie.targetMap φ.hom K ξ) = ξ := by
    apply Subtype.ext
    change (ξ.val ≫ φ.hom.hom.hom) ≫ φ.inv.hom.hom = ξ.val
    rw [Category.assoc]
    change ξ.val ≫ (φ.hom ≫ φ.inv).hom.hom = ξ.val
    rw [φ.hom_inv_id]
    exact Category.comp_id ξ.val
  let t := splitTorus.algebraPointsEquiv (R := CommRingCat.of K) I (DualNumber K)
    (ξ.val ≫ φ.hom.hom.hom)
  let c : (I → ℤ) → K := fun m =>
    (splitTorus.exponentValue I t (Multiplicative.ofAdd m) : DualNumber K).snd
  let W := CharacterRestrictionFiniteIndex.weight σ I φ.inv
  have hsum : DK = ∑ m ∈ CharacterRestrictionFiniteIndex.weightSupport σ I φ.inv, c m • W m := by
    rw [hDK]
    conv_lhs => rw [← hξφ]
    exact Lie.tangentMatrix_splitTorus_weight_sum σ I φ.inv (Lie.targetMap φ.hom K ξ)
  have hmem : ∀ m, W m ≠ 0 → m ∈ CharacterRestrictionFiniteIndex.weightSupport σ I φ.inv := by
    intro m hm
    by_contra h
    exact hm (Matrix.ext fun a b =>
      CharacterRestrictionFiniteIndex.weight_apply_eq_zero σ I φ.inv h a b)
  have heig : ∀ m, W m ≠ 0 → DK * W m = c m • W m := by
    intro m hm
    rw [hsum, Finset.sum_mul]
    simp only [smul_mul_assoc, W, CharacterRestrictionFiniteIndex.weight_mul_weight, smul_ite,
      smul_zero]
    simp only [Finset.sum_ite_eq', hmem m hm, ↓reduceIte]
  -- weights of nonzero projectors are integral
  have hint : ∀ m, W m ≠ 0 → 0 ≤ LocalField.algebraicExtensionAddValuation F K (c m) := by
    intro m hm
    obtain ⟨b, hb⟩ : ∃ b, (fun a => W m a b) ≠ 0 := by
      by_contra h
      push Not at h
      exact hm (Matrix.ext fun a b => congrFun (h b) a)
    have h1 : DK *ᵥ (fun a => W m a b) = c m • (fun a => W m a b) := by
      funext a
      have h := congrFun (congrFun (heig m hm) a) b
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
      exact h
    have hv : (Matrix.scalar (Fin D.rank) (c m) - DK) *ᵥ (fun a => W m a b) = 0 := by
      rw [Matrix.sub_mulVec, h1, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal,
        Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
    have hdet : (Matrix.scalar (Fin D.rank) (c m) - DK).det = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hb, hv⟩
    have hroot : Polynomial.aeval (c m) p = 0 := by
      rw [← Polynomial.eval_map_algebraMap, ← hcp, Matrix.eval_charpoly]
      exact hdet
    exact nonneg_of_aeval_eq_zero hpm hpc hroot
  -- the differentials of the characters form an additive map
  have hfst (ψ : characterLattice TK) :
      (Lie.characterValue ψ ξ.val : DualNumber K).fst = 1 := by
    have h1 := CocharacterDatum.characterValue_affineMap ψ (TrivSqZeroExt.fstHom K K K) ξ.val
    have h2 : Lie.affineMap TK.toGrp (TrivSqZeroExt.fstHom K K K) ξ.val = 1 := ξ.property
    rw [h2, CocharacterDatum.characterValue_one] at h1
    exact (congrArg Units.val h1).symm
  let δ : characterLattice TK →+ K := AddMonoidHom.mk'
    (fun ψ => (Lie.characterValue ψ ξ.val : DualNumber K).snd) (fun ψ₁ ψ₂ => by
      rw [IndependentWeightProduct.characterValue_add, Units.val_mul, TrivSqZeroExt.snd_mul,
        hfst, hfst, one_smul, MulOpposite.op_one, one_smul, add_comm])
  let ω := LocalField.algebraicExtensionAddValuation F K
  let H : AddSubgroup (characterLattice TK) :=
    { carrier := {ψ | 0 ≤ ω (δ ψ)}
      zero_mem' := by
        simp only [Set.mem_ofPred_eq, map_zero, AddValuation.map_zero]
        exact le_top
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢
        exact le_trans (le_min ha hb) (AddValuation.map_add _ _ _)
      neg_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq, map_neg, AddValuation.map_neg] at ha ⊢
        exact ha }
  have hH : ∀ m, W m ≠ 0 → (characterExponents φ).symm m ∈ H := by
    intro m hm
    change 0 ≤ ω (Lie.characterValue ((characterExponents φ).symm m) ξ.val : DualNumber K).snd
    rw [RelativeRoot.characterValue_eq_exponentValue φ, AddEquiv.apply_symm_apply]
    exact hint m hm
  -- the weights generate the character lattice
  have hρF : IsClosedSubgroup ρF :=
    (IsClosedSubgroup.of_iso B.genericIso.symm).comp
      ((D.closed.baseChange _).comp (IsClosedSubgroup.of_iso _))
  have hσ : IsClosedSubgroup σ := by
    have h : IsClosedSubgroup ((GroupScheme.baseChange (algebraBaseMap F K)).map (j ≫ ρF)) := by
      rw [Functor.map_comp]
      exact hj.comp (hρF.baseChange _)
    exact h.comp (IsClosedSubgroup.of_iso _)
  have hmono : Mono (φ.inv.hom.hom ≫ σ.hom.hom).left := by
    have h : IsClosedImmersion (φ.inv ≫ σ).hom.hom.left :=
      (IsClosedSubgroup.of_iso φ.symm).comp hσ
    exact (inferInstance : Mono (φ.inv ≫ σ).hom.hom.left)
  have htop : AddSubgroup.closure {m : I → ℤ | W m ≠ 0} ≤
      H.comap (characterExponents φ).symm.toAddMonoidHom :=
    (AddSubgroup.closure_le _).mpr fun m hm => hH m hm
  rw [CharacterRestrictionFiniteIndex.closure_weights_eq_top σ I φ.inv hmono] at htop
  have hχ := htop (AddSubgroup.mem_top (characterExponents φ χ))
  change (characterExponents φ).symm (characterExponents φ χ) ∈ H at hχ
  rw [AddEquiv.symm_apply_apply] at hχ
  exact hχ

end Main

end Langlands.Endoscopy.Weighted.ToralIntegral
