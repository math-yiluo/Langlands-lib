import Langlands.Endoscopy.Weighted.ToralIntegralProof
import Langlands.Endoscopy.Weighted.LocalModelPrimitive

/-!
# Integrality of toral differentials on the geometric Lie lattice

For a smooth integral model `B` of `G` over the valuation ring of a local field `F`, the
geometric lattice `LocalModel.geometricLattice B` consists of the combinations, with
coefficients of nonnegative valuation in the separable closure `K`, of the extensions of
lattice vectors. If such a vector is geometrically conjugate to the image of a tangent vector
`ξ` of a split torus closed in `G_K`, then every character differential of `ξ` has nonnegative
valuation. This is the eigenvalue argument of `ToralIntegral.toralIntegralStatement`, with
the characteristic polynomial now integral over the valuation ring of `K`.
-/

noncomputable section

namespace Langlands.Endoscopy.Weighted.ToralIntegral

open _root_.Polynomial
open scoped ValuativeRel

universe u

section Valuation

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "K" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)

variable (F) in
/-- The elements of nonnegative valuation in the separable closure. -/
def sepIntegers : Subring K where
  carrier := {x | 0 ≤ ν x}
  mul_mem' {a b} ha hb := by
    change 0 ≤ ν (a * b)
    rw [AddValuation.map_mul]
    exact add_nonneg ha hb
  one_mem' := by
    change 0 ≤ ν 1
    rw [AddValuation.map_one]
  add_mem' {a b} ha hb := by
    change 0 ≤ ν (a + b)
    exact le_trans (le_min ha hb) (AddValuation.map_add _ _ _)
  zero_mem' := by
    change 0 ≤ ν 0
    rw [AddValuation.map_zero]
    exact le_top
  neg_mem' {a} ha := by
    change 0 ≤ ν (-a)
    rw [AddValuation.map_neg]
    exact ha

theorem mem_sepIntegers {x : K} : x ∈ sepIntegers F ↔ 0 ≤ ν x :=
  ⟨fun h => h, fun h => h⟩

/-- Elements of the valuation ring of `F` are integral in the separable closure. -/
theorem value_nonneg_of_integer (a : ↥𝒪[F]) : 0 ≤ ν (algebraMap F K (a : F)) := by
  by_cases h : (a : F) = 0
  · rw [h, map_zero, AddValuation.map_zero]
    exact le_top
  let u := Units.mk0 (a : F) h
  have hu : 0 ≤ FML.ord F (u : F) := (FML.ord_nonneg_iff_mem_integer F _).mpr a.property
  rw [Plancherel.fieldOrderUnits_ord, WithTop.coe_nonneg] at hu
  change 0 ≤ ν (algebraMap F K (u : F))
  rw [LocalField.algebraicExtensionAddValuation_base_unit, WithTop.coe_nonneg]
  exact_mod_cast hu

/-- A root in the separable closure of a monic polynomial whose coefficients have nonnegative
valuation has nonnegative valuation. -/
theorem nonneg_of_aeval_eq_zero_of_coeff {p : K[X]} (hp : p.Monic) (hc : ∀ n, 0 ≤ ν (p.coeff n))
    {y : K} (hy : aeval y p = 0) : 0 ≤ ν y := by
  let _ : NontriviallyNormedField F := LocalGalois.localNormedField F
  let _ : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  let _ : CompleteSpace F := LocalGalois.localNormedField_complete F
  let v := LocalGalois.spectralValuation F K
  have hbase (a : K) (ha : 0 ≤ ν a) : v a ≤ 1 := by
    have h := (LocalField.logAdditiveValuation_le_iff v (LocalField.localLogScale F)
      (LocalField.localLogScale_pos F) 1 a).mp (by rw [AddValuation.map_one]; exact ha)
    rwa [Valuation.map_one] at h
  have hv : v y ≤ 1 := by
    by_contra h
    push Not at h
    set d := p.natDegree
    have hsum : aeval y p = y ^ d + ∑ i ∈ Finset.range d, p.coeff i * y ^ i := by
      rw [aeval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_smul, add_comm]
      simp only [smul_eq_mul]
      rfl
    rw [hsum, add_eq_zero_iff_eq_neg] at hy
    have hy0 : v y ^ d ≠ 0 := pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one h))
    have hlt : v (∑ i ∈ Finset.range d, p.coeff i * y ^ i) < v y ^ d := by
      refine Valuation.map_sum_lt _ hy0 fun i hi => ?_
      rw [map_mul, map_pow]
      calc v (p.coeff i) * v y ^ i ≤ 1 * v y ^ i :=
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

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "K" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)

/-- **Toral integrality on the geometric lattice.** A vector of the geometric lattice of a
smooth integral model that is geometrically conjugate to the image of a tangent vector `ξ` of a
split torus closed in `G_K` has character differentials of nonnegative valuation. -/
theorem geometric_toral_integral {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] (B : IntegralModel ↥𝒪[F] F G)
    (TK : CommGroupScheme (Spec (CommRingCat.of K)))
    (j : TK.toGrp ⟶ (GroupScheme.baseChange (algebraBaseMap F K)).obj G)
    (ht : IsSplitTorus TK.toGrp) (hj : IsClosedSubgroup j)
    {Y : Additive (lieKernel G K)} (hY : Y ∈ LocalModel.geometricLattice B)
    (ξ : lieKernel TK.toGrp K) (g : GeometricLie.Points K G)
    (hg : Y = adjoint G K g (Lie.kernelBaseChangeLinearEquiv F K G K
      (Additive.ofMul (Lie.targetMap j K ξ))))
    (χ : characterLattice TK) :
    0 ≤ ν (Lie.characterValue χ ξ.val : DualNumber K).snd := by
  classical
  obtain ⟨D⟩ := IntegralLinearEmbedding.exists_closedEmbedding B.group
  let ρ := D.representation
  let ρF := B.genericRep ρ
  -- the tangent matrices of extended lattice vectors are integral
  have hext : ∀ x ∈ RationalLie.lattice B, ∀ r s,
      0 ≤ ν (ρF.tangentMatrix K (GeometricLie.extend K G x).val.toMul r s) := by
    intro x hx r s
    obtain ⟨X, hX⟩ := hx
    have hxX : IntegralExponential.modelTangent B X = x := by
      unfold IntegralExponential.modelTangent
      rw [hX]
      exact LinearEquiv.apply_symm_apply _ _
    let Mo := ρ.kernelDifferential (CommRingCat.of ↥𝒪[F]) X
    have hMF : ρF.tangentMatrix F x.toMul = (algebraMap ↥𝒪[F] F).mapMatrix Mo := by
      rw [← hxX]
      exact IntegralExponential.modelTangent_matrix B ρ X
    have hMK : ρF.tangentMatrix K (GeometricLie.extend K G x).val.toMul =
        ((algebraMap ↥𝒪[F] F).mapMatrix Mo).map (algebraMap F K) := by
      change ρF.tangentMatrix K (lieKernelMap G (Algebra.ofId F K) x.toMul) = _
      rw [ρF.tangentMatrix_naturality, hMF]
      rfl
    rw [hMK]
    exact value_nonneg_of_integer (Mo r s)
  -- hence so is the tangent matrix of `Y`
  have hYint : ∀ r s, 0 ≤ ν (ρF.tangentMatrix K Y.toMul r s) := by
    obtain ⟨n, y, a, hy, ha, rfl⟩ := hY
    intro r s
    have hlin : ρF.tangentMatrix K (∑ i, a i • (GeometricLie.extend K G (y i)).val).toMul =
        ∑ i, a i • ρF.tangentMatrix K (GeometricLie.extend K G (y i)).val.toMul := by
      rw [← MatrixRepresentation.kernelDifferential_apply, map_sum]
      simp only [map_smul, MatrixRepresentation.kernelDifferential_apply]
    rw [hlin, Matrix.sum_apply]
    refine (sepIntegers F).sum_mem fun i _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul]
    exact (sepIntegers F).mul_mem (ha i) (hext _ (hy i) r s)
  -- its characteristic polynomial is monic with integral coefficients
  let M := ρF.tangentMatrix K Y.toMul
  let M' : Matrix (Fin D.rank) (Fin D.rank) (sepIntegers F) := fun r s => ⟨M r s, hYint r s⟩
  let p : K[X] := M.charpoly
  have hpm : p.Monic := Matrix.charpoly_monic M
  have hpc : ∀ n, 0 ≤ ν (p.coeff n) := fun n => by
    have hp : p = M'.charpoly.map (sepIntegers F).subtype := by
      rw [← Matrix.charpoly_map]
      rfl
    rw [hp, Polynomial.coeff_map]
    exact (M'.charpoly.coeff n).2
  let Z := Lie.kernelBaseChangeLinearEquiv F K G K (Additive.ofMul (Lie.targetMap j K ξ))
  let DK := ρF.tangentMatrix K Z.toMul
  have hcp : DK.charpoly = p := by
    change _ = (ρF.tangentMatrix K Y.toMul).charpoly
    rw [hg, adjoint_toMul, ρF.tangentMatrix_conjugation, Matrix.charpoly_mul_comm, ← mul_assoc,
      Units.inv_mul, one_mul]
  -- the same tangent matrix through the torus
  let σ : MatrixRepresentation TK.toGrp (Fin D.rank) :=
    (ρF.baseChange (algebraBaseMap F K)).restrict j
  have hDK : DK = σ.tangentMatrix K ξ := by
    symm
    rw [MatrixRepresentation.tangentMatrix_restrict, MatrixRepresentation.tangentMatrix_baseChange]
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
  have hint : ∀ m, W m ≠ 0 → 0 ≤ ν (c m) := by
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
      rw [Polynomial.coe_aeval_eq_eval, ← hcp, Matrix.eval_charpoly]
      exact hdet
    exact nonneg_of_aeval_eq_zero_of_coeff hpm hpc hroot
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
  let H : AddSubgroup (characterLattice TK) :=
    { carrier := {ψ | 0 ≤ ν (δ ψ)}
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
    change 0 ≤ ν (Lie.characterValue ((characterExponents φ).symm m) ξ.val : DualNumber K).snd
    rw [RelativeRoot.characterValue_eq_exponentValue φ, AddEquiv.apply_symm_apply]
    exact hint m hm
  -- the weights generate the character lattice
  have hρF : IsClosedSubgroup ρF :=
    (IsClosedSubgroup.of_iso B.genericIso.symm).comp
      ((D.closed.baseChange _).comp (IsClosedSubgroup.of_iso _))
  have hσ : IsClosedSubgroup σ :=
    hj.comp ((hρF.baseChange _).comp (IsClosedSubgroup.of_iso _))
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
