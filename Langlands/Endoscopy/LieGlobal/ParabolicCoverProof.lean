import Langlands.Endoscopy.LieGlobal.ParabolicCover
import Langlands.Endoscopy.LieGlobal.RootCoordinatesProof
import Langlands.Endoscopy.LieGlobal.LieThetaProof
import Langlands.Global.AdelicGoodSiegelReductionProof
import Langlands.Global.AdelicSiegelArchimedeanCell
import Langlands.Global.AdelicSiegelNormOne
import Langlands.Automorphic.CuspidalL2.SiegelCover
import Langlands.GroupScheme.Lie.ScalarExtensionCoordinates

/-! # Construction of the Lie theta chamber cover -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj Matrix TensorProduct NNReal Pointwise

namespace Langlands.Endoscopy.LieGlobal

open Global Global.AdelicGroupPoints Global.AdelicSiegelFactors Global.PositiveRealTorus
  GroupScheme Automorphic.CuspidalWhittaker

universe u

variable {k : Type u} [Field k] [NumberField k]
  {T T₀ : CommGroupScheme (Spec (CommRingCat.of k))} (j : T₀ ⟶ T)

/-- The logarithm at one archimedean embedding. -/
private def scalarLog (a : intrinsicSubgroup k T₀) : characterLattice T →+ ℝ where
  toFun χ := Real.log ((normCharacter k T₀ (j ≫ χ) a.val : ℝ≥0) : ℝ) / Module.finrank ℚ k
  map_zero' := by rw [normCharacter_comp_zero_val, NNReal.coe_one, Real.log_one, zero_div]
  map_add' χ ψ := by
    rw [normCharacter_comp_add_val, NNReal.coe_mul, Real.log_mul, add_div]
    · exact_mod_cast (normCharacter k T₀ (j ≫ χ) a.val).ne_zero
    · exact_mod_cast (normCharacter k T₀ (j ≫ ψ) a.val).ne_zero

private theorem scalarLog_eval (a : intrinsicSubgroup k T₀) (χ : characterLattice T) :
    (Lie.characterValue (j ≫ χ) a.val : Adeles k) = realScale k (Real.exp (scalarLog j a χ)) := by
  obtain ⟨s, hs⟩ := (mem_intrinsicSubgroup_iff k T₀ a.val).mp a.property (j ≫ χ)
  have hd : (Module.finrank ℚ k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := k)).ne'
  have hs' : 0 < ((s : ℝ≥0) : ℝ) := by exact_mod_cast s.ne_zero.bot_lt
  change _ = realScale k (Real.exp
    (Real.log ((normCharacter k T₀ (j ≫ χ) a.val : ℝ≥0) : ℝ) / Module.finrank ℚ k))
  rw [normCharacter_apply, ← hs, PositiveRealIdeles.absoluteValue_full,
    Units.val_pow_eq_pow_val, NNReal.coe_pow, Real.log_pow, mul_div_cancel_left₀ _ hd,
    Real.exp_log hs']
  rfl

private theorem scalarLog_sum (a : intrinsicSubgroup k T₀) {Δ : Set (characterLattice T)}
    [Fintype Δ] (m : Δ → ℕ) :
    scalarLog j a (rootSum m) = rootLog m (fun α => scalarLog j a α.val) := by
  simp [rootSum, rootLog, map_sum, map_nsmul, nsmul_eq_mul]

variable {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] (i : T.toGrp ⟶ G)
  {n : ℕ} (b : Module.Basis (Fin n) k (Additive (lieKernel G k)))

omit [NumberField k] in
private theorem coordinate_of_rational (X : Additive (lieKernel G k)) (l : Fin n) :
    lieRow (Lie.finiteCoordinatesOfBasis G b) (.of k k) X 0 l = b.repr X l := by
  have hid : lieKernelMapLinear G (Algebra.ofId k k) X = X := by
    apply Additive.toMul.injective
    exact lieKernelMap_id G _
  have h : (Lie.kernelScalarExtension G k).symm X = (1 : k) ⊗ₜ[k] X := by
    apply (Lie.kernelScalarExtension G k).injective
    rw [LinearEquiv.apply_symm_apply, Lie.kernelScalarExtension_tmul, one_smul, hid]
  change (b.baseChange k).equivFun ((Lie.kernelScalarExtension G k).symm X) l = _
  rw [h, Module.Basis.equivFun_apply, Module.Basis.baseChange_repr_tmul, smul_eq_mul, mul_one]

private theorem coordinate_of_basis (l : Fin n) :
    (Lie.finiteCoordinatesOfBasis G b).equiv (.of k (Adeles k))
        (lieKernelMapLinear G (Algebra.ofId k (Adeles k)) (b l)) = Pi.single l 1 := by
  have h : (Lie.kernelScalarExtension G (Adeles k)).symm
        (lieKernelMapLinear G (Algebra.ofId k (Adeles k)) (b l)) =
      (1 : Adeles k) ⊗ₜ[k] b l := by
    apply (Lie.kernelScalarExtension G (Adeles k)).injective
    rw [LinearEquiv.apply_symm_apply, Lie.kernelScalarExtension_tmul, one_smul]
  change (b.baseChange (Adeles k)).equivFun ((Lie.kernelScalarExtension G (Adeles k)).symm _) = _
  rw [h]
  funext r
  rw [Module.Basis.equivFun_apply, Module.Basis.baseChange_repr_tmul, Module.Basis.repr_self]
  by_cases hr : l = r
  · subst r
    simp
  · simp [Ne.symm hr]

omit [LocallyOfFiniteType G.X.hom] in
private theorem adjointRowMatrix_val (c : Lie.FiniteCoordinates G n) (g : AdelicGroupPoints k G) :
    (adjointRowMatrix c g).val =
      ((Lie.adjointRepresentation c).affineMatrix (.of k (Adeles k)) g).valᵀ := rfl

private theorem positive_adjoint (w : Fin n → characterLattice T)
    (hw : ∀ l, b l ∈ weightSpace i (w l)) (a : intrinsicSubgroup k T₀) :
    adjointRowMatrix (Lie.finiteCoordinatesOfBasis G b) (positiveMap k G T i T₀ j a) =
      AdelicGL.ofInfinite k n (torInf k n (fun l => scalarLog j a (w l))) := by
  let A := CommAlgCat.of k (Adeles k)
  let c := Lie.finiteCoordinatesOfBasis G b
  let g := positiveMap k G T i T₀ j a
  let t := a.val ≫ (CommGroupScheme.groupHom j).hom.hom
  have hg : g = t ≫ i.hom.hom := by
    change a.val ≫ (CommGroupScheme.groupHom j ≫ i).hom.hom = _
    simp only [t, Grp.comp_hom_hom, Category.assoc]
  apply Units.ext
  rw [ofInfinite_torInf_val, adjointRowMatrix_val]
  apply Matrix.ext
  intro l r
  let Y := lieKernelMapLinear G (Algebra.ofId k (Adeles k)) (b l)
  have hY : adjoint G (Adeles k) g Y = realScale k (Real.exp (scalarLog j a (w l))) • Y := by
    rw [hg, ← scalarLog_eval, Lie.characterValue_comp]
    exact (mem_weightSpace.mp (hw l)) (Adeles k) t
  have h := Lie.adjointRepresentation_affineAction c A g Y
  have hl : c.equiv A Y = Pi.single l 1 := coordinate_of_basis b l
  rw [MatrixRepresentation.affineAction_apply, hY, map_smul, hl, Matrix.mulVec_single_one] at h
  rw [Matrix.transpose_apply]
  have hr := congrFun h r
  change ((Lie.adjointRepresentation c).affineMatrix A g).val r l =
    realScale k (Real.exp (scalarLog j a (w l))) * (Pi.single l (1 : Adeles k) : Fin n → Adeles k) r at hr
  dsimp only [g, c, A] at hr
  rw [hr]
  by_cases e : l = r
  · subst r
    simp
  · simp [e, Ne.symm e]

private theorem adjoint_torus_compact (w : Fin n → characterLattice T)
    (hw : ∀ l, b l ∈ weightSpace i (w l)) (a : intrinsicSubgroup k T₀)
    (y : AdelicGroupPoints k G) :
    adjointRowMatrix (Lie.finiteCoordinatesOfBasis G b) (positiveMap k G T i T₀ j a * y)⁻¹ =
      AdelicGL.ofInfinite k n (torInf k n (fun l => scalarLog j a (-w l))) *
        adjointRowMatrix (Lie.finiteCoordinatesOfBasis G b) y⁻¹ := by
  have hfun : (fun l => scalarLog j a (-w l)) = -(fun l => scalarLog j a (w l)) :=
    funext fun _ => map_neg _ _
  rw [hfun, torInf_neg, map_inv, ← positive_adjoint j i b w hw]
  simp only [adjointRowMatrix, map_inv, inv_inv, map_mul]

variable (ν : cocharacterLattice T)

set_option maxHeartbeats 1000000 in
private theorem compact_right_factors (hG : IsConnectedReductive G)
    (hS : IsSiegelAlgebraicSetup k G T i ν T₀ j)
    (C : CompactFactors k G (Standard.unipotentScheme i ν ∅) (Standard.leviScheme i ν ∅))
    (t : ℝ≥0ˣ) (hC : IsSiegelCover k G T i ν T₀ j C t) :
    ∃ Y : Set (AdelicGroupPoints k G), IsCompact Y ∧
      ∀ z : NormOneRationalQuotient k G, ∃ g : normOneSubgroup k G,
        LeftCosetSpace.mk (rationalNormOneSubgroup k G) g = z ∧
        ∃ a ∈ weakSimpleRootChamber k T₀ T j G i ν t, ∃ y ∈ Y,
          g.val = positiveMap k G T i T₀ j a * y := by
  obtain ⟨D, hD, hcon⟩ := exists_isCompact_conj_unipotent_of_generic i ν j hG hS.1 hS.2.1
    C.omegaN C.compact_omegaN t
  let N := AdelicGroupPoints.map k (Standard.unipotentScheme i ν ∅) G
    (Standard.unipotentHom i ν ∅)
  let M := AdelicGroupPoints.map k (Standard.leviScheme i ν ∅) G (Standard.leviHom i ν ∅)
  let M' := fun m : normOneSubgroup k (Standard.leviScheme i ν ∅) => M m.val
  have hM : Continuous M' := M.continuous.comp continuous_subtype_val
  refine ⟨D * (M' '' C.omegaM) * (C.compactSubgroup : Set (AdelicGroupPoints k G)),
    (hD.mul (C.compact_omegaM.image hM)).mul C.compact_compactSubgroup, ?_⟩
  intro z
  obtain ⟨x, rfl⟩ := LeftCosetSpace.mk_surjective (rationalNormOneSubgroup k G) z
  have hx : x.val ∈ (rationalSubgroup k G : Set (AdelicGroupPoints k G)) *
      weakSiegelProduct k G T i ν (canonicalStandardFactors k G T i ν) C T₀ j t := by
    rw [hC.2]
    exact x.property
  obtain ⟨_, ⟨r, rfl⟩, s, hs, he⟩ := Set.mem_mul.mp hx
  let g : normOneSubgroup k G :=
    ⟨s, hS.weakSiegelProduct_subset_normOne k G T i ν T₀ j C t hs⟩
  have hrg : rationalNormOne k G r * g = x := Subtype.ext he
  refine ⟨g, ?_, ?_⟩
  · rw [← hrg]
    exact (LeftCosetSpace.mk_subgroup_mul (rationalNormOneSubgroup k G)
      ⟨rationalNormOne k G r, r, rfl⟩ g).symm
  · change ∃ a ∈ _, ∃ y ∈ _, s = positiveMap k G T i T₀ j a * y
    obtain ⟨u, hu, m, hm, a, ha, v, hv, hs'⟩ :=
      (mem_productSet_iff k G T i ν (canonicalStandardFactors k G T i ν) C T₀ j _ _).mp hs
    let p := positiveMap k G T i T₀ j a
    have hc : Commute p (M' m) :=
      positiveMap_commute_of_mem_standardLevi hS.2.2.2.2.2.1 j a ⟨m.val, rfl⟩
    refine ⟨a, ha, p⁻¹ * N u * p * M' m * v,
      Set.mul_mem_mul (Set.mul_mem_mul (hcon u hu a ha) ⟨m, hm, rfl⟩) hv, ?_⟩
    change N u * M' m * p * v = s at hs'
    rw [← hs']
    change N u * M' m * p * v = p * (p⁻¹ * N u * p * M' m * v)
    rw [mul_assoc (N u) (M' m) p, ← hc.eq]
    group

omit [LocallyOfFiniteType G.X.hom] in
private theorem lower_bound (t : ℝ≥0ˣ) {a : intrinsicSubgroup k T₀}
    (ha : a ∈ weakSimpleRootChamber k T₀ T j G i ν t) (α : simpleRelativeRoots i ν) :
    -|Real.log ((t : ℝ≥0) : ℝ) / Module.finrank ℚ k| ≤ scalarLog j a α.val := by
  have ht : 0 < ((t : ℝ≥0) : ℝ) := by exact_mod_cast t.ne_zero.bot_lt
  have hle : ((t : ℝ≥0) : ℝ) ≤ ((normCharacter k T₀ (j ≫ α.val) a.val : ℝ≥0) : ℝ) :=
    NNReal.coe_le_coe.mpr (ha α.val α.property)
  exact (neg_abs_le _).trans (div_le_div_of_nonneg_right (Real.log_le_log ht hle)
    (Nat.cast_nonneg _))

set_option maxHeartbeats 1200000 in
theorem parabolicCover : ParabolicCoverStatement.{u} := by
  intro k _ _ G _ _ hG
  obtain ⟨T, i, ν, T₀, j, hS, C, t, hC⟩ := adelicSiegelReduction k G hG
  let := (hS.1.1.1.finite_simpleRelativeRoots i ν).fintype
  obtain ⟨n, b, w, m, hw, hm, hroot⟩ := rootCoordinates hG i hS.1 ν hS.2.1
  let c : Lie.FiniteCoordinates G n := Lie.finiteCoordinatesOfBasis G b
  obtain ⟨Y, hY, hrep⟩ := compact_right_factors j i ν hG hS C t hC
  refine ⟨n, c, simpleRelativeRoots i ν, inferInstance, m, fun f hf => ?_⟩
  let q : AdelicGroupPoints k G → AdelicGL k n := adjointRowMatrix c ∘ Inv.inv
  have hq : Continuous q := by
    exact (continuous_adjointRowMatrix (G := G) (k := k) c).comp continuous_inv
  refine ⟨|Real.log ((t : ℝ≥0) : ℝ) / Module.finrank ℚ k|, q '' Y,
    abs_nonneg _, hY.image hq, ?_⟩
  intro z
  obtain ⟨g, hg, a, ha, y, hy, he⟩ := hrep z
  refine ⟨g, (fun α => scalarLog j a α.val), (fun l => scalarLog j a (-w l)),
    q y, hg, ⟨y, hy, rfl⟩, ?_, lower_bound j i ν t ha, ?_, ?_⟩
  · rw [he]
    dsimp only [q, Function.comp_apply, c]
    exact adjoint_torus_compact j i b w hw a y
  · intro l
    rcases hm l with hl | hl
    · exact Or.inl ((congrArg (scalarLog j a) hl).trans (scalarLog_sum j a (m l)))
    · exact Or.inr ((map_neg _ _).trans
        (congrArg Neg.neg ((congrArg (scalarLog j a) hl).trans (scalarLog_sum j a (m l)))))
  · intro X hX α
    obtain ⟨l, hl, hpos, hneg⟩ :=
      hroot α X (hf g X hX i hS.1 ν hS.2.1 α.val α.property)
    exact ⟨l, (coordinate_of_rational b X l).trans_ne hl, hpos,
      (congrArg (scalarLog j a) hneg).trans (scalarLog_sum j a (m l))⟩

end Langlands.Endoscopy.LieGlobal
