import Langlands.Endoscopy.Weighted.RaoExponential
import Langlands.Endoscopy.Weighted.LocalExponential.CoordinateGraph
import Langlands.Endoscopy.Weighted.ExponentialNaturalityProof
import Langlands.GroupScheme.Dynamic.AffineRepresentability
import Langlands.GroupScheme.Dynamic.SplitContractingSubgroup
import Langlands.GroupScheme.Dynamic.SmoothProof
import Langlands.GroupScheme.Dynamic.LieProof
import Langlands.GroupScheme.Lie.UnipotentTangent
import Langlands.GroupScheme.Lie.AdjointDominance
import Langlands.GroupScheme.Unipotent.ExponentialCoordinates
import Langlands.GroupScheme.AffineLinearEmbeddingProof
import Langlands.GroupScheme.Rational.MatrixEntryBoundedCompactness
import Langlands.BruhatTits.Unipotent.RationalPointCompactOpen

/-! # Exponential coordinates on positive weight spaces: proof -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie
open scoped Langlands.Endoscopy.Weighted.RationalLie

namespace Langlands.Endoscopy.Weighted.Unramified

universe t

namespace RaoExponentialProof

section Weights

variable {F : Type t} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)

/-- The weights at least one are the weights `n + 1` for natural `n`. -/
theorem weightsFrom_one_eq :
    RationalLie.weightsFrom χ 1 = ⨆ n : ℕ, weightSpace χ (Gm.powerHom _ ((n : ℤ) + 1)) := by
  apply le_antisymm
  · refine iSup_le fun m => iSup_le fun hm => ?_
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (k : ℤ) + 1 := ⟨(m - 1).toNat, by omega⟩
    exact le_iSup (fun n : ℕ => weightSpace χ (Gm.powerHom _ ((n : ℤ) + 1))) k
  · refine iSup_le fun n => ?_
    exact le_iSup_of_le ((n : ℤ) + 1) (le_iSup_of_le (by omega) le_rfl)

/-- A representative of the dynamic unipotent subgroup has the positive weights as the
image of its Lie algebra. -/
theorem range_targetMapLinear [LocallyOfFiniteType G.X.hom]
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom] {j : H ⟶ G}
    (hj : (Dynamic.unipotent χ).IsRepresentedBy j) :
    LinearMap.range (Lie.targetMapLinear j F) = RationalLie.weightsFrom χ 1 := by
  have : Mono j.hom.hom := hj.1
  ext X
  have h : X.toMul.val ∈ (Dynamic.unipotent χ).carrier _ ↔
      X ∈ ⨆ n : ℕ, weightSpace χ (Gm.powerHom _ ((n : ℤ) + 1)) :=
    (dynamicLie F G χ X.toMul).2.2
  rw [weightsFrom_one_eq]
  refine Iff.trans ?_ h
  rw [← hj.2]
  constructor
  · rintro ⟨Y, rfl⟩
    exact ⟨Y.toMul.val, rfl⟩
  · intro hx
    obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.mp hx
    have hyk : y ∈ lieKernel H F :=
      mem_lieKernel_of_comp j y (by rw [hy]; exact X.toMul.property)
    exact ⟨Additive.ofMul ⟨y, hyk⟩, Additive.toMul.injective (Subtype.ext hy)⟩

end Weights

section Series

variable {F : Type t} [Field F]

/-- In a unipotent group every representation differential has vanishing `n`-th power,
and so does every image of its Lie algebra under a homomorphism. -/
theorem kernelDifferential_pow_eq_zero {H G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom H.X.hom] [IsAffineHom G.X.hom] (hH : H.IsUnipotent) (j : H ⟶ G) {n : ℕ}
    (ρ : MatrixRepresentation G (Fin n)) (Z : Additive (lieKernel H F)) :
    (ρ.kernelDifferential F (Lie.targetMapLinear j F Z)) ^ n = 0 := by
  have h : (ρ.restrict j).kernelDifferential F Z =
      ρ.kernelDifferential F (Lie.targetMapLinear j F Z) :=
    ρ.tangentMatrix_restrict j Z.toMul
  rw [← h, MatrixRepresentation.kernelDifferential_apply]
  exact MatrixRepresentation.tangentMatrix_pow_eq_zero_of_isUnipotent hH (ρ.restrict j) F Z.toMul

/-- The exponential series of a matrix with vanishing `n`-th power sums to its
truncation before degree `n`. -/
theorem hasSum_uexp [TopologicalSpace F] {n : ℕ} {N : Matrix (Fin n) (Fin n) F}
    (hN : N ^ n = 0) :
    HasSum (fun m : ℕ => (m.factorial : F)⁻¹ • N ^ m) (Unipotent.uexp F n N) := by
  refine hasSum_sum_of_ne_finset_zero fun m hm => ?_
  rw [Finset.mem_range, not_lt] at hm
  rw [pow_eq_zero_of_le hm hN, smul_zero]

/-- The identity is the exponential of zero. -/
theorem isLieExponential_zero [TopologicalSpace F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] :
    IsLieExponential G 0 1 := by
  intro n ρ
  rw [map_one, Units.val_one, map_zero]
  convert hasSum_single (f := fun m : ℕ => (m.factorial : F)⁻¹ • (0 : Matrix (Fin n) (Fin n) F) ^ m)
    0 fun m hm => by rw [zero_pow hm, smul_zero] using 1
  simp

end Series

section LocalField

variable {F : Type t} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- A tangent vector with nilpotent differentials in every representation has a unique
Lie exponential. -/
theorem existsUnique_of_nilpotent {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] (X : Additive (lieKernel G F))
    (hX : ∀ n (ρ : MatrixRepresentation G (Fin n)), (ρ.kernelDifferential F X) ^ n = 0) :
    ∃! g, IsLieExponential G X g := by
  let : UniformSpace F := IsTopologicalAddGroup.rightUniformSpace F
  have : IsUniformAddGroup F := isUniformAddGroup_of_addCommGroup (G := F)
  have : NonarchimedeanRing F := by
    convert! ValuativeRel.nonarchimedeanRing F using 1
    exact Valuation.toTopologicalSpace_eq (ValuativeRel.valuation F)
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  exact LocalExp.exists_rational_exp X fun n ρ => (hasSum_uexp (hX n ρ)).summable

/-- On a unipotent group every rational point is a Lie exponential. -/
theorem exists_isLieExponential {U : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom U.X.hom] [LocallyOfFiniteType U.X.hom] (hU : U.IsUnipotent)
    (u : rationalPoints U) : ∃ Z, IsLieExponential U Z u := by
  have : IsAffine U.X.left := isAffine_of_isAffineHom U.X.hom
  have hnil : ∀ (Z : Additive (lieKernel U F)) n (ρ : MatrixRepresentation U (Fin n)),
      (ρ.kernelDifferential F Z) ^ n = 0 := fun Z n ρ => by
    rw [MatrixRepresentation.kernelDifferential_apply]
    exact MatrixRepresentation.tangentMatrix_pow_eq_zero_of_isUnipotent hU ρ F Z.toMul
  let A := AffineCoordinates.hopfAlgebra U
  have : Algebra.FiniteType F A := AffineCoordinates.algebraFiniteType U
  obtain ⟨n, M, hcomul, hcounit, hgen, hdiag, hlow⟩ :=
    Algebra.GradedHopf.exists_unitriangular_matrixCoefficients A
      (IsUnipotent.of_iso (AffineCoordinates.hopfSpecIso U) hU)
  let K := Unipotent.UnitriangularCoefficients.mk (n := n) M hcomul hcounit hgen hdiag hlow
  let Z := K.lieEquiv.symm (K.logPoint u)
  obtain ⟨g, hg, -⟩ := existsUnique_of_nilpotent Z (hnil Z)
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have hgu : g = u := by
    apply K.rationalMatrix_rep_injective
    show (K.rep.rationalMatrix g : Matrix (Fin n) (Fin n) F) = K.rep.rationalMatrix u
    rw [(hg n K.rep).unique (hasSum_uexp (hnil Z n K.rep)), ← K.coe_lieEquiv,
      LinearEquiv.apply_symm_apply, ← K.rationalMatrix_expPoint, K.expPoint_logPoint]
  exact ⟨Z, hgu ▸ hg⟩

end LocalField

end RaoExponentialProof

open RaoExponentialProof in
/-- On a linear subspace of the positive weights the exponential series defines a closed
embedding into the rational points. Its values lie in the rational dynamic unipotent
subgroup, which it fills on the whole positive part, and its matrices are polynomial. -/
theorem raoExponential : RaoExponentialStatement.{t} := by
  intro F _ _ _ _ _ G _ _ _ χ α _ i hi hrange
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  -- The dynamic unipotent subgroup and the lift of the given subspace to its Lie algebra.
  let U := Dynamic.Affine.unipotentScheme χ
  let j : U ⟶ G := Dynamic.Affine.unipotentHom χ
  have hj : (Dynamic.unipotent χ).IsRepresentedBy j :=
    Dynamic.Affine.isRepresentedBy_unipotentHom χ
  have hc : IsClosedSubgroup j := Dynamic.Affine.isClosedSubgroup_unipotentHom χ
  have : IsAffineHom U.X.hom := hc.isAffineHom
  have : Smooth U.X.hom := (dynamicSmooth F G χ U j).2.2 hj
  have hU : U.IsUnipotent := Dynamic.isUnipotent_of_isRepresentedBy_unipotent χ hj hc
  have hR := range_targetMapLinear χ hj
  have lift : ∀ x, ∃ Z, Lie.targetMapLinear j F Z = i x := fun x =>
    LinearMap.mem_range.mp (hR ▸ hrange (LinearMap.mem_range_self i x))
  have nil : ∀ x n (ρ : MatrixRepresentation G (Fin n)),
      (ρ.kernelDifferential F (i x)) ^ n = 0 := by
    intro x n ρ
    obtain ⟨Z, hZ⟩ := lift x
    rw [← hZ]
    exact kernelDifferential_pow_eq_zero hU j ρ Z
  -- The exponential and its matrices.
  choose E hE using fun x => existsUnique_of_nilpotent (i x) (nil x)
  have hEiff : ∀ x g, IsLieExponential G (i x) g ↔ E x = g := fun x g =>
    ⟨fun h => ((hE x).2 g h).symm, fun h => h ▸ (hE x).1⟩
  have hmat : ∀ x n (ρ : MatrixRepresentation G (Fin n)),
      (ρ.rationalMatrix (E x) : Matrix (Fin n) (Fin n) F) =
        Unipotent.uexp F n (ρ.kernelDifferential F (i x)) :=
    fun x n ρ => ((hE x).1 n ρ).unique (hasSum_uexp (nil x n ρ))
  have hE0 : E 0 = 1 := (hEiff 0 1).1 (by rw [map_zero]; exact isLieExponential_zero G)
  have hEneg : ∀ x, E (-x) = (E x)⁻¹ := by
    intro x
    refine eq_inv_of_mul_eq_one_left (LocalExp.rational_ext _ _ fun n ρ => ?_)
    rw [map_mul, map_one, Units.val_mul, Units.val_one, hmat, hmat, map_neg, map_neg]
    exact Unipotent.uexp_neg_mul_uexp (nil x n ρ)
  have hconj : ∀ (q : rationalPoints G) x y, q⁻¹ • i x = i y → E y = q⁻¹ * E x * q := by
    intro q x y hxy
    have h := ((exponentialNaturality F G).2 q⁻¹ (i x)).2 (E x) (hE x).1
    have h' : IsLieExponential G (q⁻¹ • i x) (q⁻¹ * E x * q⁻¹⁻¹) := h
    rw [hxy, inv_inv] at h'
    exact (hEiff y _).1 h'
  -- Exponentials of the dynamic unipotent subgroup.
  have hEmap : ∀ x Z, Lie.targetMapLinear j F Z = i x → ∀ g, IsLieExponential U Z g →
      E x = rationalPoints.map j g := by
    intro x Z hZ g hg
    have h := hg.map j
    rw [hZ] at h
    exact (hEiff x _).1 h
  have hmemU : ∀ x, E x ∈ RationalPoint.unipotent χ := by
    intro x
    obtain ⟨Z, hZ⟩ := lift x
    obtain ⟨g, hg, -⟩ := existsUnique_of_nilpotent Z fun n ρ => by
      rw [MatrixRepresentation.kernelDifferential_apply]
      exact MatrixRepresentation.tangentMatrix_pow_eq_zero_of_isUnipotent hU ρ F Z.toMul
    rw [hEmap x Z hZ g hg]
    change _ ∈ (Dynamic.unipotent χ).carrier _
    rw [← hj.2]
    exact SubgroupFunctor.mem_range.mpr ⟨g, rfl⟩
  have hsurj : LinearMap.range i = RationalLie.weightsFrom χ 1 →
      Set.range E = (RationalPoint.unipotent χ : Set (rationalPoints G)) := by
    intro hri
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact hmemU x
    · intro v hv
      change v ∈ (Dynamic.unipotent χ).carrier _ at hv
      rw [← hj.2] at hv
      obtain ⟨u, rfl⟩ := SubgroupFunctor.mem_range.mp hv
      obtain ⟨Z, hZ⟩ := exists_isLieExponential hU u
      obtain ⟨x, hx⟩ : Lie.targetMapLinear j F Z ∈ LinearMap.range i := by
        rw [hri, ← hR]
        exact LinearMap.mem_range_self _ Z
      exact ⟨x, hEmap x Z hx.symm u hZ⟩
  -- A closed linear embedding of the group and the closed embedding of the exponential.
  obtain ⟨N, ρ0, hρ0⟩ := affineLinearEmbeddingStatement F G inferInstance inferInstance
  have : Mono ρ0.hom.hom := by
    have := hρ0.mono
    exact Over.mono_of_mono_left _
  let D : (α → F) →ₗ[F] Matrix (Fin N) (Fin N) F := ρ0.kernelDifferential F ∘ₗ i
  have hD : Function.Injective D := (Lie.kernelDifferential_injective ρ0 inferInstance).comp hi
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective D (LinearMap.ker_eq_bot.2 hD)
  have hemb := ρ0.isClosedEmbedding_rationalMatrix hρ0
  let f : rationalPoints G → (α → F) := fun g =>
    L (Unipotent.ulog F N (ρ0.rationalMatrix g : Matrix (Fin N) (Fin N) F))
  have hfE : Function.LeftInverse f E := by
    intro x
    show L (Unipotent.ulog F N (ρ0.rationalMatrix (E x) : Matrix (Fin N) (Fin N) F)) = x
    rw [hmat, Unipotent.ulog_uexp (nil x N ρ0)]
    exact LinearMap.congr_fun hL x
  have hf : Continuous f :=
    (Unipotent.continuous_linearMap_matrix L).comp
      (Unipotent.continuous_ulog.comp (Units.continuous_val.comp hemb.continuous))
  have hEc : Continuous E := by
    refine hemb.isInducing.continuous_iff.2 (Units.continuous_iff.2 ⟨?_, ?_⟩)
    · have h : (Units.val ∘ ρ0.rationalMatrix ∘ E) = fun x => Unipotent.uexp F N (D x) :=
        funext fun x => hmat x N ρ0
      rw [h]
      exact Unipotent.continuous_uexp.comp (LinearMap.continuous_on_pi D)
    · have h : (fun x => ((((ρ0.rationalMatrix ∘ E) x)⁻¹ : (Matrix (Fin N) (Fin N) F)ˣ) :
          Matrix (Fin N) (Fin N) F)) = fun x => Unipotent.uexp F N (D (-x)) := by
        funext x
        rw [Function.comp_apply, ← map_inv, ← hEneg, hmat]
        rfl
      rw [h]
      exact Unipotent.continuous_uexp.comp ((LinearMap.continuous_on_pi D).comp continuous_neg)
  have : T2Space (rationalPoints G) := rationalPoint_t2Space F G
  -- Nilpotence and polynomial matrices in every representation.
  have hpoly : ∀ (n : ℕ) (ρ : MatrixRepresentation G (Fin n)),
      (∀ x, (ρ.kernelDifferential F (i x)) ^ n = 0 ∧
        ((ρ.rationalMatrix (E x) : Matrix (Fin n) (Fin n) F) - 1) ^ n = 0) ∧
      ∃ p : Matrix (Fin n) (Fin n) (MvPolynomial α F), ∀ x a b,
        ρ.rationalMatrix (E x) a b = MvPolynomial.eval x (p a b) := by
    intro n ρ
    refine ⟨fun x => ⟨nil x n ρ, by rw [hmat]; exact Unipotent.uexp_sub_one_pow (nil x n ρ)⟩, ?_⟩
    classical
    let Dρ : (α → F) →ₗ[F] Matrix (Fin n) (Fin n) F := ρ.kernelDifferential F ∘ₗ i
    let M : Matrix (Fin n) (Fin n) (MvPolynomial α F) := fun a b =>
      ∑ k, MvPolynomial.X k * MvPolynomial.C (Dρ (fun l => if k = l then 1 else 0) a b)
    refine ⟨Unipotent.uexp F n M, fun x a b => ?_⟩
    have hM : M.map (MvPolynomial.aeval x) = Dρ x := by
      ext a b
      rw [Matrix.map_apply, LinearMap.pi_apply_eq_sum_univ Dρ x]
      simp [M, Matrix.sum_apply, Matrix.smul_apply]
    have h := congrArg (fun P : Matrix (Fin n) (Fin n) F => P a b)
      (Unipotent.map_uexp (MvPolynomial.aeval x).mapMatrix n M)
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply] at h
    rw [hM] at h
    rw [hmat]
    exact h.symm.trans (DFunLike.congr_fun (MvPolynomial.coe_aeval_eq_eval x) _)
  exact ⟨E, hfE.isClosedEmbedding hf hEc, hEiff, hE0, hEneg, hconj, hmemU, hsurj, hpoly⟩

end Langlands.Endoscopy.Weighted.Unramified
