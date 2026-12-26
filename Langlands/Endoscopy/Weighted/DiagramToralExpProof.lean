import Langlands.Endoscopy.Weighted.DiagramToralExp
import Langlands.GroupScheme.Chevalley.ActualRepresentationExtension
import Langlands.GroupScheme.MatrixRepresentation.BaseChangedWeightExistence
import Langlands.GroupScheme.MatrixRepresentation.CharacterDifferential
import Langlands.GroupScheme.MatrixRepresentation.SplitTorusCharacterDecomposition
import Langlands.GroupScheme.Torus.EquivariantCharacterValueDescent
import Langlands.GroupScheme.Torus.SeparablyClosedSplitting
import Langlands.GroupScheme.Lie.PrimePowerFieldExtension
import Langlands.GroupScheme.Lie.UnipotentTangent
import Langlands.GroupScheme.MatrixRepresentationRationalPoints
import Langlands.GroupScheme.Torus.BaseChange
import Langlands.Geometry.Building.RootPointLieFieldExtension
import Langlands.Galois.Local.AbsoluteDefinitions
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-! # The geometric exponential graph restricted to a maximal torus

The proof of `DiagramToralExpStatement` builds the torus point from the
scalar exponentials of the character differentials and compares it with the
given point of `G` in a faithful representation.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped Matrix CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme GaloisPointComparison CharZeroLocalField

namespace DiagramToralExp

section Matrices

variable {K : Type} [Field K] {m n r : ℕ}

private theorem intertwine_pow {C : Matrix (Fin m) (Fin r) K}
    {A : Matrix (Fin m) (Fin m) K} {B : Matrix (Fin r) (Fin r) K}
    (hC : C * B = A * C) (l : ℕ) : C * B ^ l = A ^ l * C := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ, pow_succ A, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hC,
      Matrix.mul_assoc]

/-- Powers of a subquotient matrix are compressions of the ambient powers. -/
private theorem subquotient_pow {C : Matrix (Fin m) (Fin r) K} {D : Matrix (Fin n) (Fin r) K}
    {L : Matrix (Fin r) (Fin m) K} {R : Matrix (Fin r) (Fin n) K}
    (hL : L * C = 1) (hR : D * R = 1)
    {A : Matrix (Fin m) (Fin m) K} {B : Matrix (Fin r) (Fin r) K} {Z : Matrix (Fin n) (Fin n) K}
    (hC : C * B = A * C) (hD : D * B = Z * D) (l : ℕ) :
    Z ^ l = D * L * A ^ l * (C * R) := by
  calc Z ^ l = Z ^ l * D * R := by rw [Matrix.mul_assoc, hR, Matrix.mul_one]
    _ = D * (L * C) * B ^ l * R := by
        rw [← intertwine_pow hD, hL, Matrix.mul_one]
    _ = D * L * A ^ l * (C * R) := by
        rw [show D * (L * C) * B ^ l * R = D * L * (C * B ^ l) * R by
          simp only [Matrix.mul_assoc], intertwine_pow hC]
        simp only [Matrix.mul_assoc]

variable [TopologicalSpace K] [IsTopologicalRing K]

/-- Compression by fixed matrices as a continuous additive map. -/
private def compress (P : Matrix (Fin n) (Fin m) K) (Q : Matrix (Fin m) (Fin n) K) :
    Matrix (Fin m) (Fin m) K →+ Matrix (Fin n) (Fin n) K where
  toFun M := P * M * Q
  map_zero' := by simp
  map_add' M N := by simp [Matrix.mul_add, Matrix.add_mul]

private theorem continuous_compress (P : Matrix (Fin n) (Fin m) K)
    (Q : Matrix (Fin m) (Fin n) K) : Continuous (compress P Q) :=
  (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const

variable {C : Matrix (Fin m) (Fin r) K} {D : Matrix (Fin n) (Fin r) K}
    {L : Matrix (Fin r) (Fin m) K} {R : Matrix (Fin r) (Fin n) K}
    (hL : L * C = 1) (hR : D * R = 1)

include hL hR in
/-- The divided power series passes to a subquotient. -/
private theorem hasSum_subquotient
    {A : Matrix (Fin m) (Fin m) K} {B : Matrix (Fin r) (Fin r) K} {Z : Matrix (Fin n) (Fin n) K}
    (hC : C * B = A * C) (hD : D * B = Z * D) {S : Matrix (Fin m) (Fin m) K}
    (h : HasSum (fun l : ℕ => (l.factorial : K)⁻¹ • A ^ l) S) :
    HasSum (fun l : ℕ => (l.factorial : K)⁻¹ • Z ^ l) (D * L * S * (C * R)) := by
  have h' := h.map (compress (D * L) (C * R)) (continuous_compress _ _)
  convert h' using 1
  funext l
  simp only [Function.comp_apply, compress, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Matrix.mul_smul, Matrix.smul_mul, subquotient_pow hL hR hC hD l]
  all_goals rfl

include hL hR in
/-- The scaled power limit passes to a subquotient. -/
private theorem tendsto_subquotient
    {A : Matrix (Fin m) (Fin m) K} {B : Matrix (Fin r) (Fin r) K} {Z : Matrix (Fin n) (Fin n) K}
    {A' : Matrix (Fin m) (Fin m) K} {B' : Matrix (Fin r) (Fin r) K}
    {Z' : Matrix (Fin n) (Fin n) K}
    (hC : C * B = A * C) (hD : D * B = Z * D) (hC' : C * B' = A' * C) (hD' : D * B' = Z' * D)
    (s : ℕ → K) (q : ℕ → ℕ)
    (h : Tendsto (fun j => s j • (A' ^ q j - 1)) atTop (𝓝 A)) :
    Tendsto (fun j => s j • (Z' ^ q j - 1)) atTop (𝓝 Z) := by
  have h' := ((continuous_compress (D * L) (C * R)).tendsto A).comp h
  have h1 := subquotient_pow hL hR hC hD 1
  rw [pow_one, pow_one] at h1
  have h0 := subquotient_pow hL hR hC' hD' 0
  rw [pow_zero, pow_zero, Matrix.mul_one] at h0
  rw [h1]
  convert h' using 1
  funext j
  simp only [Function.comp_apply, compress, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul]
  rw [← subquotient_pow hL hR hC' hD' (q j), Matrix.mul_one, ← h0]
  all_goals rfl

include hL hR in
/-- Both limits of an exponential pair pass to a subquotient. -/
private theorem pair_subquotient
    {A : Matrix (Fin m) (Fin m) K} {B : Matrix (Fin r) (Fin r) K} {Z : Matrix (Fin n) (Fin n) K}
    {A' : Matrix (Fin m) (Fin m) K} {B' : Matrix (Fin r) (Fin r) K}
    {Z' : Matrix (Fin n) (Fin n) K}
    (hC : C * B = A * C) (hD : D * B = Z * D) (hC' : C * B' = A' * C) (hD' : D * B' = Z' * D)
    (p : ℕ) (h : HasSum (fun l : ℕ => (l.factorial : K)⁻¹ • A ^ l) A' ∧
      Tendsto (fun j : ℕ => ((p : K) ^ j)⁻¹ • (A' ^ (p ^ j) - 1)) atTop (𝓝 A)) :
    HasSum (fun l : ℕ => (l.factorial : K)⁻¹ • Z ^ l) Z' ∧
      Tendsto (fun j : ℕ => ((p : K) ^ j)⁻¹ • (Z' ^ (p ^ j) - 1)) atTop (𝓝 Z) := by
  have h1 := subquotient_pow hL hR hC' hD' 1
  rw [pow_one, pow_one] at h1
  refine ⟨?_, tendsto_subquotient hL hR hC hD hC' hD' _ _ h.2⟩
  rw [h1]
  exact hasSum_subquotient hL hR hC hD h.1

end Matrices

/-- Injective and surjective constant matrices have one-sided inverses after
extending scalars. -/
private theorem exists_inverses {F K : Type} [Field F] [CommRing K] [Algebra F K] {m n r : ℕ}
    {C : Matrix (Fin m) (Fin r) F} {D : Matrix (Fin n) (Fin r) F}
    (hCi : Function.Injective C.mulVecLin) (hDs : Function.Surjective D.mulVecLin) :
    ∃ (L : Matrix (Fin r) (Fin m) K) (R : Matrix (Fin r) (Fin n) K),
      L * C.map (algebraMap F K) = 1 ∧ D.map (algebraMap F K) * R = 1 := by
  obtain ⟨L, hL⟩ := C.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hCi)
  obtain ⟨R, hR⟩ := D.mulVecLin.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hDs)
  have hLC : LinearMap.toMatrix' L * C = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
    exact hL
  have hDR : D * LinearMap.toMatrix' R = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
    exact hR
  refine ⟨(LinearMap.toMatrix' L).map (algebraMap F K),
    (LinearMap.toMatrix' R).map (algebraMap F K), ?_, ?_⟩
  · rw [← Matrix.map_mul, hLC, Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [← Matrix.map_mul, hDR, Matrix.map_one _ (map_zero _) (map_one _)]

section Scalar

variable {E : Type*} [NormedField E]

/-- The sum of the exponential series; it is used only where the series converges. -/
private def sexp (z : E) : E := ∑' l : ℕ, z ^ l / (l.factorial : E)

private theorem sexp_zero : sexp (0 : E) = 1 := by
  unfold sexp
  rw [tsum_eq_single 0]
  · simp
  · intro l hl
    simp [zero_pow hl]

private theorem sexp_add [IsUltrametricDist E] [CharZero E] {a b : E} (ha : Summable fun l : ℕ => a ^ l / (l.factorial : E))
    (hb : Summable fun l : ℕ => b ^ l / (l.factorial : E)) :
    sexp (a + b) = sexp a * sexp b := by
  have hn : NonarchimedeanAddGroup E := IsUltrametricDist.nonarchimedeanAddGroup
  have : NonarchimedeanRing E :=
    { toIsTopologicalRing := inferInstance
      is_nonarchimedean := hn.is_nonarchimedean }
  have hfg : Summable fun x : ℕ × ℕ =>
      a ^ x.1 / (x.1.factorial : E) * (b ^ x.2 / (x.2.factorial : E)) := by
    have := @Summable.mul_of_nonarchimedean ℕ ℕ E _ _ _ this _ _ ha hb
    exact this
  unfold sexp
  rw [ha.tsum_mul_tsum_eq_tsum_sum_antidiagonal hb hfg]
  refine tsum_congr fun l => ?_
  rw [(Commute.all a b).add_pow', Finset.sum_div]
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hij, nsmul_eq_mul, Nat.cast_add_choose]
  field_simp [Nat.factorial_ne_zero]

variable {n : ℕ}

private theorem pow_mulVec {A : Matrix (Fin n) (Fin n) E} {z : E} {v : Fin n → E}
    (h : A *ᵥ v = z • v) (l : ℕ) : A ^ l *ᵥ v = z ^ l • v := by
  induction l with
  | zero => simp
  | succ l ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, h, smul_smul,
      pow_succ]

private theorem series_mulVec {A M : Matrix (Fin n) (Fin n) E} {z : E} {v : Fin n → E}
    (hs : HasSum (fun l : ℕ => (l.factorial : E)⁻¹ • A ^ l) M) (h : A *ᵥ v = z • v) :
    HasSum (fun l : ℕ => (z ^ l / (l.factorial : E)) • v) (M *ᵥ v) := by
  let e : Matrix (Fin n) (Fin n) E →+ (Fin n → E) :=
    { toFun := fun N => N *ᵥ v
      map_zero' := Matrix.zero_mulVec v
      map_add' := fun M N => Matrix.add_mulVec M N v }
  have hc : Continuous e := Continuous.matrix_mulVec continuous_id continuous_const
  have h' := hs.map e hc
  convert h' using 1
  funext l
  change (z ^ l / (l.factorial : E)) • v = ((l.factorial : E)⁻¹ • A ^ l) *ᵥ v
  rw [Matrix.smul_mulVec, pow_mulVec h, smul_smul, div_eq_mul_inv, mul_comm]

private theorem summable_of_mulVec {z : E} {v w : Fin n → E} (hv : v ≠ 0)
    (h : HasSum (fun l : ℕ => (z ^ l / (l.factorial : E)) • v) w) :
    Summable fun l : ℕ => z ^ l / (l.factorial : E) := by
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hv (funext hc)
  have hj' := (Pi.hasSum.mp h j).mul_right (v j)⁻¹
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_inv_cancel₀ hj, mul_one] at hj'
  exact hj'.summable

private theorem mulVec_of_series {A M : Matrix (Fin n) (Fin n) E} {z : E} {v : Fin n → E}
    (hs : HasSum (fun l : ℕ => (l.factorial : E)⁻¹ • A ^ l) M) (h : A *ᵥ v = z • v) :
    M *ᵥ v = sexp z • v := by
  have h1 := series_mulVec hs h
  by_cases hv : v = 0
  · subst hv
    simp
  exact h1.unique ((summable_of_mulVec hv h1).hasSum.smul_const v)

end Scalar

section Intertwining

variable {F : Type} [Field F] {H : GroupScheme (Spec (CommRingCat.of F))} {m n : ℕ}
  (K : Type) [CommRing K] [Algebra F K]

/-- Constant intertwiners also intertwine tangent matrices with coefficients in
an arbitrary algebra. -/
theorem intertwines_tangentMatrix {ρ : MatrixRepresentation H (Fin n)}
    {σ : MatrixRepresentation H (Fin m)} {C : Matrix (Fin m) (Fin n) F}
    (hC : MatrixRepresentation.Intertwines ρ σ C) (X : lieKernel H K) :
    C.map (algebraMap F K) * ρ.tangentMatrix K X =
      σ.tangentMatrix K X * C.map (algebraMap F K) := by
  have h := hC (CommAlgCat.of (CommRingCat.of F) (DualNumber K)) X.val
  apply Matrix.ext
  intro i j
  have hij := congrArg (fun M => (M i j).snd) h
  change (C.map (algebraMap F K) * Matrix.of (fun i j =>
    ((ρ.affineMatrix (CommAlgCat.of (CommRingCat.of F) (DualNumber K)) X.val :
      Matrix (Fin n) (Fin n) (DualNumber K)) i j).snd)) i j =
    (Matrix.of (fun i j =>
    ((σ.affineMatrix (CommAlgCat.of (CommRingCat.of F) (DualNumber K)) X.val :
      Matrix (Fin m) (Fin m) (DualNumber K)) i j).snd) * C.map (algebraMap F K)) i j
  simpa [Matrix.mul_apply, Matrix.map_apply, TrivSqZeroExt.algebraMap_eq_inl',
    TrivSqZeroExt.snd_sum] using hij

end Intertwining

section Weights

variable {F : Type} [Field F] (K : Type) [Field K] [Algebra F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffineHom T.toGrp.X.hom]

local notation "TK" => Functor.obj (CommGroupScheme.baseChange (algebraBaseMap F K)) T
local notation "rc" => rationalCharacters.equivCharacterLattice TK

private local instance affineBC : IsAffineHom (baseChanged F K T.toGrp).X.hom :=
  inferInstanceAs (IsAffineHom (Limits.pullback.snd T.toGrp.X.hom (baseMap F K)))

private theorem differential_action {n : ℕ} (σ : MatrixRepresentation T.toGrp (Fin n))
    (ψ : rationalCharacters (TK).toGrp) {v : Fin n → K}
    (hv : v ∈ (σ.baseChange (algebraBaseMap F K)).characterSpace ψ)
    (Y : Additive (lieKernel T.toGrp K)) :
    σ.kernelDifferential K Y *ᵥ v = diagramGeometricDifferential K T (rc ψ) Y • v := by
  have h := (σ.baseChange (algebraBaseMap F K)).tangentMatrix_mulVec_of_mem_characterSpace ψ hv
    ((Lie.kernelBaseChangeEquiv F K T.toGrp K).symm Y.toMul)
  rw [MatrixRepresentation.tangentMatrix_baseChange, MulEquiv.apply_symm_apply] at h
  exact h

private theorem point_action {n : ℕ} (σ : MatrixRepresentation T.toGrp (Fin n))
    (ψ : rationalCharacters (TK).toGrp) {v : Fin n → K}
    (hv : v ∈ (σ.baseChange (algebraBaseMap F K)).characterSpace ψ)
    (s : Lie.AffinePoints (TK).toGrp K) :
    (σ.affineMatrix (CommAlgCat.of (CommRingCat.of F) K)
      (Lie.affineBaseChangeEquiv F K T.toGrp K s) : Matrix (Fin n) (Fin n) K) *ᵥ v =
      (Lie.characterValue (rc ψ) s : K) • v := by
  have h := MatrixRepresentation.characterSpace_affine hv
    (CommAlgCat.of (CommRingCat.of K) K) s
  have he := MatrixRepresentation.affineMatrix_baseChange σ K s
  rw [← he]
  exact h

/-- On a split base change, matrices agreeing on all weight vectors agree. -/
private theorem matrix_eq_of_weights (hT : IsSplitTorus (TK).toGrp) {n : ℕ}
    (σ : MatrixRepresentation T.toGrp (Fin n)) {M N : Matrix (Fin n) (Fin n) K}
    (h : ∀ ψ, ∀ v ∈ (σ.baseChange (algebraBaseMap F K)).characterSpace ψ, M *ᵥ v = N *ᵥ v) :
    M = N := by
  have hspan := MatrixRepresentation.iSup_characterSpace_eq_top_of_isSplitTorus hT
    (σ.baseChange (algebraBaseMap F K))
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro x
  have hx : x ∈ (⊤ : Submodule K (Fin n → K)) := trivial
  rw [← hspan] at hx
  refine Submodule.iSup_induction _ (motive := fun y => Matrix.toLin' M y = Matrix.toLin' N y)
    hx ?_ ?_ ?_
  · intro ψ y hy
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
    exact h ψ y hy
  · simp
  · intro y z hy hz
    rw [map_add, map_add, hy, hz]

end Weights

/-- A representation of a closed subgroup is a subquotient of a restricted
ambient representation, with one-sided inverses over any coefficient algebra. -/
private theorem exists_subquotient {F : Type} [Field F] (K : Type) [CommRing K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {H : GroupScheme (Spec (CommRingCat.of F))}
    (i : H ⟶ G) (hc : IsClosedSubgroup i) {n : ℕ} (σ : MatrixRepresentation H (Fin n)) :
    ∃ (m r : ℕ) (ρ : MatrixRepresentation G (Fin m)) (τ : MatrixRepresentation H (Fin r))
      (C : Matrix (Fin m) (Fin r) F) (D : Matrix (Fin n) (Fin r) F)
      (L : Matrix (Fin r) (Fin m) K) (R : Matrix (Fin r) (Fin n) K),
      L * C.map (algebraMap F K) = 1 ∧ D.map (algebraMap F K) * R = 1 ∧
      MatrixRepresentation.Intertwines τ (ρ.restrict i) C ∧
      MatrixRepresentation.Intertwines τ σ D := by
  obtain ⟨m, ρ, r, τ, C, D, hC, hCi, hD, hDs⟩ :=
    Chevalley.hasAmbientSubquotients_of_isClosedSubgroup i hc n σ
  obtain ⟨L, R, hL, hR⟩ := exists_inverses (K := K) hCi hDs
  exact ⟨m, r, ρ, τ, C, D, L, R, hL, hR, hC, hD⟩

/-- A monomorphic representation is injective on affine points. -/
private theorem affineMatrix_injective {F : Type} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} {n : ℕ}
    (ρ : MatrixRepresentation G (Fin n)) [Mono ρ.hom.hom] (S : CommAlgCat (CommRingCat.of F)) :
    Function.Injective (ρ.affineMatrix S) := by
  intro x y h
  apply MatrixRepresentation.pointMatrix_injective ρ _
  rw [MatrixRepresentation.pointMatrix_eq_affineMatrix,
    MatrixRepresentation.pointMatrix_eq_affineMatrix, h]

section Main

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

local notation "Ω" => SeparableClosure F

private local instance sepNormed : NontriviallyNormedField Ω :=
  LocalGalois.Separable.sepClosureNormedField F

private local instance sepUltra : IsUltrametricDist Ω := by
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  exact IsUltrametricDist.isUltrametricDist_iff_isNonarchimedean_norm.mpr
    (isNonarchimedean_spectralNorm (K := F) (L := Ω))

private theorem exists_toral_point {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom T.toGrp.X.hom]
    (i : T.toGrp ⟶ G) (hG : IsConnectedReductive G) (hi : IsMaximalTorus i)
    (X : Additive (lieKernel T.toGrp Ω)) (g : G.affinePoints (CommAlgCat.of F Ω))
    (hg : DiagramExpPair G (Lie.targetMapLinear i Ω X) g) :
    ∃ t, affinePointsTarget T.toGrp i (CommAlgCat.of F Ω) t = g ∧ DiagramExpPair T.toGrp X t ∧
      ∃ f : Ω → Ω, f 0 = 1 ∧ ∀ χ,
        HasSum (fun m : ℕ => diagramGeometricDifferential Ω T χ X ^ m / (m.factorial : Ω))
          (f (diagramGeometricDifferential Ω T χ X)) ∧
        ((diagramGeometricValue Ω T t χ).toMul : Ω) =
          f (diagramGeometricDifferential Ω T χ X) := by
  have hc : IsClosedSubgroup i := hi.2.1
  have hT : IsTorus T.toGrp := hi.1
  have hsplit : IsSplitTorus
      (Functor.obj (CommGroupScheme.baseChange (algebraBaseMap F Ω)) T).toGrp :=
    toriAreSplit_of_isSepClosed Ω _ (hT.baseChange (K := Ω))
  have hspan (N : ℕ) (ρ : MatrixRepresentation T.toGrp (Fin N)) :=
    MatrixRepresentation.iSup_characterSpace_eq_top_of_isSplitTorus hsplit
      (ρ.baseChange (algebraBaseMap F Ω))
  let p := residueChar F
  have hgm : ∀ (m : ℕ) (ρ : MatrixRepresentation G (Fin m)),
      HasSum (fun l : ℕ => (l.factorial : Ω)⁻¹ • (ρ.restrict i).kernelDifferential Ω X ^ l)
        (ρ.affineMatrix (CommAlgCat.of F Ω) g : Matrix (Fin m) (Fin m) Ω) ∧
      Tendsto (fun j : ℕ => ((p : Ω) ^ j)⁻¹ •
        ((ρ.affineMatrix (CommAlgCat.of F Ω) g : Matrix (Fin m) (Fin m) Ω) ^ (p ^ j) - 1))
        atTop (𝓝 ((ρ.restrict i).kernelDifferential Ω X)) := by
    intro m ρ
    have hk : (ρ.restrict i).kernelDifferential Ω X =
        ρ.kernelDifferential Ω (Lie.targetMapLinear i Ω X) := by
      rw [MatrixRepresentation.kernelDifferential_apply,
        MatrixRepresentation.tangentMatrix_restrict]
      rfl
    rw [hk]
    exact hg m ρ
  have hseries : ∀ (n : ℕ) (σ : MatrixRepresentation T.toGrp (Fin n)), ∃ S,
      HasSum (fun l : ℕ => (l.factorial : Ω)⁻¹ • σ.kernelDifferential Ω X ^ l) S := by
    intro n σ
    obtain ⟨m, r, ρ, τ, C, D, L, R, hL, hR, hC, hD⟩ := exists_subquotient Ω i hc σ
    exact ⟨_, hasSum_subquotient hL hR (intertwines_tangentMatrix Ω hC X.toMul)
      (intertwines_tangentMatrix Ω hD X.toMul) (hgm m ρ).1⟩
  have hsum : ∀ χ, Summable fun l : ℕ =>
      diagramGeometricDifferential Ω T χ X ^ l / (l.factorial : Ω) := by
    intro χ
    obtain ⟨N, σ, hσ⟩ := MatrixRepresentation.exists_weight_baseChange_of_characterSpan
      (G := T.toGrp) (K := Ω) hspan ((rationalCharacters.equivCharacterLattice _).symm χ)
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hσ
    obtain ⟨S, hS⟩ := hseries N σ
    exact summable_of_mulVec hv0 (series_mulVec hS (differential_action Ω T σ _ hv X))
  let zH := LocalExp.tangentValue
    (T := Functor.obj (CommGroupScheme.baseChange (algebraBaseMap F Ω)) T)
    ((Lie.kernelBaseChangeEquiv F Ω T.toGrp Ω).symm X.toMul)
  have hmul : ∀ χ ψ, sexp (zH (χ + ψ)) = sexp (zH χ) * sexp (zH ψ) := by
    intro χ ψ
    rw [map_add]
    exact sexp_add (hsum χ) (hsum ψ)
  have hone : ∀ χ, sexp (zH χ) * sexp (zH (-χ)) = 1 := by
    intro χ
    rw [← hmul, add_neg_cancel, map_zero, sexp_zero]
  let u : characterLattice (Functor.obj (CommGroupScheme.baseChange (algebraBaseMap F Ω)) T) →
      Ωˣ := fun χ =>
    ⟨sexp (zH χ), sexp (zH (-χ)), hone χ, by rw [mul_comm]; exact hone χ⟩
  let φ : characterLattice (Functor.obj (CommGroupScheme.baseChange (algebraBaseMap F Ω)) T) →+
      Additive Ωˣ :=
    AddMonoidHom.mk' (fun χ => Additive.ofMul (u χ)) fun χ ψ =>
      congrArg Additive.ofMul (Units.ext (hmul χ ψ))
  obtain ⟨s, hs⟩ := EquivariantCharacterValueDescent.exists_characterValue_eq hsplit φ
  have hvalue : ∀ χ, ((Lie.characterValue χ s : Ωˣ) : Ω) = sexp (zH χ) := by
    intro χ
    rw [hs χ]
    rfl
  have : Smooth G.X.hom := hG.smooth
  obtain ⟨n0, ρ0, hρ0⟩ := exists_mono_matrixRepresentation (k := F) (G := G)
  have hpt : affinePointsTarget T.toGrp i (CommAlgCat.of F Ω)
      (Lie.affineBaseChangeEquiv F Ω T.toGrp Ω s) = g := by
    have : Mono ρ0.hom.hom := hρ0
    apply affineMatrix_injective ρ0 (CommAlgCat.of F Ω)
    apply Units.ext
    rw [show affinePointsTarget T.toGrp i (CommAlgCat.of F Ω)
      (Lie.affineBaseChangeEquiv F Ω T.toGrp Ω s) =
        Lie.affineBaseChangeEquiv F Ω T.toGrp Ω s ≫ i.hom.hom from rfl,
      ← MatrixRepresentation.affineMatrix_restrict]
    apply matrix_eq_of_weights Ω T hsplit (ρ0.restrict i)
    intro ψ v hv
    rw [point_action Ω T (ρ0.restrict i) ψ hv s, hvalue,
      mulVec_of_series (hgm n0 ρ0).1 (differential_action Ω T (ρ0.restrict i) ψ hv X)]
    rfl
  have hpair : DiagramExpPair T.toGrp X (Lie.affineBaseChangeEquiv F Ω T.toGrp Ω s) := by
    intro n σ
    obtain ⟨m, r, ρ, τ, C, D, L, R, hL, hR, hC, hD⟩ := exists_subquotient Ω i hc σ
    have hC' := hC (CommAlgCat.of F Ω) (Lie.affineBaseChangeEquiv F Ω T.toGrp Ω s)
    have hD' := hD (CommAlgCat.of F Ω) (Lie.affineBaseChangeEquiv F Ω T.toGrp Ω s)
    have hpt' : Lie.affineBaseChangeEquiv F Ω T.toGrp Ω s ≫ i.hom.hom = g := hpt
    rw [MatrixRepresentation.affineMatrix_restrict, hpt'] at hC'
    exact pair_subquotient hL hR (intertwines_tangentMatrix Ω hC X.toMul)
      (intertwines_tangentMatrix Ω hD X.toMul) hC' hD' p (hgm m ρ)
  refine ⟨Lie.affineBaseChangeEquiv F Ω T.toGrp Ω s, hpt, hpair, sexp, sexp_zero,
    fun χ => ⟨(hsum χ).hasSum, ?_⟩⟩
  have hs' : rationalCoeffEquiv Ω (baseChanged F Ω T.toGrp)
      ((baseChangeCoeffEquiv F Ω T.toGrp).symm (Lie.affineBaseChangeEquiv F Ω T.toGrp Ω s)) =
        s := by
    apply (Lie.affineBaseChangeEquiv F Ω T.toGrp Ω).injective
    rw [affineBaseChangeEquiv_rationalCoeffEquiv]
    exact (baseChangeCoeffEquiv F Ω T.toGrp).apply_symm_apply _
  unfold diagramGeometricValue
  rw [hs']
  exact hvalue χ

end Main

end DiagramToralExp

open DiagramToralExp in
/-- The exponential of a geometric toral vector is a point of the torus, and
its character values are the scalar exponentials of the character
differentials. -/
theorem diagramToralExp : DiagramToralExpStatement := by
  intro F _ _ _ _ _ G _ T _ i hG hi K A X g hg
  exact exists_toral_point i hG hi X g hg

end Langlands.Endoscopy.Weighted
