import Langlands.Stabilization.Local.WeightedCharacters.QuasiAutomorphic
import Langlands.Stabilization.Local.WeightedCharacters.AdjointLFactorProof

/-! # Continuation by induction on quasi-automorphy -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Langlands.Stabilization.Local.WeightedCharacters

open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter Langlands.LocalFactor
open scoped Matrix.Norms.Operator
open Module.End

universe u v w t r

variable {F : Type} [Field F] [NumberField F] {W : Type u} [Group W]
  {V : Finset (Langlands.Global.FinitePlace F)} {Fr : Outside V → W}
  {R : TwistedMatrixLGroup W} {n m : ℕ}

private lemma ad_comp (g h : ComplexGL n) (X : Mat n) :
    matrixAd (g * h) X = matrixAd g (matrixAd h X) := by
  change (g * h).val * (X * ((g * h)⁻¹).val) = g.val * (h.val * (X * (h⁻¹).val) * (g⁻¹).val)
  simp only [mul_inv_rev, Units.val_mul, mul_assoc]

private lemma ad_id (X : Mat n) : matrixAd 1 X = X := by
  change (1 : ComplexGL n).val * (X * ((1 : ComplexGL n)⁻¹).val) = X
  simp

private lemma stable (A : AdjointTest R) (a : ComplexGL R.n × W) (ha : a ∈ R.group)
    (X : Mat R.n) (hX : X ∈ A.space) : matrixAd a.1 X ∈ A.space := by
  refine ⟨?_, (Submodule.mem_iInf _).mpr fun z => mem_eigenspace_iff.mpr ?_⟩
  · obtain ⟨c, hc, hc0, dc⟩ := hX.1
    refine ⟨fun s => a.1 * c s * a.1⁻¹,
      fun s => (Subgroup.mem_normalizer_iff.mp (A.normal a ha) _).mp (hc s), by simp [hc0], ?_⟩
    have h := (dc.const_mul a.1.val).mul_const (a.1⁻¹).val
    rw [mul_assoc] at h
    exact h
  · have hc : MonoidHom.inl _ W z.val ∈ Subgroup.centralizer (R.group : Set _) := z.property.1.2
    have he : a.1 * z.val = z.val * a.1 := congrArg Prod.fst (Subgroup.mem_centralizer_iff.mp hc _ ha)
    have hv := mem_eigenspace_iff.mp (((Submodule.mem_iInf _).mp hX.2) z)
    rw [← ad_comp, ← he, ad_comp, hv, map_smul]

private def dualActionOnWeight (A : AdjointTest R) (g : ComplexGL R.n) (hg : g ∈ R.dual) :
    A.space ≃ₗ[ℂ] A.space where
  toFun := (matrixAd g).restrict (stable A (g, 1) hg)
  invFun := (matrixAd g⁻¹).restrict (stable A (g⁻¹, 1) (R.dual.inv_mem hg))
  left_inv X := by
    apply Subtype.ext
    change matrixAd g⁻¹ (matrixAd g X.val) = X.val
    rw [← ad_comp, inv_mul_cancel, ad_id]
  right_inv X := by
    apply Subtype.ext
    change matrixAd g (matrixAd g⁻¹ X.val) = X.val
    rw [← ad_comp, mul_inv_cancel, ad_id]
  map_add' := map_add _
  map_smul' := map_smul _

private lemma euler_equiv {U : Submodule ℂ (Mat n)} {U' : Submodule ℂ (Mat m)}
    {ι : Type} {g : ι → ComplexGL n} {g' : ι → ComplexGL m}
    (h : ∀ i, ∀ X ∈ U, matrixAd (g i) X ∈ U) (h' : ∀ i, ∀ X ∈ U', matrixAd (g' i) X ∈ U')
    (i : ι) (e : U ≃ₗ[ℂ] U')
    (he : ∀ X : U, (e ((matrixAd (g i)).restrict (h i) X)).val = matrixAd (g' i) (e X).val) :
    adjointEuler U g h i = adjointEuler U' g' h' i := by
  have eq : e.conj ((matrixAd (g i)).restrict (h i)) = (matrixAd (g' i)).restrict (h' i) := by
    apply LinearMap.ext
    intro Y
    obtain ⟨X, rfl⟩ := e.surjective Y
    rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]
    exact Subtype.ext (he X)
  unfold adjointEuler
  rw [← eq, eulerPolynomial_conj]

private lemma dualAction_val (A : AdjointTest R) (g : ComplexGL R.n) (hg : g ∈ R.dual)
    (X : A.space) : (dualActionOnWeight A g hg X).val = matrixAd g X.val := rfl

private lemma conjugacy_action (A : AdjointTest R) (x y g : ComplexGL R.n)
    (hg : g ∈ R.dual) (he : y = g * x * g⁻¹)
    (h : ∀ X ∈ A.space, matrixAd x X ∈ A.space) (X : A.space) :
    (dualActionOnWeight A g hg ((matrixAd x).restrict h X)).val =
      matrixAd y (dualActionOnWeight A g hg X).val := by
  rw [dualAction_val, dualAction_val, LinearMap.restrict_apply]
  rw [← ad_comp, ← ad_comp, he, inv_mul_cancel_right]

private lemma change_rep {x y : FrobeniusFamily Fr R} (same : x.Conjugate y)
    (A : AdjointTest R) (hx : A.HasL x) : A.HasL y := by
  obtain ⟨h, L, hL⟩ := hx
  have k : ∀ i, ∀ X ∈ A.space, matrixAd (y.matrix i) X ∈ A.space :=
    fun i => stable A (y.matrix i, Fr i) (y.mem i)
  have eq : adjointEuler A.space x.matrix h = adjointEuler A.space y.matrix k := by
    funext i
    obtain ⟨g, hg, he⟩ := same i
    exact euler_equiv (g := x.matrix) (g' := y.matrix) h k i (dualActionOnWeight A g hg)
      (conjugacy_action A _ _ g hg he (h i))
  rw [eq] at hL
  exact ⟨k, L, hL⟩

variable [TopologicalSpace W]

private lemma transfer_piece {M N : SphericalModel.{u,v,w,t} Fr}
    {T : SphericalTransfer M N} {x : FrobeniusFamily Fr M.R} {y : FrobeniusFamily Fr N.R}
    (hxy : T.Matches x y) {U : Submodule ℂ (Mat M.R.n)} {B : AdjointTest N.R}
    (idU : T.Identifies U B) (hy : B.HasL y)
    (k : ∀ i, ∀ X ∈ U, matrixAd (x.matrix i) X ∈ U) :
    ∃ L, HasPartialL (fun i : Outside V => Ideal.absNorm i.val.asIdeal) (adjointEuler U x.matrix k) L := by
  obtain ⟨e, he⟩ := idU
  obtain ⟨h, L, hL⟩ := hy
  have eq : adjointEuler U x.matrix k = adjointEuler B.space y.matrix h := by
    funext i
    obtain ⟨hi, hval⟩ := hxy i
    apply euler_equiv k h i e
    intro X
    rw [← hval]
    exact he ⟨(x.matrix i, Fr i), hi⟩ X _ rfl
  rw [eq]
  exact ⟨L, hL⟩

private lemma transfer_step {M N : SphericalModel.{u,v,w,t} Fr}
    {T : SphericalTransfer M N} {x : FrobeniusFamily Fr M.R} {y : FrobeniusFamily Fr N.R}
    (hxy : T.Matches x y) (A : AdjointTest M.R)
    (hc : ∀ w, T.E.cocycle w ∈ Subgroup.centralizer (A.G : Set _))
    (hU : ∀ z, A.centralizer T.E.s z ≠ ⊥ →
      ∃ B, T.Identifies (A.centralizer T.E.s z) B ∧ B.HasL y) : A.HasL x := by
  classical
  let Q := twistFixed M.R ⧸ A.α.ker
  let P : Q → Submodule ℂ (Mat M.R.n) := adjointPiece A.G (twistFixed M.R) A.α T.E.s
  let qv := fun i : Outside V => Ideal.absNorm i.val.asIdeal
  have hmem : ∀ i, (x.matrix i, Fr i) ∈ T.E.group := fun i => (hxy i).choose
  obtain ⟨h, k, S, hS, _, factor⟩ := adjointLFactorization T.E A.G A.inc A.twist A.α A.onto
    qv (fun i => NumberField.HeightOneSpectrum.one_lt_absNorm i.val)
    (fun i => (x.matrix i, Fr i)) hmem (fun i => A.normal _ (x.mem i)) (fun i => hc (Fr i))
  have heq : ∀ z : twistFixed M.R, P (QuotientGroup.mk z) = A.centralizer T.E.s z :=
    (adjointWeightDecomposition T.E A.G A.inc A.twist A.α A.onto).1
  have aux : ∀ q : Q, q ∈ S → ∃ L, HasPartialL qv (adjointEuler (P q) x.matrix (k q)) L := by
    intro q hq
    obtain ⟨z, hz⟩ := QuotientGroup.mk_surjective q
    have ep : P q = A.centralizer T.E.s z := hz ▸ heq z
    have hn : P q ≠ ⊥ := (hS q).mp hq
    obtain ⟨B, e, hB⟩ := hU z (ep ▸ hn)
    have idP : T.Identifies (P q) B := ep.symm ▸ e
    exact transfer_piece hxy idP hB (k q)
  choose! L hL using aux
  exact ⟨h, ∏ q ∈ S, L q, (factor L hL).1⟩

/-- Continuation of the partial adjoint L-functions on the inductive closure
of the twisted discrete characters. -/
theorem quasiAutomorphicContinuation : QuasiAutomorphicContinuationStatement.{u,v,w,t,r} := by
  intro F _ _ W _ _ V Fr J S D hD hbase i x hx
  induction hx with
  | automorphic occurs => exact hbase _ _ occurs
  | representative same _ ih =>
    intro A hA
    exact change_rep same A (ih A hA)
  | transfer T rel unr hxy _ ih =>
    intro A hA
    obtain ⟨hc, hs⟩ := hD _ _ T rel unr A hA
    apply transfer_step hxy A hc
    intro z hz
    obtain ⟨B, hB, e⟩ := hs z hz
    exact ⟨B, e, ih B hB⟩

end Langlands.Stabilization.Local.WeightedCharacters
