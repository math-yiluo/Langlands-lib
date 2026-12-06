import Langlands.Shimura.PEL.HarrisKottwitzCompactCentralizerHaar
import Langlands.Shimura.PEL.HarrisKottwitzConjugationGeometry
import Langlands.Shimura.PEL.HarrisKottwitzTraceDensityTransport
import Langlands.Shimura.PEL.HarrisRegularPseudoCoefficientModelReduction
import Langlands.Shimura.Unitary.SignatureEllipticEigenbasis
import Langlands.Shimura.Unitary.SignatureSimilitudeDeformation

/-! # Centralizers in regular elliptic Harris eigenframes -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure Topology
open scoped Classical TensorProduct Matrix Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "I" => (E →+* ℝ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "M" => (I → Mat)
local notation "Dg" => Matrix.diagonal
local notation "rH" => (fun τ : I => if τ = C.distinguished then n - 1 else n)
local notation "rK" => (fun _ : I => n)
local notation "adjointFor" =>
  (fun r : I → ℕ => AlgebraInvolution.pi fun τ : I => signatureAdjoint n (r τ))

private theorem eigenvalues_injective {g : Mat} {U : Matˣ} {d : Fin n → ℂ}
    (hU : g * U.val = U.val * Dg d) (hg : g.charpoly.roots.Nodup) :
    Function.Injective d := by
  rw [charpoly_roots_eq_of_mul_eq_diagonal g U d hU] at hg
  intro i j hij
  exact Multiset.inj_on_of_nodup_map hg i (by simp) j (by simp) hij

private theorem commutant_eq_conjDiagonal (U : Matˣ) {d : Fin n → ℂ}
    (hd : Function.Injective d) {X : Mat} :
    Commute X (U.val * Dg d * U⁻¹.val) ↔ ∃ z, X = U.val * Dg z * U⁻¹.val := by
  constructor
  · intro h
    let Y : Mat := U⁻¹.val * X * U.val
    have hY := (commute_conj_diagonal_iff U X d).mp h.eq
    use fun i => Y i i
    have hdiag : Y = Dg (fun i => Y i i) := by
      ext i j
      by_cases hij : i = j
      · subst j
        exact (Matrix.diagonal_apply_eq _ _).symm
      · rw [Matrix.diagonal_apply_ne _ hij]
        exact hY i j (fun h => hij (hd h))
    calc
      X = U.val * Y * U⁻¹.val := by simp [Y, mul_assoc]
      _ = _ := congrArg (fun Z => U.val * Z * U⁻¹.val) hdiag
  · rintro ⟨z, rfl⟩
    change (U.val * Dg z * U⁻¹.val) * (U.val * Dg d * U⁻¹.val) =
      (U.val * Dg d * U⁻¹.val) * (U.val * Dg z * U⁻¹.val)
    rw [conj_diagonal_mul_conj_diagonal, conj_diagonal_mul_conj_diagonal, mul_comm z d]

private theorem normSq_eq_of_conjDiagonal_mul_adjoint (r : ℕ) (U : Matˣ)
    (b : Fin n → Bool)
    (hU : U.valᴴ * signatureMatrix n r * U.val = Dg (fun i => if b i then 1 else -1))
    (z : Fin n → ℂ) (c : ℝ)
    (hz : (U.val * Dg z * U⁻¹.val) *
      signatureAdjoint n r (U.val * Dg z * U⁻¹.val) = algebraMap ℝ Mat c) (i : Fin n) :
    Complex.normSq (z i) = c := by
  rw [signatureAdjoint_conj_diagonal r U b hU, conj_diagonal_mul_conj_diagonal] at hz
  have hc : U.val * algebraMap ℝ Mat c * U⁻¹.val = algebraMap ℝ Mat c := by
    rw [← Algebra.commutes, mul_assoc, Units.mul_inv, mul_one]
  rw [← hc] at hz
  have h : Dg (z * star z) = algebraMap ℝ Mat c := by
    apply (conj_units_inj U⁻¹).mp
    simpa only [inv_inv] using hz
  have hi := congrArg (fun X : Mat => X i i) h
  simp only [Matrix.diagonal_apply_eq, Pi.mul_apply, Pi.star_apply, Complex.star_def,
    Complex.mul_conj, Matrix.algebraMap_matrix_apply, ↓reduceIte] at hi
  exact Complex.ofReal_injective hi

/-- In a signature-orthonormal eigenframe of a regular semisimple point, every
element of its Harris slice centralizer is diagonal with entries of norm one. -/
theorem sliceCentralizer_eq_conjDiagonal {γ : G}
    (U : I → Matˣ) (d : I → Fin n → ℂ) (b : I → Fin n → Bool)
    (hγ : IsRegularSemisimple D C γ)
    (hU : ∀ τ, pointMatrices D C γ τ * (U τ).val = (U τ).val * Dg (d τ))
    (hJ : ∀ τ, (U τ).valᴴ * signatureMatrix n (rH τ) * (U τ).val =
      Dg (fun i => if b τ i then 1 else -1))
    (g : sliceCentralizer D γ) :
    multiplier σ g.val.val = 1 ∧ ∃ z : I → Fin n → ℂ,
      (∀ τ i, Complex.normSq (z τ i) = 1) ∧
      ∀ τ, pointMatrices D C g.val.val τ = (U τ).val * Dg (z τ) * (U τ)⁻¹.val := by
  have hg := (commute_pointMatrices_iff D C).mpr
    ((mem_sliceCentralizer_iff_commute D).mp g.property)
  have hmat (τ : I) : pointMatrices D C γ τ = (U τ).val * Dg (d τ) * (U τ)⁻¹.val := by
    rw [← hU τ, mul_assoc, Units.mul_inv, mul_one]
  have hcomm (τ : I) : Commute (pointMatrices D C g.val.val τ)
      ((U τ).val * Dg (d τ) * (U τ)⁻¹.val) := by
    rw [← hmat]
    exact congrFun hg.eq τ
  choose z hz using fun τ =>
    (commutant_eq_conjDiagonal (U τ) (eigenvalues_injective (hU τ) (hγ τ))).mp (hcomm τ)
  have hzν (τ : I) (i : Fin n) : Complex.normSq (z τ i) = (multiplier σ g.val.val : ℝ) := by
    have hsim := congrFun (pointMatrices_similitude D C g.val.val) τ
    change pointMatrices D C g.val.val τ *
      signatureAdjoint n (rH τ) (pointMatrices D C g.val.val τ) =
      algebraMap ℝ Mat (multiplier σ g.val.val : ℝ) at hsim
    rw [hz τ] at hsim
    exact normSq_eq_of_conjDiagonal_mul_adjoint (rH τ) (U τ) (b τ) (hJ τ) _ _ hsim i
  have hgSq : (multiplier σ g.val.val) ^ 2 = 1 := g.val.property
  have hνSq : (multiplier σ g.val.val : ℝ) ^ 2 = 1 := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg (fun x : ℝˣ => (x : ℝ)) hgSq
  have hν : (multiplier σ g.val.val : ℝ) = 1 := by
    let i : Fin n := ⟨0, Nat.zero_lt_of_lt D.rank_gt_one⟩
    have hn := Complex.normSq_nonneg (z C.distinguished i)
    rw [hzν] at hn
    rcases sq_eq_one_iff.mp hνSq with h | h
    · exact h
    · linarith
  exact ⟨Units.ext hν, z, fun τ i => (hzν τ i).trans hν, hz⟩

private theorem isSemisimple_of_nodup_charpoly_roots {x : Mat}
    (hx : x.charpoly.roots.Nodup) : Module.End.IsSemisimple x.toLin' := by
  have hsep := (Polynomial.nodup_roots_iff_of_splits (Matrix.charpoly_monic x).ne_zero
    (IsAlgClosed.splits x.charpoly)).mp hx
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsep.squarefree
  rw [← Matrix.charpoly_toLin', LinearMap.aeval_self_charpoly]

private theorem nodup_charpoly_roots_smul {x : Mat} {t : ℝ} (ht : t ≠ 0)
    (hx : x.charpoly.roots.Nodup) : (t • x).charpoly.roots.Nodup := by
  obtain ⟨U, d, hU⟩ := exists_unit_mul_eq_diagonal_of_isSemisimple x
    (isSemisimple_of_nodup_charpoly_roots hx)
  have htU : (t • x) * U.val = U.val * Dg (t • d) := by
    rw [Matrix.smul_mul, hU, Matrix.diagonal_smul, Matrix.mul_smul]
  rw [charpoly_roots_eq_of_mul_eq_diagonal (t • x) U (t • d) htU]
  refine (Finset.nodup _).map ?_
  intro i j hij
  exact eigenvalues_injective hU hx (smul_right_injective ℂ ht hij)

private structure RegularEllipticEigenframe (r : I → ℕ) (g : M) where
  units : I → Matˣ
  eigenvalues : I → Fin n → ℂ
  signs : I → Fin n → Bool
  intertwines : ∀ τ, g τ * (units τ).val = (units τ).val * Dg (eigenvalues τ)
  injective_eigenvalues : ∀ τ, Function.Injective (eigenvalues τ)
  gram : ∀ τ, (units τ).valᴴ * signatureMatrix n (r τ) * (units τ).val =
    Dg (fun i => if signs τ i then 1 else -1)

private def regularEllipticEigenframe (r : I → ℕ) (g : M) (c : ℝ) (hc : c ≠ 0)
    (hunit : g * adjointFor r g = algebraMap ℝ M c)
    (hregular : ∀ τ, (g τ).charpoly.roots.Nodup)
    (hell : ∀ τ z, z ∈ (g τ).charpoly.roots → Complex.normSq z = c) :
    RegularEllipticEigenframe r g := by
  choose U d b hU _ hJ using fun τ =>
    exists_signature_orthonormal_eigenbasis (r τ) (g τ) c hc (congrFun hunit τ)
      (isSemisimple_of_nodup_charpoly_roots (hregular τ)) (hell τ)
  exact ⟨U, d, b, hU, fun τ => eigenvalues_injective (hU τ) (hregular τ), hJ⟩

private def conjugateDiagonal (U : I → Matˣ) (z : I → Fin n → ℂ) : M :=
  fun τ => (U τ).val * Dg (z τ) * (U τ)⁻¹.val

omit [NumberField E] [NumberField.IsTotallyReal E] in
private theorem conjugateDiagonal_injective (U : I → Matˣ) :
    Function.Injective (conjugateDiagonal U) := by
  intro z w h
  funext τ
  apply Matrix.diagonal_injective
  apply (conj_units_inj (U τ)⁻¹).mp
  simpa only [inv_inv, conjugateDiagonal] using congrFun h τ

omit [NumberField E] [NumberField.IsTotallyReal E] in
private theorem adjoint_conjugateDiagonal {r : I → ℕ} {g : M}
    (P : RegularEllipticEigenframe r g) (z : I → Fin n → ℂ) :
    adjointFor r (conjugateDiagonal P.units z) = conjugateDiagonal P.units (star z) :=
  funext fun τ => signatureAdjoint_conj_diagonal (r τ) (P.units τ) (P.signs τ) (P.gram τ) (z τ)

omit [NumberField E] [NumberField.IsTotallyReal E] in
private theorem unitary_conjugateDiagonal_iff {r : I → ℕ} {g : M}
    (P : RegularEllipticEigenframe r g) (z : I → Fin n → ℂ) :
    conjugateDiagonal P.units z * adjointFor r (conjugateDiagonal P.units z) = 1 ↔
      ∀ τ i, Complex.normSq (z τ i) = 1 := by
  constructor
  · intro h τ i
    have hτ := congrFun h τ
    change (P.units τ).val * Dg (z τ) * (P.units τ)⁻¹.val *
      signatureAdjoint n (r τ) ((P.units τ).val * Dg (z τ) * (P.units τ)⁻¹.val) = 1 at hτ
    apply normSq_eq_of_conjDiagonal_mul_adjoint (r τ) (P.units τ) (P.signs τ) (P.gram τ)
    simpa only [map_one] using hτ
  · intro h
    rw [adjoint_conjugateDiagonal P]
    funext τ
    change ((P.units τ).val * Dg (z τ) * (P.units τ)⁻¹.val) *
      ((P.units τ).val * Dg (star (z τ)) * (P.units τ)⁻¹.val) = 1
    rw [conj_diagonal_mul_conj_diagonal]
    have hz : z τ * star (z τ) = 1 := by
      funext i
      simp [Complex.mul_conj, h τ i]
    rw [hz]
    change (P.units τ).val * Dg (fun _ : Fin n => (1 : ℂ)) * (P.units τ)⁻¹.val = 1
    rw [Matrix.diagonal_one, mul_one, Units.mul_inv]

omit [NumberField E] [NumberField.IsTotallyReal E] in
private theorem commute_iff_eq_conjugateDiagonal {r : I → ℕ} {g X : M}
    (P : RegularEllipticEigenframe r g) :
    Commute X g ↔ ∃ z, X = conjugateDiagonal P.units z := by
  have hg (τ : I) : g τ = conjugateDiagonal P.units P.eigenvalues τ := by
    unfold conjugateDiagonal
    rw [← P.intertwines τ, mul_assoc, Units.mul_inv, mul_one]
  have he (τ : I) : Commute (X τ) (g τ) ↔
      ∃ z, X τ = (P.units τ).val * Dg z * (P.units τ)⁻¹.val := by
    rw [hg]
    exact commutant_eq_conjDiagonal (P.units τ) (P.injective_eigenvalues τ)
  constructor
  · intro h
    choose z hz using fun τ => (he τ).mp (congrFun h.eq τ)
    exact ⟨z, funext hz⟩
  · rintro ⟨z, hz⟩
    exact funext fun τ => ((he τ).mpr ⟨z τ, congrFun hz τ⟩).eq

omit [NumberField E] [NumberField.IsTotallyReal E] in
private theorem mem_skewCommutant_iff_conjugateDiagonal {r : I → ℕ} {g X : M}
    (P : RegularEllipticEigenframe r g) :
    X ∈ skewCommutant (adjointFor r) g ↔
      ∃ z, star z = -z ∧ X = conjugateDiagonal P.units z := by
  have hneg (z : I → Fin n → ℂ) :
      conjugateDiagonal P.units (-z) = -conjugateDiagonal P.units z := by
    funext τ
    change (P.units τ).val * Dg (-(z τ)) * (P.units τ)⁻¹.val =
      -((P.units τ).val * Dg (z τ) * (P.units τ)⁻¹.val)
    have he := Matrix.diagonal_neg (z τ)
    change -Dg (z τ) = Dg (-(z τ)) at he
    rw [← he, mul_neg, neg_mul]
  change (adjointFor r X = -X ∧ Commute X g) ↔ _
  rw [commute_iff_eq_conjugateDiagonal P]
  constructor
  · rintro ⟨h, z, rfl⟩
    rw [adjoint_conjugateDiagonal P, ← hneg] at h
    exact ⟨z, conjugateDiagonal_injective P.units h, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨?_, z, rfl⟩
    rw [adjoint_conjugateDiagonal P, hz, hneg]

private def frameChangeUnit (U V : I → Matˣ) : Mˣ :=
  MulEquiv.piUnits.symm fun τ => U τ * (V τ)⁻¹

omit [NumberField E] [NumberField.IsTotallyReal E] in
private theorem changeConjugateDiagonal (U V : I → Matˣ) (z : I → Fin n → ℂ) :
    unitsConjAlgEquiv (frameChangeUnit U V) (conjugateDiagonal U z) =
      conjugateDiagonal V z := by
  funext τ
  change (((U τ * (V τ)⁻¹)⁻¹ : Matˣ) : Mat) *
    ((U τ).val * Dg (z τ) * (U τ)⁻¹.val) * ((U τ * (V τ)⁻¹ : Matˣ) : Mat) =
    (V τ).val * Dg (z τ) * (V τ)⁻¹.val
  simp [mul_inv_rev, mul_assoc]

omit [NumberField E] [NumberField.IsTotallyReal E] in
private theorem map_skewCommutant_frameChange {r r' : I → ℕ} {g g' : M}
    (P : RegularEllipticEigenframe r g) (Q : RegularEllipticEigenframe r' g') :
    (skewCommutant (adjointFor r) g).map
      (unitsConjAlgEquiv (frameChangeUnit P.units Q.units)).toLinearMap =
      skewCommutant (adjointFor r') g' := by
  ext X
  rw [Submodule.mem_map, mem_skewCommutant_iff_conjugateDiagonal Q]
  constructor
  · rintro ⟨Y, hY, rfl⟩
    obtain ⟨z, hz, rfl⟩ := (mem_skewCommutant_iff_conjugateDiagonal P).mp hY
    exact ⟨z, hz, changeConjugateDiagonal P.units Q.units z⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨conjugateDiagonal P.units z,
      (mem_skewCommutant_iff_conjugateDiagonal P).mpr ⟨z, hz, rfl⟩,
      changeConjugateDiagonal P.units Q.units z⟩

omit [NumberField E] [NumberField.IsTotallyReal E] in
private theorem definiteCentralizer_preimage (δ : CompactUnitaryPoints E n) (w : Mˣ)
    (hunit : w.val * adjointFor rK w.val = 1)
    (hcomm : Commute w.val (definitePointUnit δ).val) :
    ∃ x : compactCentralizer δ, definitePointUnit x.val = w := by
  let x : CompactUnitaryPoints E n := fun τ =>
    ⟨MulEquiv.piUnits w τ, ((signatureAdjoint n n).mem_unitary_iff _).mpr (congrFun hunit τ)⟩
  have hx : definitePointUnit x = w := MulEquiv.piUnits.symm_apply_apply w
  have hxδ : x ∈ compactCentralizer δ := by
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    apply (show Function.Injective (definitePointUnit (E := E) (n := n)) from fun v v' h =>
      funext fun τ => Subtype.ext (congrFun (MulEquiv.piUnits.symm.injective h) τ))
    rw [map_mul, map_mul, hx]
    exact Units.ext hcomm.eq
  exact ⟨⟨x, hxδ⟩, hx⟩

private theorem exists_regularCentralizer_equiv [Module.Finite ℚ A] (γ : G)
    (hγ : IsRegularSemisimple D C γ) (δ : CompactUnitaryPoints E n)
    (P : RegularEllipticEigenframe rH (pointMatrices D C γ))
    (Q : RegularEllipticEigenframe rK (definitePointUnit δ).val) :
    ∃ φ : sliceCentralizer D γ ≃ₜ* compactCentralizer δ, ∀ x,
      (definitePointUnit (φ x).val).val =
        unitsConjAlgEquiv (frameChangeUnit P.units Q.units) (pointMatrices D C x.val.val) := by
  let u := frameChangeUnit P.units Q.units
  let e := unitsConjAlgEquiv u
  let v : (M × ℝ)ˣ := MulEquiv.prodUnits.symm (u, 1)
  let ι := normOneSubgroupMatrixEquiv D C (sliceCentralizer D γ) (isClosed_sliceCentralizer D γ)
  let J := (normOneSubgroupMatrixUnit D C (sliceCentralizer D γ)).range
  let f : compactCentralizer δ →* (M × ℝ)ˣ :=
    (MulAut.conj v).toMonoidHom.comp (MulEquiv.prodUnits.symm.toMonoidHom.comp
      ((definitePointUnit.comp (compactCentralizer δ).subtype).prod 1))
  have hf (x : compactCentralizer δ) :
      (f x).val = (e.symm (definitePointUnit x.val).val, (1 : ℝ)) := by
    apply Prod.ext
    · rfl
    · change (1 : ℝ) * 1 * (((1 : ℝˣ)⁻¹ : ℝˣ) : ℝ) = 1
      simp
  have hfmem (x : compactCentralizer δ) : f x ∈ J := by
    apply (mem_sliceCentralizerMatrixRange_iff D C γ _).mpr
    rw [hf]
    have hcomm : Commute x.val δ := Subgroup.mem_centralizer_singleton_iff.mp x.property
    have hcomm' : Commute (definitePointUnit x.val).val (definitePointUnit δ).val :=
      show _ = _ from congrArg Units.val (hcomm.map definitePointUnit).eq
    obtain ⟨z, hz⟩ := (commute_iff_eq_conjugateDiagonal Q).mp hcomm'
    have hunit : conjugateDiagonal Q.units z * adjointFor rK (conjugateDiagonal Q.units z) = 1 := by
      rw [← hz]
      exact funext fun τ =>
        ((signatureAdjoint n n).mem_unitary_iff _).mp (x.val τ).property
    have he : e.symm (definitePointUnit x.val).val = conjugateDiagonal P.units z := by
      apply e.injective
      rw [e.apply_symm_apply, hz]
      exact (changeConjugateDiagonal P.units Q.units z).symm
    simp only [he, one_pow, map_one, true_and]
    exact ⟨(unitary_conjugateDiagonal_iff P z).mpr ((unitary_conjugateDiagonal_iff Q z).mp hunit),
      (commute_iff_eq_conjugateDiagonal P).mpr ⟨z, rfl⟩⟩
  let fJ := f.codRestrict J hfmem
  have hbij : Function.Bijective fJ := by
    constructor
    · intro x y he
      have h := (MulAut.conj v).injective (congrArg Subtype.val he)
      have hw : definitePointUnit x.val = definitePointUnit y.val :=
        congrArg Prod.fst (MulEquiv.prodUnits.symm.injective h)
      apply Subtype.ext
      funext τ
      exact Subtype.ext (congrFun (MulEquiv.piUnits.symm.injective hw) τ)
    · intro y
      let a := ι.symm y
      obtain ⟨hmul, z, hnorm, hmat⟩ :=
        sliceCentralizer_eq_conjDiagonal D C P.units P.eigenvalues P.signs hγ
          P.intertwines P.gram a
      let w := Units.map e.toMonoidHom (MulEquiv.prodUnits y.val).1
      have hy : y.val.val = (pointMatrices D C a.val.val, (1 : ℝ)) := by
        have h := congrArg Subtype.val (ι.apply_symm_apply y)
        change normOneSubgroupMatrixUnit D C (sliceCentralizer D γ) a = y.val at h
        rw [← h]
        exact Prod.ext rfl (by change (multiplier σ a.val.val : ℝ) = 1; rw [hmul, Units.val_one])
      have hw : w.val = conjugateDiagonal Q.units z := by
        change e y.val.val.1 = _
        rw [hy, show pointMatrices D C a.val.val = conjugateDiagonal P.units z from funext hmat]
        exact changeConjugateDiagonal P.units Q.units z
      obtain ⟨x, hx⟩ := definiteCentralizer_preimage δ w
        (by rw [hw]; exact (unitary_conjugateDiagonal_iff Q z).mpr hnorm)
        (by rw [hw]; exact (commute_iff_eq_conjugateDiagonal Q).mpr ⟨z, rfl⟩)
      refine ⟨x, Subtype.ext (Units.ext ?_)⟩
      change (f x).val = y.val.val
      rw [hf, hx, show w.val = e y.val.val.1 from rfl, e.symm_apply_apply, hy]
  have hcompact : Continuous (fun x : compactCentralizer δ => definitePointUnit x.val) :=
    ContinuousMulEquiv.piUnits.symm.continuous.comp
      (continuous_pi fun τ => continuous_subtype_val.comp
        ((continuous_apply τ).comp continuous_subtype_val))
  have hpair : Continuous (fun x : compactCentralizer δ =>
      MulEquiv.prodUnits.symm (definitePointUnit x.val, (1 : ℝˣ))) :=
    (Homeomorph.prodUnits : (M × ℝ)ˣ ≃ₜ Mˣ × ℝˣ).symm.continuous.comp
      (hcompact.prodMk continuous_const)
  have hfun : Continuous f := (continuous_const.mul hpair).mul continuous_const
  let φ₀ := (MulEquiv.ofBijective fJ hbij).trans ι.toMulEquiv.symm
  have hφ : Continuous φ₀ := ι.symm.continuous.comp (hfun.subtype_mk _)
  let : CompactSpace (compactCentralizer δ) := compactSpace_compactCentralizer δ
  let : T2Space G := AlgebraInvolution.points_t2Space σ ℝ
  let φ : compactCentralizer δ ≃ₜ* sliceCentralizer D γ :=
    ⟨φ₀, hφ, hφ.continuous_symm_of_equiv_compact_to_t2⟩
  refine ⟨φ.symm, fun x => ?_⟩
  have h : (f (φ.symm x)).val = (normOneSubgroupMatrixUnit D C (sliceCentralizer D γ) x).val := by
    have he (y : compactCentralizer δ) : ι (φ y) = fJ y := ι.apply_symm_apply (fJ y)
    exact congrArg (fun y : J => (y.val : (M × ℝ)ˣ).val)
      ((he (φ.symm x)).symm.trans (congrArg ι (φ.apply_symm_apply x)))
  rw [hf] at h
  exact (e.eq_symm_apply.mp (congrArg Prod.fst h).symm).symm

/-- The real and definite centralizers of a regular elliptic stable class have
equal Haar mass at the common trace-density scale. -/
theorem harrisRegularEllipticCentralizerVolumeByEigenframes :
    HarrisRegularEllipticCentralizerVolumeStatement D C := by
  let : Module.Finite ℚ A := D.finite_rat
  intro μ _ γ hγ e S i
  let γ' := S.representatives i
  let O := S.orbital i
  let K := S.compactForm e
  have hγ' : IsRegularSemisimple D C γ' := fun τ => by
    rw [← charpoly_eq_of_isStablyConjugate D C (S.inStableClass i) τ]
    exact hγ τ
  have he' : IsElliptic D C γ' :=
    (isElliptic_iff_of_isStablyConjugate D C (S.inStableClass i)).mp e
  let P := regularEllipticEigenframe rH (pointMatrices D C γ') (multiplier σ γ' : ℝ)
    (multiplier σ γ').ne_zero (pointMatrices_similitude D C γ') hγ' he'
  have hspec (τ : I) : ((definitePointUnit K.point).val τ).charpoly =
      (pointMatrices D C (normalized σ γ).val τ).charpoly := K.spectrum τ
  have hK (τ : I) : ((definitePointUnit K.point).val τ).charpoly.roots.Nodup := by
    rw [hspec, pointMatrices_normalized]
    exact nodup_charpoly_roots_smul (inv_ne_zero (scale σ γ).ne_zero) (hγ τ)
  have hKunit : (definitePointUnit K.point).val * adjointFor rK (definitePointUnit K.point).val =
      algebraMap ℝ M 1 := by
    rw [map_one]
    exact funext fun τ =>
      ((signatureAdjoint n n).mem_unitary_iff _).mp (K.point τ).property
  have hKroot (τ : I) (z : ℂ) (hz : z ∈ ((definitePointUnit K.point).val τ).charpoly.roots) :
      Complex.normSq z = 1 := by
    rw [hspec] at hz
    exact normSq_root_normalized_of_isElliptic D C e hz
  let Q := regularEllipticEigenframe rK (definitePointUnit K.point).val 1 one_ne_zero
    hKunit hK hKroot
  obtain ⟨φ, hφ⟩ := exists_regularCentralizer_equiv D C γ' hγ' K.point P Q
  let u := frameChangeUnit P.units Q.units
  let F := unitsConjAlgEquiv u
  let : BorelSpace (compactCentralizer K.point) := ⟨rfl⟩
  let : CompactSpace (compactCentralizer K.point) := compactSpace_compactCentralizer K.point
  let : SecondCountableTopology Mat := inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℂ))
  let : SecondCountableTopology Matᵐᵒᵖ :=
    (MulOpposite.opHomeomorph : Mat ≃ₜ Matᵐᵒᵖ).symm.secondCountableTopology
  let : SecondCountableTopology Matˣ := Units.isEmbedding_embedProduct.secondCountableTopology
  let : SecondCountableTopology (signatureUnitary n n) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  let : SecondCountableTopology (compactCentralizer K.point) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  let : IsHaarMeasure O.centralizer := O.haar
  let : IsHaarMeasure K.measure := K.haar
  let : IsHaarMeasure (O.centralizer.map φ) := φ.isHaarMeasure_map O.centralizer
  have hB (X Y : M) : productMatrixTraceForm (F X) (F Y) = productMatrixTraceForm X Y :=
    productMatrixTraceForm_units_conj u⁻¹ X Y
  have hd := HasTraceDensity.map_of_algEquiv
    (mat' := fun x : compactCentralizer K.point => (definitePointUnit x.val).val)
    φ.toHomeomorph F
    (map_skewCommutant_frameChange P Q) hφ hB O.normalizedDensity
  have hmap : O.centralizer.map φ = K.measure :=
    eq_of_hasTraceDensity (productMatrixTraceForm_nondegenerate_definite K.point)
      S.densityScale_pos hd K.normalizedDensity
  change (O.centralizer Set.univ).toReal = (K.measure Set.univ).toReal
  rw [← hmap, show O.centralizer.map φ = O.centralizer.map φ.toHomeomorph.toMeasurableEquiv from rfl,
    MeasurableEquiv.map_apply, Set.preimage_univ]

end Langlands.Shimura.KottwitzReal
