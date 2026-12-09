import Langlands.Shimura.PEL.HarrisSmallSimilitudes

/-!
# Real orbital classes on the two Harris presentations

The real point equivalence preserves semisimplicity, ellipticity, stable
conjugacy and the centralizer sign.
-/

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisSmallUnitaryData

open NumberField KottwitzReal Matrix _root_.Algebra
open scoped Classical

variable {E F A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} {D : CentralSimpleUnitaryData E F A n} (S : HarrisSmallUnitaryData D)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ₀" => S.datum.rationalInvolution
local notation "σ" => D.rationalInvolution
local notation "I₀" => (S.realField →+* ℝ)
local notation "I" => (E →+* ℝ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

/-- Reindex the product of matrix algebras along the real embedding equivalence. -/
noncomputable def realMatrixPlacesEquiv : (I₀ → Mat) ≃ₐ[ℝ] (I → Mat) :=
  AlgEquiv.piCongrLeft' ℝ (fun _ : I₀ => Mat) S.realEmbeddingEquiv

omit [IsScalarTower E F A] [IsScalarTower ℚ E A] in
theorem realMatrixPlacesEquiv_apply (X : I₀ → Mat) (τ : I) :
    S.realMatrixPlacesEquiv X τ = X (S.realEmbeddingEquiv.symm τ) := rfl

theorem realMatrixPlacesEquiv_pointMatrices (γ : (σ₀).Points ℝ) :
    S.realMatrixPlacesEquiv (pointMatrices S.datum (S.charts C) γ) =
      pointMatrices D C (S.pointEquiv ℝ γ) := by
  funext τ
  rw [realMatrixPlacesEquiv_apply, S.pointMatrices_pointEquiv C, Equiv.apply_symm_apply]

theorem isSemisimple_pointEquiv_iff (γ : (σ₀).Points ℝ) :
    IsSemisimple D C (S.pointEquiv ℝ γ) ↔ IsSemisimple S.datum (S.charts C) γ := by
  constructor
  · intro h τ
    rw [S.pointMatrices_pointEquiv C]
    exact h (S.realEmbeddingEquiv τ)
  · intro h τ
    obtain ⟨τ, rfl⟩ := S.realEmbeddingEquiv.surjective τ
    simpa only [S.pointMatrices_pointEquiv C] using h τ

theorem isElliptic_pointEquiv_iff (γ : (σ₀).Points ℝ) :
    IsElliptic D C (S.pointEquiv ℝ γ) ↔ IsElliptic S.datum (S.charts C) γ := by
  have hν : multiplier σ (S.pointEquiv ℝ γ) = multiplier σ₀ γ :=
    S.pointEquiv_multiplier ℝ γ
  constructor
  · intro h τ z hz
    rw [S.pointMatrices_pointEquiv C] at hz
    rw [← hν]
    exact h (S.realEmbeddingEquiv τ) z hz
  · intro h τ z hz
    obtain ⟨τ, rfl⟩ := S.realEmbeddingEquiv.surjective τ
    rw [← S.pointMatrices_pointEquiv C] at hz
    rw [hν]
    exact h τ z hz

omit [IsScalarTower E F A] in
theorem isConj_pointEquiv_iff (R : Type*) [CommRing R] [Algebra ℚ R]
    (γ δ : (σ₀).Points R) :
    IsConj (S.pointEquiv R γ) (S.pointEquiv R δ) ↔ IsConj γ δ := by
  constructor
  · intro h
    simpa only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using
      (S.pointEquiv R).symm.toMonoidHom.map_isConj h
  · exact (S.pointEquiv R).toMonoidHom.map_isConj

omit [IsScalarTower E F A] in
theorem isStablyConjugate_pointEquiv_iff (γ δ : (σ₀).Points ℝ) :
    IsStablyConjugate D (S.pointEquiv ℝ γ) (S.pointEquiv ℝ δ) ↔ IsStablyConjugate S.datum γ δ := by
  let j := (Algebra.ofId ℝ ℂ).restrictScalars ℚ
  change IsConj ((σ).pointsMap j (S.pointEquiv ℝ γ)) ((σ).pointsMap j (S.pointEquiv ℝ δ)) ↔
    IsConj ((σ₀).pointsMap j γ) ((σ₀).pointsMap j δ)
  rw [← S.pointEquiv_pointsMap j γ, ← S.pointEquiv_pointsMap j δ]
  exact S.isConj_pointEquiv_iff ℂ _ _

set_option maxHeartbeats 600000 in
theorem centralizerSign_pointEquiv (γ : (σ₀).Points ℝ) :
    centralizerSign D C (S.pointEquiv ℝ γ) = centralizerSign S.datum (S.charts C) γ := by
  let q (M : Mat) (r : ℝ) : ℕ :=
    ∑ z ∈ M.charpoly.roots.toFinset, if Complex.normSq z = r then
      (M.charpoly.rootMultiplicity z / 2) *
        (M.charpoly.rootMultiplicity z - M.charpoly.rootMultiplicity z / 2)
    else 0
  let s (M : Mat) (r : ℝ) (p : ℕ) : ℕ :=
    ∑ z ∈ M.charpoly.roots.toFinset, if Complex.normSq z = r then
      if ∃ x : Fin n → ℂ, M *ᵥ x = z • x ∧
        (dotProduct (star x) (signatureMatrix n p *ᵥ x)).re < 0
      then M.charpoly.rootMultiplicity z - 1 else 0
    else 0
  let M := pointMatrices D C (S.pointEquiv ℝ γ)
  let M₀ := pointMatrices S.datum (S.charts C) γ
  let r : ℝ := multiplier σ (S.pointEquiv ℝ γ)
  let r₀ : ℝ := multiplier σ₀ γ
  let p (τ : I) := if τ = C.distinguished then n - 1 else n
  let p₀ (τ : I₀) := if τ = (S.charts C).distinguished then n - 1 else n
  have hM (τ : I₀) : M₀ τ = M (S.realEmbeddingEquiv τ) := S.pointMatrices_pointEquiv C γ τ
  have hr : r = r₀ := congrArg Units.val (S.pointEquiv_multiplier ℝ γ)
  have hp (τ : I₀) : p₀ τ = p (S.realEmbeddingEquiv τ) := by
    have hτ : S.realEmbeddingEquiv τ = C.distinguished ↔ τ = (S.charts C).distinguished := by
      rw [← S.realEmbeddingEquiv_charts_distinguished C, S.realEmbeddingEquiv.apply_eq_iff_eq]
    simp only [p₀, p, hτ]
  have hq : (∑ τ : I, q (M τ) r) = ∑ τ : I₀, q (M₀ τ) r₀ := by
    rw [← Equiv.sum_comp S.realEmbeddingEquiv (fun τ => q (M τ) r), hr]
    exact Finset.sum_congr rfl fun τ _ => congrArg (q · r₀) (hM τ).symm
  have hs : (∑ τ : I, s (M τ) r (p τ)) = ∑ τ : I₀, s (M₀ τ) r₀ (p₀ τ) := by
    rw [← Equiv.sum_comp S.realEmbeddingEquiv (fun τ => s (M τ) r (p τ)), hr]
    exact Finset.sum_congr rfl fun τ _ => by rw [hM, hp]
  exact congrArg ((-1 : ℂ) ^ ·) (congrArg₂ Nat.add hq hs)

end Langlands.Shimura.PEL.HarrisSmallUnitaryData
