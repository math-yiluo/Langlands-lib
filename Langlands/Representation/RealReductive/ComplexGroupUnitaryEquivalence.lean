import Langlands.Representation.RealReductive.ComplexGroupGKIrreducible
import Langlands.Representation.RealReductive.GlobalizationUniqueness
import Langlands.Representation.Archimedean.InvariantPairingRepresentability

/-!
# Unitary equivalence from an isomorphism of `(𝔤𝔩_n(ℂ), U(n))`-modules

Two unitary irreducible representations `P`, `Q` of `GL_n(ℂ)` whose `U(n)`-finite vectors are
isomorphic as `(𝔤𝔩_n(ℂ), U(n))`-modules are unitarily equivalent
(`exists_unitary_equiv_of_gk`). The isomorphism is rescaled to an isometry by Schur's lemma
for invariant forms (`exists_isometry_of_gk`), and the Library's uniqueness of unitary
globalizations (`exists_unitary_intertwiner`) extends it to the Hilbert spaces.
-/

noncomputable section

open Langlands.Archimedean Langlands.Shimura Langlands.Shimura.ClozelRealPlace
open scoped TensorProduct Matrix InnerProductSpace ComplexConjugate

set_option autoImplicit false

namespace Langlands.RealReductive.ComplexGroupGK

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}

/-! ## The maximal compact subgroup -/

theorem maximalCompact_eq :
    (complexMatrixGroup n).maximalCompact = (compactInvolution n).unitary := by
  ext g
  rw [RealReductiveGroup.mem_maximalCompact_iff_dagger_mul_self, complexMatrixGroup_toUnits,
    complexMatrixGroup_dagger, AlgebraInvolution.mem_unitary_iff]
  change ((↑((compactInvolution n).units g * g) : MatrixAlgebra n) = ↑(1 : ComplexGroup n)) ↔
    ((↑(g * (compactInvolution n).units g) : MatrixAlgebra n) = ↑(1 : ComplexGroup n))
  rw [← Units.ext_iff, ← Units.ext_iff, mul_eq_one_comm]

theorem matrixOf_mem_unitaryGroup (k : (complexMatrixGroup n).maximalCompact) :
    matrixOf (k : ComplexGroup n) ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  have hk : (k : ComplexGroup n) ∈ (compactInvolution n).unitary := maximalCompact_eq ▸ k.2
  obtain ⟨k', hk'⟩ := toCompact_surjective ⟨_, hk⟩
  have h : unitaryUnit k' = (k : ComplexGroup n) := congrArg Subtype.val hk'
  rw [← h, matrixOf_unitaryUnit]
  exact k'.2

/-- The maximal compact subgroup as unitary matrices. -/
def compactToUnitary : (complexMatrixGroup n).maximalCompact →* Matrix.unitaryGroup (Fin n) ℂ where
  toFun k := ⟨matrixOf (k : ComplexGroup n), matrixOf_mem_unitaryGroup k⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem unitaryUnit_compactToUnitary (k : (complexMatrixGroup n).maximalCompact) :
    unitaryUnit (compactToUnitary k) = (k : ComplexGroup n) :=
  Units.ext (funext fun _ => rfl)

/-! ## Invariant forms -/

/-- The inner product of `P` on its `U(n)`-finite vectors, invariant under a group acting
through `P`. -/
def finiteForm (P : ComplexGroupRepresentation n) {G : Type*} [Monoid G]
    (ρ : Representation ℂ G (complexFinite n P.action).toSubmodule) (f : G → ComplexGroup n)
    (hρ : ∀ g v, (ρ g v : P.Space) = P.action (f g) v) : InvariantPositiveForm ρ where
  toInnerProductCore := InnerProductSpace.toCore
  invariant g v w := by
    change ⟪(ρ g v : P.Space), (ρ g w : P.Space)⟫_ℂ = ⟪(v : P.Space), (w : P.Space)⟫_ℂ
    rw [hρ, hρ, P.unitary]

theorem finiteForm_inner (P : ComplexGroupRepresentation n) {G : Type*} [Monoid G]
    (ρ : Representation ℂ G (complexFinite n P.action).toSubmodule) (f : G → ComplexGroup n)
    (hρ : ∀ g v, (ρ g v : P.Space) = P.action (f g) v) (v w) :
    (finiteForm P ρ f hρ).inner v w = ⟪(v : P.Space), (w : P.Space)⟫_ℂ :=
  rfl

theorem span_one_tmul :
    Submodule.span ℂ (Set.range fun X : Matrix (Fin n) (Fin n) ℂ => (1 : ℂ) ⊗ₜ[ℝ] X) = ⊤ := by
  rw [eq_top_iff]
  rintro Y -
  induction Y using TensorProduct.inductionOn with
  | tmul z X =>
    have h : z ⊗ₜ[ℝ] X = z • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨X, rfl⟩)
  | add Y₁ Y₂ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂

theorem gkLie_skew (P : ComplexGroupRepresentation n) (X : Matrix (Fin n) (Fin n) ℂ)
    (v w : (complexFinite n P.action).toSubmodule) :
    ⟪((gkLie P ((1 : ℂ) ⊗ₜ[ℝ] X) v : _) : P.Space), (w : P.Space)⟫_ℂ +
      ⟪(v : P.Space), ((gkLie P ((1 : ℂ) ⊗ₜ[ℝ] X) w : _) : P.Space)⟫_ℂ = 0 := by
  rw [gkLie_tmul, one_smul]
  have h := inner_lie_complexification P (fun _ : Unit => X) v w
  rw [← sub_eq_zero, sub_neg_eq_add] at h
  exact h

/-- **An isomorphism of `(𝔤𝔩_n(ℂ), U(n))`-modules is a multiple of an isometry.** -/
theorem exists_isometry_of_gk (P Q : ComplexGroupRepresentation n)
    (E : (complexFinite n P.action).toSubmodule ≃ₗ[ℂ] (complexFinite n Q.action).toSubmodule)
    (hK : ∀ k x, E (kRep P k x) = kRep Q k (E x))
    (hL : ∀ Y x, E (gkLie P Y x) = gkLie Q Y (E x)) :
    ∃ E' : (complexFinite n P.action).toSubmodule ≃ₗ[ℂ] (complexFinite n Q.action).toSubmodule,
      (∀ k x, E' (kRep P k x) = kRep Q k (E' x)) ∧ (∀ Y x, E' (gkLie P Y x) = gkLie Q Y (E' x)) ∧
      ∀ x y, ⟪(E' x : Q.Space), (E' y : Q.Space)⟫_ℂ = ⟪(x : P.Space), (y : P.Space)⟫_ℂ := by
  let b₁ := finiteForm P (kRep P) unitaryUnit (kRep_apply_coe P)
  let b₂ := finiteForm Q (kRep Q) unitaryUnit (kRep_apply_coe Q)
  obtain ⟨c, hc, hcE⟩ := InvariantPairing.exists_pos_form_eq_of_intertwiner b₁ b₂
    (isIrreducible P) (isAdmissible P) (isFiniteVector_kRep P) (isComplexGKModule P).2.1
    (Set.range fun X : Matrix (Fin n) (Fin n) ℂ => (1 : ℂ) ⊗ₜ[ℝ] X) span_one_tmul
    (by rintro _ ⟨X, rfl⟩ y y'; exact gkLie_skew P X y y')
    (by rintro _ ⟨X, rfl⟩ u u'; exact gkLie_skew Q X u u')
    E.toLinearMap hK (fun X _ y => hL X y) E.injective
  set a : ℂ := (((Real.sqrt c)⁻¹ : ℝ) : ℂ) with ha
  have ha0 : a ≠ 0 := by
    rw [ha, Complex.ofReal_ne_zero]
    exact inv_ne_zero (Real.sqrt_pos.mpr hc).ne'
  refine ⟨E.trans (LinearEquiv.smulOfNeZero ℂ _ a ha0), fun k x => ?_, fun Y x => ?_,
    fun x y => ?_⟩
  · simp only [LinearEquiv.trans_apply, LinearEquiv.smulOfNeZero_apply, hK, map_smul]
  · simp only [LinearEquiv.trans_apply, LinearEquiv.smulOfNeZero_apply, hL, map_smul]
  · simp only [LinearEquiv.trans_apply, LinearEquiv.smulOfNeZero_apply, Submodule.coe_smul,
      inner_smul_left, inner_smul_right]
    have h := hcE x y
    rw [finiteForm_inner, finiteForm_inner] at h
    change ⟪((E x : _) : Q.Space), ((E y : _) : Q.Space)⟫_ℂ = _ at h
    rw [h, ha, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← mul_assoc,
      ← Complex.ofReal_mul]
    have hs : (Real.sqrt c)⁻¹ * (Real.sqrt c)⁻¹ * c = 1 := by
      rw [← mul_inv, Real.mul_self_sqrt hc.le, inv_mul_cancel₀ hc.ne']
    rw [hs, Complex.ofReal_one, one_mul]

/-! ## Unitary equivalence -/

/-- The Harish-Chandra module of `P` for `complexMatrixGroup n` is admissible. -/
theorem isAdmissible_harishChandra (P : ComplexGroupRepresentation n) :
    IsAdmissibleGKModule (harishChandraKAction (complexMatrixGroup n) (hilbert P).toFrechet) := by
  obtain ⟨-, hadm, -⟩ := comparison P
  intro d τ hτ
  let R := complexMatrixGroup n
  let ρ₀ := (hilbert P).toFrechet.linearRepresentation.comp R.maximalCompact.subtype
  let F := harishChandraSpace R (hilbert P).toFrechet
  let Pt := gkIntertwiners (harishChandraKAction R (hilbert P).toFrechet) d τ
  let Q := gkIntertwiners ρ₀ d τ
  have : FiniteDimensional ℂ Q := hadm d τ hτ
  let j : Pt →ₗ[ℂ] Q :=
    LinearMap.codRestrict Q ((LinearMap.llcomp ℂ _ _ _ F.subtype).comp Pt.subtype) fun f => by
      intro k x
      change (f.val (τ k *ᵥ x) : (hilbert P).toFrechet.Space) =
        (hilbert P).toFrechet.action (k : ComplexGroup n) (f.val x)
      rw [f.prop k x]
      rfl
  refine FiniteDimensional.of_injective j fun f g h => ?_
  exact Subtype.ext (LinearMap.ext fun x =>
    Subtype.val_injective (congrArg (fun q : Q => q.val x) h))

theorem coe_symm_apply {V : Type*} [AddCommGroup V] [Module ℂ V]
    (P : ComplexGroupRepresentation n) (E : V ≃ₗ[ℂ] (complexFinite n P.action).toSubmodule)
    {f : V → P.Space} (hE : ∀ x, (E x : P.Space) = f x) (z : (complexFinite n P.action).toSubmodule) :
    f (E.symm z) = (z : P.Space) := by
  rw [← hE, LinearEquiv.apply_symm_apply]

/-- **Unitary equivalence from an isomorphism of `(𝔤𝔩_n(ℂ), U(n))`-modules.** -/
theorem exists_unitary_equiv_of_gk (P Q : ComplexGroupRepresentation n)
    (E : (complexFinite n P.action).toSubmodule ≃ₗ[ℂ] (complexFinite n Q.action).toSubmodule)
    (hK : ∀ k x, E (kRep P k x) = kRep Q k (E x))
    (hL : ∀ Y x, E (gkLie P Y x) = gkLie Q Y (E x)) :
    ∃ U : P.Space ≃ₗᵢ[ℂ] Q.Space, ∀ g x, U (P.action g x) = Q.action g (U x) := by
  obtain ⟨E', hK', hL', hI'⟩ := exists_isometry_of_gk P Q E hK hL
  obtain ⟨-, -, -, EP, eP, hEP, heP, hEKP, hELP⟩ := comparison P
  obtain ⟨-, -, -, EQ, eQ, hEQ, heQ, hEKQ, hELQ⟩ := comparison Q
  have hHCP := isHarishChandraModuleOf_harishChandra (complexMatrixGroup n) (hilbert P).toFrechet
  have hHCQ := isHarishChandraModuleOf_harishChandra (complexMatrixGroup n) (hilbert Q).toFrechet
  have hEPk : ∀ k x, EP (harishChandraKAction (complexMatrixGroup n) (hilbert P).toFrechet k x) =
      kRep P (compactToUnitary k) (EP x) := fun k x =>
    Subtype.ext ((hEKP k x).trans (by rw [kRep_apply_coe, unitaryUnit_compactToUnitary]))
  have hEPl : ∀ (Y : (complexMatrixGroup n).lieAlgebra) x,
      EP (harishChandraLieAction (complexMatrixGroup n) (hilbert P).toFrechet
        ((1 : ℂ) ⊗ₜ[ℝ] Y) x) =
      gkLie P ((1 : ℂ) ⊗ₜ[ℝ] (Y : MatrixAlgebra n) ()) (EP x) := by
    intro Y x
    rw [hELP, heP, one_smul, gkLie_tmul, one_smul]
  let ι : (harishChandraKAction (complexMatrixGroup n) (hilbert P).toFrechet).IntertwiningMap
      ((kRep P).comp compactToUnitary) :=
    { toLinearMap := EP.toLinearMap
      isIntertwining' := fun k => LinearMap.ext fun x => hEPk k x }
  let b := (finiteForm P ((kRep P).comp compactToUnitary)
    (fun k => unitaryUnit (compactToUnitary k)) (fun k v => kRep_apply_coe P _ v)).comap ι
    EP.injective
  have hbinner : ∀ x y, b.inner x y = ⟪((EP x : _) : P.Space), ((EP y : _) : P.Space)⟫_ℂ :=
    fun _ _ => rfl
  have hb : ∀ (Y : (complexMatrixGroup n).lieAlgebra) x y,
      b.inner (harishChandraLieAction (complexMatrixGroup n) (hilbert P).toFrechet
        ((1 : ℂ) ⊗ₜ[ℝ] Y) x) y +
      b.inner x (harishChandraLieAction (complexMatrixGroup n) (hilbert P).toFrechet
        ((1 : ℂ) ⊗ₜ[ℝ] Y) y) = 0 := by
    intro Y x y
    rw [hbinner, hbinner, hEPl, hEPl]
    exact gkLie_skew P _ _ _
  have h₁ : IsUnitaryGlobalization (complexMatrixGroup n)
      (harishChandraKAction (complexMatrixGroup n) (hilbert P).toFrechet)
      (harishChandraLieAction (complexMatrixGroup n) (hilbert P).toFrechet) b (hilbert P)
      (LinearEquiv.refl ℂ _) := by
    refine ⟨fun g x y => P.unitary g x y, fun k x => hHCP.1 k x, fun Y x => hHCP.2.1 Y x,
      fun x y => ?_⟩
    rw [hbinner, hEP, hEP]
    rfl
  let e₂ := EP.trans (E'.trans EQ.symm)
  have he₂ : ∀ x, ((e₂ x : (hilbert Q).toFrechet.Space) : Q.Space) = ((E' (EP x) : _) : Q.Space) :=
    fun x => coe_symm_apply Q EQ hEQ _
  have h₂ : IsUnitaryGlobalization (complexMatrixGroup n)
      (harishChandraKAction (complexMatrixGroup n) (hilbert P).toFrechet)
      (harishChandraLieAction (complexMatrixGroup n) (hilbert P).toFrechet) b (hilbert Q) e₂ := by
    refine ⟨fun g x y => Q.unitary g x y, fun k x => ?_, fun Y x => ?_, fun x y => ?_⟩
    · change ((e₂ _ : (hilbert Q).toFrechet.Space) : Q.Space) =
        Q.action (k : ComplexGroup n) ((e₂ x : (hilbert Q).toFrechet.Space) : Q.Space)
      rw [he₂, he₂, hEPk, hK', kRep_apply_coe, unitaryUnit_compactToUnitary]
    · rw [← hHCQ.2.1 Y (e₂ x)]
      have hEe : EQ (e₂ x) = E' (EP x) := LinearEquiv.apply_symm_apply EQ _
      have h1 := hEQ (harishChandraLieAction (complexMatrixGroup n) (hilbert Q).toFrechet
        ((1 : ℂ) ⊗ₜ[ℝ] Y) (e₂ x))
      rw [hELQ, heQ, one_smul, hEe] at h1
      rw [← h1, he₂, hEPl, hL', gkLie_tmul, one_smul]
    · rw [he₂, he₂, hbinner]
      exact hI' (EP x) (EP y)
  obtain ⟨U, hU, -⟩ := exists_unitary_intertwiner hHCP.2.2 (isAdmissible_harishChandra P) hb
    (hilbert P) (hilbert Q) _ e₂ h₁ h₂
  exact ⟨U, hU⟩

end Langlands.RealReductive.ComplexGroupGK
