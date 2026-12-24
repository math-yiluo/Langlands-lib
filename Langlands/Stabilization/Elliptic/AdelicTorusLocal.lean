import Langlands.Stabilization.Elliptic.AdelicTorusDescent
import Langlands.Algebra.BrauerComparison.SeparableRestriction
import Langlands.GroupScheme.Rational.LocalTorusH1FinitenessProof
import Langlands.GroupScheme.GaloisPointRationalTower

/-! # Local representatives adapted to a global splitting field -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Elliptic.AdelicLocalization

open GroupScheme GroupScheme.TorusPointsTensorGalois Endoscopy Endoscopy.LocalDuality

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

variable (F : Type) [Field F] [NumberField F] (E : Level F)
  (T : CommGroupScheme (Spec (CommRingCat.of F))) (p : Pl F)

abbrev LH := LocalTorusH1 F (K F p) T
abbrev LCoc := TwistedConjugacy.Cocycle (Γ F p) (LP F T p)

/-- The decomposition map to the splitting group is locally constant. -/
theorem d_lc : IsLocallyConstant (d F E p) :=
  (IsLocallyConstant.of_discrete (fun x : Gal(E/F) => x)).comp_continuous
    ((InfiniteGalois.restrictNormalHom_continuous E.1).comp
      (Galois.continuous_decompositionMonoidHom (emb F p)))

private theorem locally_constant_on_fibers (z : Γ F p → LP F T p)
    (hf : ∀ σ τ, d F E p σ = d F E p τ → z σ = z τ) : IsLocallyConstant z := by
  classical
  let f (g : Gal(E/F)) := if h : ∃ τ, d F E p τ = g then z h.choose else 1
  have he : (f ∘ d F E p) = z := by
    funext τ
    have h : ∃ σ, d F E p σ = d F E p τ := ⟨τ, rfl⟩
    simp only [Function.comp_apply, f, dite_eq_left h]
    exact hf _ _ h.choose_spec
  exact he ▸ (d_lc F E p).comp f

/-- Split Hilbert 90 after restricting the given cocycle to the Galois group over `M`. -/
private theorem over_middle (hT : IsTorus T.toGrp) (M : IntermediateField (K F p) (Ω F p))
    (hs : IsSplitTorus (baseChanged F M T).toGrp)
    (z : LCoc F T p) (hz : IsLocallyConstant z.val) :
    ∃ b : LP F T p, ∀ τ ∈ M.fixingSubgroup, z.val τ = b⁻¹ * τ • b := by
  have : IsAffine T.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus _ hT
  let S := GaloisPointComparison.baseChanged F M T.toGrp
  have : IsAffine S.X.left := by
    change IsAffine (Limits.pullback T.toGrp.X.hom (GaloisPointComparison.baseMap F M))
    infer_instance
  have : IsScalarTower F M (Ω F p) := IsScalarTower.to₁₃₄ F (K F p) M (Ω F p)
  let e := GaloisPointComparison.coefficientBaseChangeEquiv F M (Ω F p) T.toGrp
  let r : Gal(Ω F p/M) →* Γ F p := AlgEquiv.restrictScalarsHom (K F p)
  have he (σ : Gal(Ω F p/M)) (x : S.affinePoints (CommAlgCat.of M (Ω F p))) :
      e (GaloisPoint.conjugate M (Ω F p) S σ x) = r σ • (show LP F T p from e x) :=
    GaloisPointComparison.coefficientBaseChangeEquiv_conjugate F M (Ω F p) T.toGrp σ x
  let c (σ : Gal(Ω F p/M)) := e.symm (z.val (r σ))
  have hc (σ τ : Gal(Ω F p/M)) : c (σ * τ) = c σ * GaloisPoint.conjugate M (Ω F p) S σ (c τ) := by
    apply e.injective
    rw [map_mul, he]
    simp only [c, MulEquiv.apply_symm_apply]
    exact z.property (r σ) (r τ)
  have hlc : IsLocallyConstant c :=
    (hz.comp_continuous (BrauerComparison.krullRestrictScalars (K F p) M (Ω F p)).continuous).comp
      e.symm
  have h1 : c 1 = 1 := by
    have h := hc 1 1
    rw [one_mul, GaloisPoint.conjugate_one] at h
    exact mul_eq_left.mp h.symm
  obtain ⟨L, hL, hsub⟩ := (krullTopology_mem_nhds_one_iff M (Ω F p) _).mp
    ((hlc.isOpen_fiber 1).mem_nhds h1)
  obtain ⟨a, ha⟩ := TorusH1.split_coboundary_of_finite S hs c hc ⟨L, hL, fun _ hσ => hsub hσ⟩
  refine ⟨e a, fun τ hτ => ?_⟩
  have h := congrArg e (ha (M.fixingSubgroupEquiv ⟨τ, hτ⟩))
  rw [map_mul, map_inv, he] at h
  simp only [c, MulEquiv.apply_symm_apply] at h
  exact h

/-- The field generated over the completion by the image of the splitting field. -/
private abbrev middle := IntermediateField.adjoin (K F p) (Set.range (j F E p))

private theorem ker_fixes (τ : Γ F p) (h : d F E p τ = 1) :
    τ ∈ (middle F E p).fixingSubgroup := by
  apply (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    rw [← d_apply, h]
    rfl
  | algebraMap x => exact τ.commutes x
  | add _ _ _ _ ha hb => rw [map_add, ha, hb]
  | mul _ _ _ _ ha hb => rw [map_mul, ha, hb]
  | inv _ _ ha => rw [map_inv₀, ha]

private theorem middle_split (hs : IsSplitTorus (baseChanged F E T).toGrp) :
    IsSplitTorus (baseChanged F (middle F E p) T).toGrp := by
  let i : E →ₐ[F] middle F E p :=
    (j F E p).codRestrict ((middle F E p).restrictScalars F).toSubalgebra
      (fun x => IntermediateField.subset_adjoin (K F p) (Set.range (j F E p)) ⟨x, rfl⟩)
  let := i.toAlgebra
  have : IsScalarTower F E (middle F E p) := IsScalarTower.of_algebraMap_eq fun x => (i.commutes x).symm
  exact IsSplitTorus.baseChange_fieldTower F E (middle F E p) T.toGrp hs

/-- Choose a representative constant on the fibers of `d`, taking the trivial
cocycle for the identity class. -/
theorem adapted (hT : IsTorus T.toGrp) (hs : IsSplitTorus (baseChanged F E T).toGrp)
    (c : LH F T p) :
    ∃ (z : LCoc F T p) (hz : IsLocallyConstant z.val), lcClass z hz = c ∧
      (∀ σ τ, d F E p σ = d F E p τ → z.val σ = z.val τ) ∧ (c = 1 → ∀ σ, z.val σ = 1) := by
  by_cases hc : c = 1
  · exact ⟨⟨1, fun σ τ => by simp⟩, IsLocallyConstant.one, hc.symm, fun _ _ _ => rfl,
      fun _ _ => rfl⟩
  obtain ⟨a, ha, hclass⟩ := c.property
  obtain ⟨b, hb⟩ := over_middle F T p hT (middle F E p) (middle_split F E T p hs) a ha
  let z : LCoc F T p := ⟨fun σ => b * a.val σ * (σ • b)⁻¹, fun σ τ => by
    dsimp only
    rw [a.property, mul_smul, smul_mul', smul_mul', smul_inv']
    group⟩
  have h1 (σ : Γ F p) (h : d F E p σ = 1) : z.val σ = 1 := by
    dsimp only [z]
    rw [hb _ (ker_fixes F E p σ h)]
    group
  have hf (σ τ) (h : d F E p σ = d F E p τ) : z.val σ = z.val τ := by
    have he := z.property σ (σ⁻¹ * τ)
    rw [mul_inv_cancel_left, h1 (σ⁻¹ * τ) (by rw [map_mul, map_inv, h, inv_mul_cancel]), smul_one,
      mul_one] at he
    exact he.symm
  refine ⟨z, locally_constant_on_fibers F E T p z.val hf, ?_, hf, fun h => (hc h).elim⟩
  apply Subtype.ext
  change Quotient.mk _ z = c.val
  rw [← hclass]
  apply Quotient.sound
  refine ⟨b, fun σ => ?_⟩
  dsimp only [z]
  group

end Langlands.Stabilization.Elliptic.AdelicLocalization
