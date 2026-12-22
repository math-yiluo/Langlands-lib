import Langlands.Endoscopy.Weighted.TorsionPosition
import Langlands.Endoscopy.Weighted.RootOrbitHilbert

/-! # Aligning the connected centralizer of the torsion factor -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.Unramified.TorsionPosition
open GroupScheme LocalGalois.Separable UnramifiedUnitLangProof

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}

local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)
local notation "Γ" => SeparableClosure F ≃ₐ[F] SeparableClosure F

variable {eps : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}

/-- Geometric centralizer of the chosen maximal torus. -/
def axis (P : TorsionPosition D eps) : Subgroup (D.H.affinePoints 𝔸) :=
  Subgroup.centralizer (affinePointsTarget P.S.toGrp P.s 𝔸).range

private theorem stable_axis (P : TorsionPosition D eps) (σ : Γ) (a : P.axis) :
    σ • a.val ∈ P.axis := by
  intro b hb
  apply (MulDistribMulAction.toMulEquiv _ σ⁻¹).injective
  change σ⁻¹ • (b * (σ • a.val)) = σ⁻¹ • ((σ • a.val) * b)
  rw [smul_mul', smul_mul', inv_smul_smul]
  apply a.property
  obtain ⟨c, rfl⟩ := hb
  exact ⟨σ⁻¹ • c, (DFunLike.congr_fun
    (affinePointsTarget_naturality P.S.toGrp P.s (CommAlgCat.ofHom (σ⁻¹).toAlgHom)) c).symm⟩

/-- The coordinates on the adjoint quotient associated to the orbits
of simple roots. The kernel centralizes the indicated subgroup. -/
structure AdjointCoordinates (P : TorsionPosition D eps) (C : Subgroup (D.H.affinePoints 𝔸)) where
  I : Type
  [finite : Finite I]
  L : I → IntermediateField F Ω
  degree : ∀ i, FiniteDimensional F (L i)
  coord : ∀ i, P.axis →* RootOrbitUnits F (L i) Ω
  action : ∀ i (σ : Γ) (a : P.axis), coord i ⟨σ • a.val, stable_axis P σ a⟩ = σ • coord i a
  onto : Function.Surjective (fun a => fun i => coord i a)
  kernel : ∀ a : P.axis, (∀ i, coord i a = 1) → a.val ∈ Subgroup.centralizer C

variable {P : TorsionPosition D eps} {C : Subgroup (D.H.affinePoints (CommAlgCat.of F (SeparableClosure F)))}

namespace Transport

private theorem locallyConstant (R : P.Transport) : IsLocallyConstant (fun σ : Γ => σ • R.x) := by
  have : IsAffineHom D.H.X.hom := D.redH.isAffineHom
  have : IsAffine D.H.X.left := isAffine_of_isAffineHom D.H.X.hom
  have : Smooth D.H.X.hom := D.redH.smooth
  obtain ⟨x, hx⟩ := R.field
  obtain ⟨E, hfin, _, _, xE, he⟩ := GaloisPoint.exists_finiteUnramified_definition D.H x
  have hd : DefinedOver E R.x := by
    rw [← hx]
    intro a
    rw [coordinates_affinePointMap, ← he, coordinates_affinePointMap]
    exact (GaloisPoint.coordinates F D.H E xE a).property
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun σ => ?_
  have ho := E.fixingSubgroup_isOpen.preimage
    (show Continuous (fun τ : Γ => σ⁻¹ * τ) from continuous_const.mul continuous_id)
  have hσ : σ ∈ (fun τ : Γ => σ⁻¹ * τ) ⁻¹' (E.fixingSubgroup : Set Γ) := by simp
  filter_upwards [ho.mem_nhds hσ] with τ ht
  exact smul_eq_smul_of_definedOver hd fun u hu =>
    σ.symm_apply_eq.mp ((IntermediateField.mem_fixingSubgroup_iff _ _).mp ht u hu)

private def discrepancy (R : P.Transport) (σ : Γ) : P.axis :=
  ⟨R.x⁻¹ * (σ • R.x), R.defect σ⟩

private theorem solve (R : P.Transport) (A : P.AdjointCoordinates C) (i : A.I) :
    ∃ b : RootOrbitUnits F (A.L i) Ω, ∀ σ : Γ,
      A.coord i (R.discrepancy σ) = b⁻¹ * σ • b := by
  let z : TwistedConjugacy.Cocycle Γ (RootOrbitUnits F (A.L i) Ω) :=
    ⟨fun σ => A.coord i (R.discrepancy σ), by
      intro σ τ
      rw [← A.action, ← map_mul]
      apply congrArg (A.coord i)
      apply Subtype.ext
      change R.x⁻¹ * ((σ * τ) • R.x) = (R.x⁻¹ * (σ • R.x)) * (σ • (R.x⁻¹ * (τ • R.x)))
      rw [mul_smul, smul_mul', smul_inv', mul_assoc, mul_inv_cancel_left]⟩
  refine RootOrbitUnits.hilbert90 z ((IsLocallyConstant.iff_eventually_eq _).mpr fun σ => ?_)
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp R.locallyConstant σ] with τ hτ
  exact congrArg (A.coord i) (show R.discrepancy τ = R.discrepancy σ from
    Subtype.ext (congrArg (R.x⁻¹ * ·) hτ))

/-- Correct by a torus element so that the new Galois discrepancies
centralize all of `C`, without changing the translated torsion point. -/
theorem align (R : P.Transport) (A : P.AdjointCoordinates C) :
    ∃ y : D.H.affinePoints 𝔸, MulAut.conj y eps = MulAut.conj R.x eps ∧
      ∀ σ : Γ, y⁻¹ * (σ • y) ∈ Subgroup.centralizer C := by
  choose b hb using R.solve A
  obtain ⟨a, ha⟩ := A.onto b
  have he (i) : A.coord i a = b i := congrFun ha i
  refine ⟨R.x * a.val⁻¹, ?_, fun σ => ?_⟩
  · have h := a.property eps P.mem
    change eps * a.val = a.val * eps at h
    simp only [MulAut.conj_apply, mul_inv_rev, inv_inv, mul_assoc]
    rw [← mul_assoc eps, h, mul_assoc, inv_mul_cancel_left]
  · let a' : P.axis := ⟨σ • a.val, stable_axis P σ a⟩
    have hc : (a * R.discrepancy σ * a'⁻¹).val ∈ Subgroup.centralizer C := by
      apply A.kernel
      intro i
      have ha' : A.coord i a' = σ • b i := (A.action i σ a).trans (congrArg (σ • ·) (he i))
      rw [map_mul, map_mul, map_inv, ha', he, hb, mul_inv_cancel_left, mul_inv_cancel]
    change a.val * (R.x⁻¹ * (σ • R.x)) * (σ • a.val)⁻¹ ∈ Subgroup.centralizer C at hc
    simpa only [mul_inv_rev, inv_inv, smul_mul', smul_inv', mul_assoc] using hc

/-- The same correction makes the conjugate of any rational element
of the subgroup rational. -/
theorem align_fixed (R : P.Transport) (A : P.AdjointCoordinates C)
    {u : D.H.affinePoints 𝔸} (hu : u ∈ C) (hr : ∀ σ : Γ, σ • u = u) :
    ∃ y : D.H.affinePoints 𝔸, MulAut.conj y eps ∈ unramifiedUnit D.N ∧
      (∀ σ : Γ, σ • MulAut.conj y u = MulAut.conj y u) ∧
      ∀ Z : DiagramCentralCocycle D, Z.RationalH eps → Z.RationalH (MulAut.conj y eps) := by
  obtain ⟨y, he, hc⟩ := R.align A
  refine ⟨y, he.symm ▸ R.unit, ?_, fun Z hz => he.symm ▸ R.rational hz⟩
  intro σ
  have h := hc σ u hu
  have h' : MulAut.conj (y⁻¹ * (σ • y)) u = u := by
    rw [MulAut.conj_apply, h.symm, mul_inv_cancel_right]
  have h'' := congrArg (MulAut.conj y) h'
  rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel_left] at h''
  simp only [MulAut.conj_apply, smul_mul', smul_inv', hr] at h'' ⊢
  exact h''

end Transport
end Langlands.Endoscopy.Weighted.Unramified.TorsionPosition
