import Langlands.Endoscopy.Weighted.DiagramChi
import Langlands.Endoscopy.Weighted.RootNorm
import Langlands.Galois.Local.SeparableUnramifiedGaloisProof
import Langlands.Galois.Local.SeparableUnramifiedFiniteArithmetic

/-! # The residue action of a diagram root reversal -/

noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard CharZeroLocalField
open LocalGalois LocalGalois.Separable

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
private local instance : NontriviallyNormedField F := localNormedField F
private local instance : IsUltrametricDist F := localNormedField_ultrametric F
private local instance : CompleteSpace F := localNormedField_complete F

namespace RootCharacter
variable {L : Type} [Field L] [Algebra F L] [FiniteDimensional F L]
  (j : L →ₐ[F] SeparableClosure F) (σ : Gal(L/F))

omit [FiniteDimensional F L] in
private theorem spectral_map (x : L) : spectralNorm F (SeparableClosure F) (j x) =
    spectralNorm F L x := by
  rw [spectralNorm, minpoly.algHom_eq j j.injective, ← spectralNorm]

private theorem displacement (τ : Gal(SeparableClosure F/F))
    (hτ : ∀ x, τ (j x) = j (σ x)) (x : extensionIntegers F L)
    (z : extensionIntegers F (SeparableClosure F)) (he : j x = z) :
    residue _ (integerAut F L σ x) = residue _ x ↔
    residue _ (integerAut F (SeparableClosure F) τ z) = residue _ z := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, mem_maximalIdeal_iff_lt,
    ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, mem_maximalIdeal_iff_lt]
  change spectralNorm F L (σ (x : L) - x) < 1 ↔
    spectralNorm F (SeparableClosure F) (τ (z : SeparableClosure F) - z) < 1
  rw [← he, hτ, ← map_sub, spectral_map]

/-- An automorphism of a finite extension that lifts to a Galois element
acts trivially on residues precisely when it has a lift in inertia. -/
theorem inertia_iff_lift (τ : Gal(SeparableClosure F/F)) (hτ : ∀ x, τ (j x) = j (σ x)) :
    σ ∈ inertia F L ↔ ∃ υ ∈ separableInertia F, ∀ x, υ (j x) = j (σ x) := by
  constructor
  · intro h
    have : FiniteDimensional F j.fieldRange := j.equivFieldRange.toLinearEquiv.finiteDimensional
    have hfix : residueHom F (SeparableClosure F) τ ∈
        j.fieldRange.fixingSubgroup.map (residueHom F (SeparableClosure F)) := by
      rw [map_residueHom_fixingSubgroup, IntermediateField.mem_fixingSubgroup_iff]
      intro y hy
      obtain ⟨z, rfl⟩ := AlgHom.mem_fieldRange.mp hy
      obtain ⟨z, rfl⟩ := residue_surjective z
      obtain ⟨x, hx⟩ := AlgHom.mem_fieldRange.mp z.val.property
      have hx' : spectralNorm F L x ≤ 1 := by
        rw [← spectral_map j, hx]
        exact (spectral_map j.fieldRange.val z.val).le.trans z.property
      let w : extensionIntegers F L := ⟨x, hx'⟩
      exact (displacement j σ τ hτ w (integerInclusion F (SeparableClosure F) j.fieldRange z) hx).mp
        ((mem_inertia_iff F L σ).mp h w)
    obtain ⟨ρ, hρ, e⟩ := hfix
    refine ⟨τ * ρ⁻¹, ?_, fun x => ?_⟩
    · change residueHom F (SeparableClosure F) (τ * ρ⁻¹) = 1
      rw [map_mul, map_inv, e, mul_inv_cancel]
    · rw [AlgEquiv.mul_apply, (j.fieldRange.mem_fixingSubgroup_iff ρ⁻¹).mp
        (j.fieldRange.fixingSubgroup.inv_mem hρ) _ (AlgHom.mem_fieldRange.mpr ⟨x, rfl⟩), hτ]
  · rintro ⟨υ, hu, e⟩
    apply (mem_inertia_iff F L σ).mpr
    intro x
    let z : extensionIntegers F (SeparableClosure F) := ⟨j x, by
      change spectralNorm F (SeparableClosure F) (j x) ≤ 1
      rw [spectral_map]
      exact x.property⟩
    exact (displacement j σ υ e x z rfl).mpr ((mem_separableInertia_iff F υ).mp hu z)

end RootCharacter

namespace DiagramRootChart
variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {K : Type} [NormedField K] [Algebra F K] [FiniteDimensional F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C K S} {i : R.Index}

/-- The action of root reversal on the residue field of the root. -/
def Symmetric.signResidue (h : R.Symmetric i) :=
  residueHom F (R.rootField i) h.reverses.involution

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem Reverses.of_eq {σ τ : Gal(K/F)} (h : R.Reverses i σ)
    (ht : ∀ x : R.rootField i, τ (x : K) = σ x) : R.Reverses i τ := by
  have hg : σ⁻¹ * τ ∈ (R.rootField i).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    rw [AlgEquiv.mul_apply, ht ⟨x, hx⟩]
    exact σ.symm_apply_apply x
  rw [rootField, torusCharacterField, IntermediateField.fixingSubgroup_fixedField,
    R.mem_stabilizer_iff] at hg
  have hh : R.Reverses i (σ * (σ⁻¹ * τ)) := by
    intro y
    rw [mul_inv_rev, map_mul, Module.End.mul_apply, hg, h]
  simpa using hh

variable [Normal F K] [Algebra K (SeparableClosure F)] [IsScalarTower F K (SeparableClosure F)]

theorem Symmetric.signResidue_eq_one (h : R.Symmetric i) :
    h.signResidue = 1 ↔ R.InertiaSymmetric i := by
  let j := (IsScalarTower.toAlgHom F K (SeparableClosure F)).comp (R.rootField i).val
  let σ := h.choose⁻¹
  let τ := σ.liftNormal (SeparableClosure F)
  have ht : ∀ x, τ (j x) = j (h.reverses.involution x) := by
    intro x
    change τ (algebraMap K (SeparableClosure F) (x : K)) =
      algebraMap K (SeparableClosure F) (σ (x : K))
    rw [← AlgEquiv.restrictNormal_commutes τ, σ.restrict_liftNormal (SeparableClosure F)]
  change h.reverses.involution ∈ inertia F (R.rootField i) ↔ _
  rw [RootCharacter.inertia_iff_lift j h.reverses.involution τ ht]
  constructor
  · rintro ⟨υ, hu, e⟩
    refine ⟨υ, hu, h.reverses.of_eq fun x => ?_⟩
    apply (algebraMap K (SeparableClosure F)).injective
    rw [AlgEquiv.restrictNormal_commutes]
    exact e x
  · rintro ⟨υ, hu, hr⟩
    refine ⟨υ, hu, fun x => ?_⟩
    rw [h.reverses.involution_eq hr]
    exact (AlgEquiv.restrictNormal_commutes υ K (x : K)).symm

open RootCharacter
namespace NormCharacters
variable (N : NormCharacters R) [CharZero F] [IsUltrametricDist K]
  (hK : ∀ z : K, ‖z‖ = spectralNorm F K z)
  {p : ℕ} [Fact p.Prime] (hp : ‖(p : K)‖ < 1) (ho : 2 < p)

include N hK hp ho in
theorem fixed_unit_norm (i : R.Index) (h : R.Symmetric i) (hn : ¬R.InertiaSymmetric i)
    (x : fixedUnits h.signAut) (hu : ‖(x.val : R.rootField i)‖ = 1) :
    x ∈ (relativeNorm h.signAut h.involutive).range := by
  have hn' : h.reverses.involution ∉ inertia F (R.rootField i) :=
    fun he => hn (h.signResidue_eq_one.mp he)
  have : Finite (ResidueField (extensionIntegers F (R.rootField i))) :=
    ResidueField.finite_of_finite (localResidue_finite F)
  let : IsUltrametricDist (R.rootField i) := IsUltrametricDist.subtype _
  have hp' : ‖(p : R.rootField i)‖ < 1 := by
    have he : ‖(p : R.rootField i)‖ = ‖(p : K)‖ :=
      congrArg norm (map_natCast (R.rootField i).val _)
    exact he.trans_lt hp
  have hL (z : R.rootField i) : ‖z‖ = spectralNorm F (R.rootField i) z :=
    (hK z).trans (spectralNorm.eq_of_tower (K := F) (L := K) z).symm
  exact RootCharacter.fixed_unit_norm F hp' ho hL h.reverses.involution h.involutive hn'
    (N.character i h) (N.continuous i h) (N.kernel i h) x hu

include hK hp ho in
theorem ramifiedData_of_signs [CharZero K] (e : ∀ i, N.Extension i) (s : D.Y →+ Additive ℂˣ)
    (a b : ∀ i, (R.rootField i)ˣ) (ε : rationalPoints S.toGrp)
    (ha : ∀ i (h : R.Symmetric i), h.signAut (a i) = -(a i : R.rootField i))
    (hb : ∀ i (h : R.Symmetric i), ((N.roots e s a b).factor i).active (R.value ε i) →
      h.signAut (b i) = -(b i : R.rootField i)) : (N.roots e s a b).RamifiedData ε :=
  N.ramifiedData e s a b ε (N.fixed_unit_norm hK hp ho) ha hb

end NormCharacters
end DiagramRootChart
end Langlands.Endoscopy.Weighted
