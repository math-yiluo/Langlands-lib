import Langlands.Endoscopy.Weighted.RootOrbitUnits
import Langlands.GroupScheme.Rational.LocalTorusH1FinitenessProof
import Langlands.Algebra.BrauerComparison.SeparableRestriction

/-! # Hilbert 90 on the units of a root orbit -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Weighted.RootOrbitUnits
open TwistedConjugacy GroupScheme GroupScheme.GaloisPoint

variable {F L Ω : Type} [Field F] [Field L] [Field Ω] [Algebra F L] [Algebra F Ω]
  (z : Cocycle Gal(Ω/F) (RootOrbitUnits F L Ω))

/-- Transport a unit by the Galois action twisted by the inverse cocycle. -/
def transport (a : Ωˣ) (σ : Gal(Ω/F)) (i : L →ₐ[F] Ω) : Ωˣ :=
  Units.map σ.toMonoidHom a / coord (z.val σ) i

theorem transport_mul (a : Ωˣ) (σ τ : Gal(Ω/F)) (i : L →ₐ[F] Ω) :
    transport z a (σ * τ) (σ.toAlgHom.comp i) =
      transport z (transport z a τ i) σ (σ.toAlgHom.comp i) := by
  have he : coord (σ • z.val τ) (σ.toAlgHom.comp i) =
      Units.map σ.toMonoidHom (coord (z.val τ) i) := Units.ext (coord_smul_comp σ _ i)
  unfold transport
  rw [z.property, map_mul, Pi.mul_apply, he, map_div]
  simp only [div_eq_mul_inv, mul_inv]
  change Units.map σ.toMonoidHom (Units.map τ.toMonoidHom a) * _ = _
  ac_rfl

variable [Algebra L Ω] [IsScalarTower F L Ω]
local notation "ι" => base F L Ω

private theorem restrict_base (τ : Gal(Ω/L)) : (τ.restrictScalars F).toAlgHom.comp ι = ι :=
  AlgHom.ext fun x => τ.commutes x

private theorem solve_base [IsGalois L Ω] (hz : IsLocallyConstant z.val) :
    ∃ a : Ωˣ, ∀ τ : Gal(Ω/L), transport z a (τ.restrictScalars F) ι = a := by
  let G := (Gm (Spec (CommRingCat.of L))).toGrp
  let e := Gm.affineUnitsEquiv (CommRingCat.of L) (CommAlgCat.of L Ω)
  let d := fun τ : Gal(Ω/L) => e.symm (coord (z.val (τ.restrictScalars F)) ι)
  have hd (σ τ : Gal(Ω/L)) : d (σ * τ) = d σ * conjugate L Ω G σ (d τ) := by
    apply e.injective
    have hs := gm_units_conjugate L Ω σ (d τ)
    rw [map_mul, hs]
    simp only [d, e, MulEquiv.apply_symm_apply]
    rw [show (σ * τ).restrictScalars F = σ.restrictScalars F * τ.restrictScalars F from rfl,
      z.property, map_mul, Pi.mul_apply]
    congr 1
    apply Units.ext
    have h := coord_smul_comp (σ.restrictScalars F) (z.val (τ.restrictScalars F)) ι
    rw [restrict_base] at h
    exact h
  have hlc : IsLocallyConstant d :=
    (hz.comp_continuous (BrauerComparison.krullRestrictScalars F L Ω).continuous).comp
      (fun b => e.symm (coord b ι))
  have h1 : d 1 = 1 := by
    apply mul_left_cancel (a := d 1)
    simpa only [one_mul, conjugate_one, mul_one] using (hd 1 1).symm
  obtain ⟨E, hE, hsub⟩ := (krullTopology_mem_nhds_one_iff L Ω _).mp
    ((hlc.isOpen_fiber 1).mem_nhds h1)
  obtain ⟨b, hb⟩ := GroupScheme.TorusH1.split_coboundary_of_finite G isSplitTorus_gm d hd
    ⟨E, hE, fun _ hσ => hsub hσ⟩
  refine ⟨e b, fun τ => ?_⟩
  have he := congrArg e (hb τ)
  rw [map_mul, map_inv, gm_units_conjugate] at he
  simp only [d, e, MulEquiv.apply_symm_apply] at he
  rw [transport, he]
  change Units.map τ.toMonoidHom (e b) / ((e b)⁻¹ * Units.map τ.toMonoidHom (e b)) = _
  simp [div_eq_mul_inv, mul_comm, mul_left_comm]

theorem exists_section [Normal F Ω] [IsGalois L Ω] (hz : IsLocallyConstant z.val) :
    ∃ a : Ωˣ, ∃ b : RootOrbitUnits F L Ω, ∀ σ : Gal(Ω/F),
      coord b (σ.toAlgHom.comp ι) = transport z a σ (σ.toAlgHom.comp ι) := by
  obtain ⟨a, ha⟩ := solve_base z hz
  choose g hg using (exists_move (F := F) (L := L) (Ω := Ω))
  refine ⟨a, coord.symm (fun i => transport z a (g i) i), fun σ => ?_⟩
  let ρ := g (σ.toAlgHom.comp ι)
  have hρ : ρ.toAlgHom.comp ι = σ.toAlgHom.comp ι := hg _
  let τ : Gal(Ω/L) := AlgEquiv.ofRingEquiv (f := (ρ⁻¹ * σ).toRingEquiv) fun x => by
    change ρ.symm (σ (ι x)) = ι x
    exact ρ.symm_apply_eq.mpr (congrArg (fun j : L →ₐ[F] Ω => j x) hρ.symm)
  have hτ : ρ * τ.restrictScalars F = σ := by
    change ρ * (ρ⁻¹ * σ) = σ
    group
  have he := transport_mul z a ρ (τ.restrictScalars F) ι
  rw [hτ, hρ, ha] at he
  rw [MulEquiv.apply_symm_apply]
  exact he.symm

/-- A locally constant cocycle with values in the orbit units is a coboundary. -/
theorem hilbert90 [Normal F Ω] [IsGalois L Ω] (hz : IsLocallyConstant z.val) :
    ∃ b : RootOrbitUnits F L Ω, ∀ σ, z.val σ = b⁻¹ * σ • b := by
  obtain ⟨a, b, hb⟩ := exists_section z hz
  refine ⟨b, fun σ => ?_⟩
  apply ext
  intro i
  obtain ⟨τ, rfl⟩ := exists_move i
  let ρ := σ⁻¹ * τ
  have he : τ = σ * ρ := (mul_inv_cancel_left σ τ).symm
  rw [he, map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, hb,
    show (σ * ρ).toAlgHom.comp ι = σ.toAlgHom.comp (ρ.toAlgHom.comp ι) from rfl,
    transport_mul, ← hb]
  have hg : coord (σ • b) (σ.toAlgHom.comp (ρ.toAlgHom.comp ι)) =
      Units.map σ.toMonoidHom (coord b (ρ.toAlgHom.comp ι)) := Units.ext (coord_smul_comp σ b _)
  rw [hg, transport, inv_div, div_mul_cancel]

end Langlands.Endoscopy.Weighted.RootOrbitUnits
