import Langlands.AbelianScheme.Tate.InertiaFixedFieldPowerFiltration
import Langlands.AbelianScheme.Tate.UniformFiltrationBaseChange

/-! # The uniform Tate filtration at a semistable field point -/
noncomputable section

open CategoryTheory AlgebraicGeometry ValuativeRel IsLocalRing
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.LocalGalois.SepClosed

namespace Langlands.AbelianScheme.Tate

open PrimeAdic NeronBaseChange
open private absoluteGenericPoint_eq from Langlands.AbelianScheme.Tate.InertiaFixedFieldSpecialization

variable {S : Scheme.{0}} {Ω : Type} [Field Ω] (s : Spec (.of Ω) ⟶ S)
  (fs : ∀ Y : Cover S, Finite (Fiber s Y)) (B : AbelianScheme S)
  (p : ℕ) [Fact p.Prime] (hu : ∀ n : ℕ, IsUnit ((p ^ n : ℕ) : Γ(S, ⊤)))

/-- Uniform filtration for the inverse precomposition loops at a geometric point. -/
def HasPointFiltration {a b : Spec (.of Ω) ≅ Spec (.of Ω)}
    (ha : a.hom ≫ s = s) (hb : b.hom ≫ s = s) (q : ℕ) : Prop :=
  HasUniformTateFiltration
    (monodromyEnd s fs torsionFiniteEtale B p hu (pointPrecompositionAut ha)⁻¹)
    (monodromyEnd s fs torsionFiniteEtale B p hu (pointPrecompositionAut hb)⁻¹) q

omit [Fact p.Prime] in
private theorem affineUnits (M : Type) [Field M] (hp : IsUnit (p : M)) (n : ℕ) :
    IsUnit ((p ^ n : ℕ) : Γ(Spec (.of M), ⊤)) := by
  simpa using (hp.pow n).map (Scheme.ΓSpecIso (CommRingCat.of M)).inv.hom

variable (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra L Ω] [IsSepClosure L Ω] [IsAlgClosed Ω]

local notation "E" => absoluteInertiaFixedField L Ω
local notation "W" => absoluteInertiaFixedFieldIntegers L Ω
local notation "t" => Spec.algebraMap E Ω ≫ Spec.algebraMap L E
local notation "ft" => geometricFiberFinite t
local notation "loop[" g "]" => fieldPointGaloisActionAt (𝟙 _) (absoluteGenericPoint_eq L Ω) ft g
local notation "sp[" g "]" => Spec.map (CommRingCat.ofHom (RingEquiv.toRingHom (AlgEquiv.toRingEquiv g)))

set_option maxHeartbeats 850000 in
/-- A semistable field point supplies an inertia element giving the point
filtration for every positive arithmetic residue power. The automorphisms
are specified by their inverses on spectra. -/
theorem exists_semistablePointFiltration (f : Spec (.of L) ⟶ S) (hf : Spec.algebraMap L Ω ≫ f = s)
    (N : NeronModel 𝒪[L] L ((AbelianScheme.baseChange f).obj B))
    (hN : N.HasGeometricSemiabelianReduction) (hp : IsUnit (p : 𝒪[L])) :
    ∃ τ : absoluteInertia L Ω, ∀ (σ : Gal(Ω/L)) (m : ℕ), 0 < m → IsArithmeticResiduePower L Ω σ m →
      ∀ (a b : Spec (.of Ω) ≅ Spec (.of Ω)) (ha : a.hom ≫ s = s) (hb : b.hom ≫ s = s),
        sp[σ] = a.inv → sp[τ.val] = b.inv → HasPointFiltration s fs B p hu ha hb (Nat.card 𝓀[L] ^ m) := by
  have hpL : IsUnit (p : L) := by simpa using hp.map (algebraMap 𝒪[L] L)
  have hpE : IsUnit (p : E) := by simpa using hpL.map (algebraMap L E)
  have hpW : IsUnit (p : W) := by simpa using hp.map (algebraMap 𝒪[L] W)
  have hc : (ringChar 𝓀[L]).Coprime p := by
    refine (FiniteField.ringChar_prime (k := 𝓀[L])).coprime_iff_not_dvd.mpr fun hd => ?_
    have hp' : (p : 𝓀[L]) ≠ 0 := by simpa using (hp.map (residue 𝒪[L])).ne_zero
    exact hp' ((CharP.cast_eq_zero_iff 𝓀[L] (ringChar 𝓀[L]) p).mpr hd)
  have ht : t ≫ f = s := by rw [← absoluteGenericPoint_eq L Ω, Category.comp_id, hf]
  obtain ⟨τ, hτ⟩ := exists_uniformTateFiltration L Ω p (affineUnits p L hpL)
    (affineUnits p E hpE) N hpW hc hN
  refine ⟨τ, fun σ m hm hσ a b ha hb hσa hτb => ?_⟩
  have hg := fundamentalGroupMap_fieldPointGaloisActionAt_inv f t (absoluteGenericPoint_eq L Ω)
    s ht ft fs σ ha hσa
  have hk := fundamentalGroupMap_fieldPointGaloisActionAt_inv f t (absoluteGenericPoint_eq L Ω)
    s ht ft fs τ.val hb hτb
  exact hasUniformTateFiltration_of_baseChange f t s ht ft fs torsionFiniteEtale B p hu
    (affineUnits p L hpL) (pointPrecompositionAut ha)⁻¹ (pointPrecompositionAut hb)⁻¹
    (loop[σ]) (loop[τ.val]) (q := Nat.card 𝓀[L] ^ m) (r := 1) Nat.one_pos
    (by rw [pow_one]; exact hg) hk (by rw [pow_one]; exact hτ σ m hm hσ)

omit [IsAlgClosed Ω] in
/-- The power on the first operator can be absorbed into the filtration exponent. -/
theorem HasPointFiltration.of_pow {a a' b : Spec (.of Ω) ≅ Spec (.of Ω)}
    (ha : a.hom ≫ s = s) (ha' : a'.hom ≫ s = s) (hb : b.hom ≫ s = s) {d q : ℕ} (hd : 0 < d)
    (he : pointPrecompositionAut (hs := fs) ha' = pointPrecompositionAut ha ^ d)
    (hf : HasPointFiltration s fs B p hu ha' hb (q ^ d)) : HasPointFiltration s fs B p hu ha hb q := by
  unfold HasPointFiltration at hf ⊢
  rw [he, ← inv_pow, _root_.map_pow] at hf
  exact hf.of_equiv_pow hd (LinearEquiv.refl _ _) (fun _ => rfl) (fun _ => rfl)

end Langlands.AbelianScheme.Tate
