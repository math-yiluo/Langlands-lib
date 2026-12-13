import Langlands.Covering.KazhdanPatterson.KPAdelicTorusMaximalAbelianStatement
import Langlands.Covering.KazhdanPatterson.KPAdelicTorusCommutator
import Langlands.Covering.KazhdanPatterson.KPIdelicTorusIsotropy
import Langlands.ClassFieldTheory.Global.Artin.IdeleComparison

/-! # Maximal abelianness of the Kazhdan–Patterson adelic torus subgroup -/

noncomputable section

open Langlands.ClassFieldTheory.Global.Artin (nyllIdeleEquiv nyllIdeleEquiv_principalIdele)

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open NumberField KTheory
open Langlands.Global (AdelicGL RationalGL Ideles)

attribute [local instance] trivialCoefficientAction

universe u

variable {K : Type u} [Field K] [NumberField K]

private theorem mem_torusScalarPowerSubgroup_piCongr_iff {U V : Type*}
    [CommGroup U] [CommGroup V] (e : U ≃* V) (c : ℤ) (n r : ℕ) (t : Fin r → U) :
    (fun i => e (t i)) ∈ torusScalarPowerSubgroup c n r ↔
      t ∈ torusScalarPowerSubgroup c n r := by
  let m := (r : ℤ) - 1 + 2 * r * c
  change (∃ δ : V, (∃ a : V, a ^ n = δ ^ m) ∧ ∀ i, ∃ b : V, b ^ n = e (t i) / δ) ↔
    ∃ δ : U, (∃ a : U, a ^ n = δ ^ m) ∧ ∀ i, ∃ b : U, b ^ n = t i / δ
  simp only [e.surjective.exists, ← map_pow, ← map_zpow, ← map_div, e.injective.eq_iff]

private theorem rational_diagonal_eq_kpIdelicDiagonal (r : ℕ) (t : Fin r → Kˣ) :
    AdelicGL.rational K r (GroupScheme.GeneralLinear.diagonalMatrixUnits K t) =
      kpIdelicDiagonal K r (kpPrincipalIdeleTuple K r t) := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  change algebraMap K (AdeleRing (𝓞 K) K) (Matrix.diagonal (fun a => (t a : K)) i j) =
    Matrix.diagonal (fun a =>
      (nyllIdeleEquiv (IdeleGroup.principalIdele K (t a))).val) i j
  simp only [nyllIdeleEquiv_principalIdele]
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    rfl
  · rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij, map_zero]

private theorem kpAdelicTorusMaximalAbelian_of_commutator {n r : ℕ} [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
    (D : RestrictedProductCocycleData (adelicTameLinearLevel
      (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces n) r) (rootsOfUnity n K))
    (σ : RationalGL K r →* D.cocycle.Extension)
    (hσ : ∀ g, kpNumberFieldAdelicProjection D (σ g) = AdelicGL.rational K r g)
    (H : IdeleGroup K →* IdeleGroup K →* rootsOfUnity n K)
    (hH : H = ideleHilbertPairing hζ ∨ H = (ideleHilbertPairing hζ)⁻¹)
    (hcomm : ∀ {x y : D.cocycle.Extension} {t w : Fin r → IdeleGroup K},
      kpNumberFieldAdelicProjection D x = kpIdelicDiagonal K r t →
      kpNumberFieldAdelicProjection D y = kpIdelicDiagonal K r w →
      (Commute x y ↔ torusCommutatorPairing H c t w = 1)) :
    (GroupScheme.GeneralLinear.diagonalMatrixUnits (AdeleRing (𝓞 K) K) :
        (Fin r → Ideles K) →* AdelicGL K r).range.comap (kpNumberFieldAdelicProjection D) ⊓
      Subgroup.centralizer
        (((σ.comp (GroupScheme.GeneralLinear.diagonalMatrixUnits K)).range ⊔
          kpPowerCenterPreimage D c : Subgroup D.cocycle.Extension) : Set D.cocycle.Extension) =
      (σ.comp (GroupScheme.GeneralLinear.diagonalMatrixUnits K)).range ⊔
        kpPowerCenterPreimage D c := by
  let π := kpNumberFieldAdelicProjection D
  let S := (σ.comp (GroupScheme.GeneralLinear.diagonalMatrixUnits K)).range ⊔
    kpPowerCenterPreimage D c
  let Q := kpIdelicTorusSubgroup K n r c
  let δ := kpIdelicDiagonal K r
  let diag : (Fin r → Ideles K) →* AdelicGL K r :=
    GroupScheme.GeneralLinear.diagonalMatrixUnits (AdeleRing (𝓞 K) K)
  let e : (Fin r → IdeleGroup K) ≃* (Fin r → Ideles K) :=
    MulEquiv.piCongrRight fun _ => nyllIdeleEquiv
  have hdiag : δ = diag.comp e.toMonoidHom := rfl
  have hscalar : (torusScalarPowerSubgroup (U := IdeleGroup K) c n r).map e.toMonoidHom =
      torusScalarPowerSubgroup (U := Ideles K) c n r := by
    ext t
    obtain ⟨w, rfl⟩ := e.surjective t
    rw [Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply]
    exact (mem_torusScalarPowerSubgroup_piCongr_iff nyllIdeleEquiv c n r w).symm
  have hrat :
      π.comp (σ.comp (GroupScheme.GeneralLinear.diagonalMatrixUnits K)) =
        δ.comp (kpPrincipalIdeleTuple K r) := by
    apply MonoidHom.ext
    intro t
    change kpNumberFieldAdelicProjection D (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K t)) =
      kpIdelicDiagonal K r (kpPrincipalIdeleTuple K r t)
    rw [hσ, rational_diagonal_eq_kpIdelicDiagonal]
  have hsurj : Function.Surjective π := kpNumberFieldAdelicProjection_surjective D
  have himage : S.map π = Q.map δ := by
    change ((σ.comp (GroupScheme.GeneralLinear.diagonalMatrixUnits K)).range ⊔
        kpPowerCenterPreimage D c).map π =
      ((kpPrincipalIdeleTuple K r).range ⊔ torusScalarPowerSubgroup c n r).map δ
    rw [Subgroup.map_sup, Subgroup.map_sup, MonoidHom.map_range, MonoidHom.map_range, hrat]
    congr 1
    change ((kpPowerCenterImage K r n c).comap π).map π = _
    rw [Subgroup.map_comap_eq_self_of_surjective hsurj]
    change (torusScalarPowerSubgroup (U := Ideles K) c n r).map diag =
      (torusScalarPowerSubgroup (U := IdeleGroup K) c n r).map δ
    rw [hdiag, ← Subgroup.map_map, hscalar]
  have hkernel : π.ker ≤ S := by
    intro x hx
    apply Subgroup.mem_sup_right
    rw [(kpNumberFieldAdelicProjection_eq_one_iff D x).mp hx]
    exact inl_mem_kpPowerCenterPreimage D c x.left
  have hS : S = (Q.map δ).comap π := by
    rw [← himage, Subgroup.comap_map_eq_self hkernel]
  have hmem {y : D.cocycle.Extension} : y ∈ S ↔ π y ∈ Q.map δ := by rw [hS]; rfl
  change diag.range.comap π ⊓ Subgroup.centralizer (S : Set D.cocycle.Extension) = S
  ext x
  change (π x ∈ diag.range ∧ x ∈ Subgroup.centralizer (S : Set D.cocycle.Extension)) ↔ x ∈ S
  constructor
  · rintro ⟨⟨a, ha⟩, hx⟩
    obtain ⟨t, rfl⟩ := e.surjective a
    have ht : π x = δ t := ha.symm
    apply hmem.mpr
    refine ⟨t, (mem_kpIdelicTorusSubgroup_iff_forall hζ c H hH t).mpr ?_, ht.symm⟩
    intro w hw
    obtain ⟨y, hy⟩ := hsurj (δ w)
    have hyS : y ∈ S := hmem.mpr ⟨w, hw, hy.symm⟩
    exact (hcomm ht hy).mp (Subgroup.mem_centralizer_iff.mp hx y hyS).symm
  · intro hx
    obtain ⟨t, ht, htx⟩ := hmem.mp hx
    refine ⟨⟨e t, htx⟩, Subgroup.mem_centralizer_iff.mpr ?_⟩
    intro y hy
    obtain ⟨w, hw, hwy⟩ := hmem.mp hy
    exact ((hcomm htx.symm hwy.symm).mpr
      ((mem_kpIdelicTorusSubgroup_iff_forall hζ c H hH t).mp ht w hw)).symm.eq

/-- Kazhdan–Patterson, Lemma II.1.1, for both Hilbert symbol conventions. -/
theorem kpAdelicTorusMaximalAbelian : KPAdelicTorusMaximalAbelianStatement.{u} := by
  constructor
  · intro K _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor
    let D := kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
    let σ := kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor
    apply kpAdelicTorusMaximalAbelian_of_commutator hζ c D σ
      (kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (ideleHilbertPairing hζ) (Or.inl rfl)
    intro x y t w hx hy
    exact kpIdelicDiagonal_commute_iff hζ c D hc ρ s
      (kpNumberFieldPlacePairing hζ) (ideleHilbertPairing hζ)
      (Or.inl ⟨rfl, rfl⟩) (fun _ => rfl) hcoeff hx hy
  · intro K _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor
    let D := WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
    let σ := WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor
    apply kpAdelicTorusMaximalAbelian_of_commutator hζ c D σ
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (ideleHilbertPairing hζ)⁻¹ (Or.inr rfl)
    intro x y t w hx hy
    exact kpIdelicDiagonal_commute_iff hζ c D hc ρ s
      (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ) (ideleHilbertPairing hζ)⁻¹
      (Or.inr ⟨rfl, rfl⟩) (fun _ => rfl) hcoeff hx hy

end Langlands.KazhdanPatterson
