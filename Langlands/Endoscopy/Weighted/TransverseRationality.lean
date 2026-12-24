import Langlands.Endoscopy.Weighted.TransverseOrders
import Langlands.Endoscopy.Weighted.AuxiliaryWeyl

/-! # The transverse root for the twisted Galois action -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Nonstandard Langlands.Ngo.Nonstandard

universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

variable {F : Type u} [Field F] {D : BasedDatum} {Γ : Type v} [Group Γ]
  {σ : Γ →* D.datum.Aut} {M : Set D.I} {i : D.I}
  {Z : ToralPoint D (SeparableClosure F)}
local notation "K" => SeparableClosure F

/-- A root datum action over a single Galois element, correcting the
given action by the Levi Weyl group to preserve a toral representative. -/
structure ToralPoint.GaloisCorrection (Z : ToralPoint D K) (M : Set D.I)
    (a : D.datum.Aut) (τ : Gal(K/F)) (θ : D.datum.Aut) : Prop where
  weyl : θ.weightEquiv * a.weightEquiv⁻¹ ∈ leviWeyl D M
  values (x : D.X) : Z (θ.weightEquiv x) = τ (Z x)

namespace ToralPoint.GaloisCorrection

variable {a θ : D.datum.Aut} {τ : Gal(SeparableClosure F/F)}

theorem lift {w : D.X ≃ₗ[ℤ] D.X} (hw : w ∈ leviWeyl D M)
    (hv : ∀ x, Z ((w * a.weightEquiv) x) = τ (Z x)) :
    ∃ θ, GaloisCorrection Z M a τ θ ∧ θ.weightEquiv = w * a.weightEquiv := by
  have hm := leviWeyl_le M hw
  rw [leviWeyl_univ] at hm
  obtain ⟨e, he⟩ := hm
  have he' : e.val.weightEquiv = w := he
  have hl : (e.val * a).weightEquiv = w * a.weightEquiv :=
    ((RootPairing.Equiv.weightHom D.datum).map_mul e.val a).trans
      (congrArg (· * a.weightEquiv) he')
  refine ⟨e.val * a, ⟨?_, ?_⟩, hl⟩
  · rw [hl, mul_inv_cancel_right]
    exact hw
  · rw [hl]
    exact hv

theorem cut_fixed {g : Γ} (hc : GaloisCorrection Z M (σ g) τ θ)
    (z : D.X →ₗ[ℤ] ℤ) (hg : ∀ x, z ((σ g).weightEquiv x) = z x)
    (hm : ∀ j ∈ M, z (D.datum.root j) = 0) (x : D.X) : z (θ.weightEquiv x) = z x := by
  have h := leviWeyl_fixes hc.weyl z hm ((σ g).weightEquiv x)
  rw [LinearEquiv.mul_apply, LinearEquiv.coe_inv, LinearEquiv.symm_apply_apply, hg] at h
  exact h

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem index_fixed {g : Γ} (hc : GaloisCorrection Z M (σ g) τ θ)
    (hm : InvariantCut σ M) (ht : Transverse F Z M i) : θ.indexEquiv i = i := by
  obtain ⟨z, hz, hM⟩ := hm
  have hr : θ.weightEquiv (D.datum.root i) = D.datum.root (θ.indexEquiv i) :=
    RootPairing.Hom.root_weightMap_apply _ _ _ _
  have hi : z (D.datum.root i) ≠ 0 := fun he => ht.outside ((hM i).mpr he)
  have he := hc.cut_fixed z (hz g) (fun j hj => (hM j).mp hj) (D.datum.root i)
  rw [hr] at he
  have hj : θ.indexEquiv i ∉ M := fun h => hi (he.symm.trans ((hM _).mp h))
  have hneg : θ.indexEquiv i ≠ D.datum.reflectionPerm i i := by
    intro h
    rw [h, D.datum.root_reflectionPerm, D.datum.reflection_apply_self, map_neg] at he
    exact hi (by omega)
  by_contra hne
  have hzero := ht.unit _ hj hne hneg
  rw [← hr, hc.values, LocalField.algebraicExtensionAddValuation_invariant, ht.simple] at hzero
  exact one_ne_zero hzero

theorem root_fixed {g : Γ} (hc : GaloisCorrection Z M (σ g) τ θ)
    (hm : InvariantCut σ M) (ht : Transverse F Z M i) :
    θ.weightEquiv (D.datum.root i) = D.datum.root i := by
  conv => rhs; rw [← hc.index_fixed hm ht]
  exact RootPairing.Hom.root_weightMap_apply _ _ _ _

theorem coroot_fixed {g : Γ} (hc : GaloisCorrection Z M (σ g) τ θ)
    (hm : InvariantCut σ M) (ht : Transverse F Z M i) :
    θ.coweightEquiv (D.datum.coroot i) = D.datum.coroot i := by
  rw [RootPairing.Equiv.coweightEquiv_apply, RootPairing.Hom.coroot_coweightMap_apply]
  have h : θ.indexEquiv.symm i = i := θ.indexEquiv.symm_apply_eq.mpr (hc.index_fixed hm ht).symm
  rw [h]

end ToralPoint.GaloisCorrection

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem ToralChart.transverse_fixed {π : Gal(K/F) →* Γ}
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {e : D.X ≃ₗ[ℤ] geometricCharacters T} (he : ToralChart M σ π Z e)
    (hm : InvariantCut σ M) (ht : ToralPoint.Transverse F Z M i) (τ : Gal(K/F)) :
    latticeAction e τ (D.datum.root i) = D.datum.root i := by
  obtain ⟨⟨w, hw, h⟩, hv⟩ := he τ
  rw [h] at hv ⊢
  obtain ⟨θ, hc, hθ⟩ := ToralPoint.GaloisCorrection.lift (a := σ (π τ)) (Z := Z)
    (τ := τ) hw hv
  rw [← hθ]
  exact hc.root_fixed hm ht

theorem ToralChart.transverse_character {π : Gal(K/F) →* Γ}
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {e : D.X ≃ₗ[ℤ] geometricCharacters T} (he : ToralChart M σ π Z e)
    (hm : InvariantCut σ M) (ht : ToralPoint.Transverse F Z M i) (τ : Gal(K/F)) :
    characterLattice.galoisRepresentation F K T τ (e (D.datum.root i)) =
      e (D.datum.root i) :=
  e.symm_apply_eq.mp (he.transverse_fixed hm ht τ)

variable [Finite Γ] {π : UnramifiedQuotient F Γ} {b : RegularParameter π σ M}

theorem RegularParameter.exists_correction (hz : toralOrbit M Z = b.val) (τ : Gal(K/F)) :
    ∃ θ, ToralPoint.GaloisCorrection Z M (σ (π.proj τ)) τ θ := by
  obtain ⟨w, hw, he⟩ := toralOrbit_eq_iff.mp ((b.property.2 τ Z hz).trans hz.symm)
  let r := (σ (π.proj τ)).weightEquiv
  have hv (x : D.X) : Z ((w * r) x) = τ (Z x) := by
    have h := LinearMap.congr_fun he ((w * r) x)
    change τ (Z (r.symm (w.symm ((w * r) x)))) = Z ((w * r) x) at h
    rw [LinearEquiv.mul_apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at h
    exact h.symm
  obtain ⟨θ, hc, _⟩ := ToralPoint.GaloisCorrection.lift (a := σ (π.proj τ)) (Z := Z)
    (τ := τ) hw hv
  exact ⟨θ, hc⟩

theorem RegularParameter.transverse_value (hz : toralOrbit M Z = b.val)
    (hm : InvariantCut σ M) (ht : ToralPoint.Transverse F Z M i) :
    ∃ x : F, algebraMap F K x = Z (D.datum.root i) ∧ FML.ord F x = 1 := by
  have hr : Z (D.datum.root i) ∈ Set.range (algebraMap F K) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro τ
    obtain ⟨θ, hc⟩ := RegularParameter.exists_correction hz τ
    rw [← hc.values, hc.root_fixed hm ht]
  obtain ⟨x, hx⟩ := hr
  have hval := ht.simple
  rw [← hx] at hval
  have h0 : x ≠ 0 := by
    intro h
    rw [h, map_zero, AddValuation.map_zero] at hval
    simp at hval
  obtain ⟨n, hn⟩ : ∃ n : ℤ, FML.ord F x = (n : WithTop ℤ) := ⟨_, FML.ord_of_ne_zero F h0⟩
  rw [LocalField.algebraicExtensionAddValuation_base_of_ord_eq F K hn,
    ← WithTop.coe_one, WithTop.coe_inj] at hval
  have hn' : n = 1 := by exact_mod_cast hval
  exact ⟨x, hx, by rw [hn, hn', WithTop.coe_one]⟩

theorem RootInduction.transverse_value_of_orders {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    (E : RootInduction ρ σ S M) {b' : RegularParameter π ρ S}
    (p : ℕ) [Fact p.Prime] [CharP F p] (hw : ¬ p ∣ Nat.card D.datum.weylGroup)
    (hz : toralOrbit S Z = b'.val) (hb : b'.Integral) (hm : InvariantCut σ M)
    (ho : ToralPoint.TransverseOrders F Z M) :
    ∃ i ∉ M, ToralPoint.Transverse F Z S i ∧
      ∃ x : F, algebraMap F K x = Z (D.datum.root i) ∧ FML.ord F x = 1 := by
  obtain ⟨i, hi, ht⟩ := E.transverse_of_orders p hw hz hb ho
  exact ⟨i, hi, ht, RegularParameter.transverse_value (E.projects b' Z hz) hm
    (ht.mono E.subset hi)⟩

end Langlands.Endoscopy.Weighted
