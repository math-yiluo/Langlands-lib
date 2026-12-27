import Langlands.Endoscopy.Weighted.RootPairSquare
import Langlands.Endoscopy.Weighted.DecomposedCharacter

/-! # The ordinary character on classes lifted by one coroot -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Langlands.Ngo
open GroupScheme.TorusPointsTensorGalois Nonstandard Langlands.Ngo.Nonstandard
open LocalDuality GeometricLie Multiplicative Representation InducedDiagramProof
open scoped CategoryTheory.MonObj

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

open private RootInduction.lift_weyl from Langlands.Endoscopy.Weighted.InducedCharacterProof

variable {D : BasedDatum} {Γ Δ : Type*} [Group Γ] [Group Δ] {ρ σ : Γ →* D.datum.Aut}
  {S M : Set D.I} {i : D.I} (E : RootInduction ρ σ S M) (f : Δ →* Γ)
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Finite Δ] {π : UnramifiedQuotient F Δ} {Z : ToralPoint D (SeparableClosure F)}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D}
local notation "Ω" => SeparableClosure F

namespace LocalLieFamily.OrdinaryChart
variable {act : Δ →* D.datum.Aut} {C : LocalLevi π act M} {U : LocalLieFamily C e}
  {b : RegularParameter π act M}

/-- Coinvariant represented by a multiple of one transported coroot. -/
def corootClass (A : U.OrdinaryChart b Z) (i : D.I) (m : ℤ) :
    Coinvariants (torusAction F Ω A.T) :=
  Coinvariants.mk (torusAction F Ω A.T) (A.cocharacters (m • D.datum.coroot i))

theorem Evaluates.of_corootClass {A : U.OrdinaryChart b Z} {w : (U.family.data b).C → ℂ}
    {χ : D.Y → ℂ} (h : A.Evaluates w χ) {c : (U.family.data b).C} {m : ℤ}
    (hc : A.corootClass i m = A.index c) : w c = χ (m • D.datum.coroot i) := by
  obtain ⟨κ, rfl, hk⟩ := h
  exact (classWeight_of_lift (F := F) (K := Ω) (T := A.T) (M := C.M) (x := U.y b)
    (j := A.j) (hj := A.hj) (A := (U.orbit b).A) (d := A.d) κ⁻¹ c
    (A.cocharacters (m • D.datum.coroot i)) hc).trans (hk _)

end LocalLieFamily.OrdinaryChart

namespace RootInduction

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem kappa_correction {τ : Gal(Ω/F)} {θ : D.datum.Aut} {g : Γ}
    (hc : ToralPoint.GaloisCorrection Z S (ρ g) τ θ) (i : D.I) :
    E.κ (ofAdd (D.datum.coroot (θ.indexEquiv i))) = E.κ (ofAdd (D.datum.coroot i)) := by
  obtain ⟨a, ha, hk⟩ := RootInduction.lift_weyl E hc.weyl
  let r := a * ρ g
  have hv : dualAction D r E.κ = E.κ := by
    unfold r
    rw [map_mul, MulAut.mul_apply,
      show dualAction D (ρ g) E.κ = E.κ from E.fixed _, hk]
  have he : r.weightEquiv = θ.weightEquiv := by
    refine ((RootPairing.Equiv.weightHom D.datum).map_mul a (ρ g)).trans ?_
    change a.weightEquiv * (ρ g).weightEquiv = θ.weightEquiv
    rw [ha, inv_mul_cancel_right]
  have hi : r.indexEquiv i = θ.indexEquiv i := by
    apply D.datum.root.injective
    have h₁ : r.weightEquiv (D.datum.root i) = D.datum.root (r.indexEquiv i) :=
      RootPairing.Hom.root_weightMap_apply _ _ i r.toHom
    rw [← h₁, he]
    exact RootPairing.Hom.root_weightMap_apply _ _ _ _
  have h := DFunLike.congr_fun hv (ofAdd (D.datum.coroot (r.indexEquiv i)))
  have hh : r.coweightEquiv (D.datum.coroot (r.indexEquiv i)) = D.datum.coroot i := by
    change r.coweightMap _ = _
    rw [RootPairing.Hom.coroot_coweightMap_apply, _root_.Equiv.symm_apply_apply]
  rw [dualAction_apply, hh, hi] at h
  exact h.symm

variable {b : RegularParameter π (ρ.comp f) S} {d : ℝ} {n : ℤ}

theorem kappa_of_nonsquare (hz : toralOrbit S Z = b.val) (hi : i ∉ S)
    (ht : ToralPoint.OnePair F Z M i d) (r : ToralPoint.RootSquare F Z i n)
    (hr : ¬ IsSquare r.value) : E.κ (ofAdd (D.datum.coroot i)) = -1 := by
  rw [r.isSquare_iff, not_forall] at hr
  obtain ⟨τ, hn⟩ := hr
  obtain ⟨θ, hc⟩ := RegularParameter.exists_correction hz τ
  have hc' : ToralPoint.GaloisCorrection Z M (ρ (f (π.proj τ))) τ θ :=
    ⟨leviWeyl_mono E.subset hc.weyl, hc.values⟩
  have hneg : θ.indexEquiv i = D.datum.reflectionPerm i i := by
    apply (hc'.index_pair (fun j hj k hk => (E.levi_reflects j hj k).mpr hk)
      ((levi_stable E _ _).mpr ht.mem) ht).resolve_left
    intro he
    have hx : θ.weightEquiv (D.datum.root i) = D.datum.root (θ.indexEquiv i) :=
      RootPairing.Hom.root_weightMap_apply _ _ _ _
    exact hn (by rw [← hc.values, hx, he])
  have hk := E.kappa_correction (g := f (π.proj τ)) hc i
  rw [hneg, D.datum.coroot_reflectionPerm, D.datum.coreflection_apply_self, ofAdd_neg,
    map_inv] at hk
  have hs : (E.κ (ofAdd (D.datum.coroot i)) : ℂ) ^ 2 = 1 := by
    have he := inv_mul_cancel (E.κ (ofAdd (D.datum.coroot i)))
    rw [hk] at he
    rw [pow_two, ← Units.val_mul, he, Units.val_one]
  exact Units.val_eq_neg_one.mp ((sq_eq_one_iff.mp hs).resolve_left
    (fun h => hi ((E.roots i).mpr ⟨ht.mem, Units.ext h⟩)))

variable {C : LocalLevi π (σ.comp f) M} (U : LocalLieFamily C e)
  (A : U.OrdinaryChart (E.localImage f b) Z) {c : (U.family.data (E.localImage f b)).C}
  {m : ℤ}

theorem local_character_coroot (hz : toralOrbit S Z = b.val)
    (hc : A.corootClass i m = A.index c) :
    (E.local_character f U b).choose c = ((E.κ (ofAdd (D.datum.coroot i)))⁻¹ : ℂˣ).val ^ m := by
  rw [LocalLieFamily.OrdinaryChart.Evaluates.of_corootClass
    (((E.local_character f U b).choose_spec Z hz).2 A) hc]
  change ((E.κ (ofAdd (m • D.datum.coroot i)))⁻¹ : ℂˣ).val = _
  rw [ofAdd_zsmul, map_zpow, ← inv_zpow, Units.val_zpow_eq_zpow_val]

theorem local_character_internal (hz : toralOrbit S Z = b.val) (hi : i ∈ S)
    (hc : A.corootClass i m = A.index c) : (E.local_character f U b).choose c = 1 := by
  rw [E.local_character_coroot f U A hz hc, ((E.roots i).mp hi).2, inv_one, Units.val_one,
    one_zpow]

theorem local_character_nonsquare (hz : toralOrbit S Z = b.val) (hi : i ∉ S)
    (ht : ToralPoint.OnePair F Z M i d) (r : ToralPoint.RootSquare F Z i n)
    (hr : ¬ IsSquare r.value) (hc : A.corootClass i m = A.index c) :
    (E.local_character f U b).choose c = (-1 : ℂ) ^ m := by
  rw [E.local_character_coroot f U A hz hc, E.kappa_of_nonsquare f hz hi ht r hr]
  simp

end RootInduction
end Langlands.Endoscopy.Weighted
