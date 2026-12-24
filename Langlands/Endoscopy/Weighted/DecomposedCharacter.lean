import Langlands.Endoscopy.Weighted.DecomposedPlace

/-! # Descent of the ordinary character at a decomposition subgroup -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Langlands.Ngo
open GroupScheme.TorusPointsTensorGalois Nonstandard Langlands.Ngo.Nonstandard
open GroupScheme.StarActionIndependence LocalDuality GeometricLie Multiplicative
open scoped CategoryTheory.MonObj

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open private RootInduction.lift_weyl RootInduction.kappa_eq RootInduction.pairing_symm
  RootInduction.compare RootInduction.chart_change RootInduction.character_eq
  from Langlands.Endoscopy.Weighted.InducedCharacterProof

namespace RootInduction
variable {D : BasedDatum} {Γ Δ : Type*} [Group Γ] [Group Δ] {ρ σ : Γ →* D.datum.Aut}
  {S M : Set D.I} (E : RootInduction ρ σ S M) (f : Δ →* Γ)
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Finite Δ] {π : UnramifiedQuotient F Δ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {C : LocalLevi π (σ.comp f) M} {e : V ≃ₗ[ℝ] RealCocharacters D} {U : LocalLieFamily C e}
  {X Y : ToralPoint D (SeparableClosure F)} {b : RegularParameter π (ρ.comp f) S}

local notation "K" => SeparableClosure F
local notation "BC" => CommGroupScheme.baseChange (algebraBaseMap F K)

private theorem local_chart_action (hx : toralOrbit S X = b.val) (hX : ToralRegular X)
    (A : U.OrdinaryChart (E.localImage f b) X) (g : Gal(K/F)) :
    ∃ a : D.datum.Aut, dualAction D a E.κ = E.κ ∧
      ∀ x, characterLattice.galoisRepresentation F K A.T g (A.characters x) =
        A.characters (a.weightEquiv x) := by
  obtain ⟨⟨w, hw, hact⟩, hval⟩ := A.chart (conjugateToralChart _ _ _ _ _) g
  obtain ⟨v, hv, hvX⟩ := toralOrbit_eq_iff.mp ((b.property.2 g X hx).trans hx.symm)
  obtain ⟨a, ha, hk⟩ := RootInduction.lift_weyl E hv
  let r := ρ (f (π.proj g))
  let s := σ (f (π.proj g))
  have he : v * r.weightEquiv = w * s.weightEquiv := by
    apply RootInduction.compare C hX
    · rw [mul_inv_rev, mul_assoc, ← mul_assoc r.weightEquiv]
      exact mul_mem (leviWeyl_mono E.subset hv) (mul_mem (E.weight_twist _) (inv_mem hw))
    · intro x
      have h := DFunLike.congr_fun hvX (v (r.weightEquiv x))
      change g (X (r.weightEquiv.symm (v.symm (v (r.weightEquiv x))))) = X (v (r.weightEquiv x)) at h
      rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at h
      have h' := hval x
      rw [hact] at h'
      exact h.symm.trans h'.symm
  refine ⟨a * r, ?_, fun x => ?_⟩
  · rw [map_mul, MulAut.mul_apply, show dualAction D r E.κ = E.κ from E.fixed _, hk]
  · change _ = A.characters ((a.weightEquiv * r.weightEquiv) x)
    rw [ha, he]
    apply A.characters.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    exact DFunLike.congr_fun hact x

private theorem local_exists_fixed (hx : toralOrbit S X = b.val) (hX : ToralRegular X)
    (A : U.OrdinaryChart (E.localImage f b) X) :
    ∃ κ : fixedDual (torusAction F K A.T), ∀ z, κ.val (ofAdd z) =
      E.κ (ofAdd (A.cocharacters.symm z)) := by
  refine ⟨⟨E.κ.comp A.cocharacters.symm.toAddMonoidHom.toMultiplicative, ?_⟩, fun _ => rfl⟩
  intro g z
  obtain ⟨a, ha, h⟩ := E.local_chart_action f hx hX A g⁻¹
  apply RootInduction.kappa_eq E a ha (z := A.cocharacters.symm (torusAction F K A.T g z))
    (y := A.cocharacters.symm z)
  intro x
  rw [RootInduction.pairing_symm, RootInduction.pairing_symm, ← h]
  exact latticePairing_galoisRepresentation_right F K A.T g _ _

variable {p : RegularParameter π (σ.comp f) M}

private theorem local_kappa_change (hX : ToralRegular X) (hYX : toralOrbit S Y = toralOrbit S X)
    (A : U.OrdinaryChart p X) (B : U.OrdinaryChart p Y)
    (j : B.T ≅ A.T) (hf : CommGroupScheme.groupHom j.hom ≫ A.j = B.j)
    (z : cocharacterLattice (baseChanged F K B.T)) :
    E.κ (ofAdd (B.cocharacters.symm z)) =
      E.κ (ofAdd (A.cocharacters.symm (z ≫ (BC).map j.hom))) := by
  obtain ⟨w, hw, hXY, he⟩ := RootInduction.chart_change A B j hf
  obtain ⟨v, hv, hvX⟩ := toralOrbit_eq_iff.mp hYX
  have hwv : w = v := by
    apply RootInduction.compare C hX w v (mul_mem hw (inv_mem (leviWeyl_mono E.subset hv)))
    intro x
    have h := DFunLike.congr_fun hvX (v x)
    change Y (v.symm (v x)) = X (v x) at h
    rw [LinearEquiv.symm_apply_apply] at h
    exact (hXY x).trans h
  obtain ⟨a, ha, hk⟩ := RootInduction.lift_weyl E (show w ∈ leviWeyl D S from hwv.symm ▸ hv)
  apply RootInduction.kappa_eq E a hk
  intro x
  rw [ha, RootInduction.pairing_symm, RootInduction.pairing_symm, ← he, latticePairing_apply, latticePairing_apply,
    Category.assoc]

open StableOrbit

private theorem local_evaluates (hX : ToralRegular X) (hYX : toralOrbit S Y = toralOrbit S X)
    (A : U.OrdinaryChart p X) (B : U.OrdinaryChart p Y)
    (κ : fixedDual (torusAction F K A.T))
    (hκ : ∀ z, κ.val (ofAdd z) = E.κ (ofAdd (A.cocharacters.symm z))) :
    B.Evaluates (A.character κ) E.inverseValue := by
  let j : B.T ≅ A.T := CommGroupScheme.isoOfGroupIso (B.hj.isoOfIsRepresentedBy A.hj)
  have hf : CommGroupScheme.groupHom j.hom ≫ A.j = B.j := B.hj.isoOfIsRepresentedBy_hom_comp A.hj
  obtain ⟨_, ⟨hp, -⟩, -⟩ := (torusDuality F K B.T B.hm.1).2 A.T A.hm.1 j.hom
  obtain ⟨κB, hκB, -⟩ := hp κ
  refine ⟨κB, RootInduction.character_eq A B j.hom hf κ κB hκB, fun y => ?_⟩
  have h := E.local_kappa_change f hX hYX A B j hf (B.cocharacters y)
  rw [LinearEquiv.symm_apply_apply, ← hκ, ← hκB] at h
  change ((κB.val (ofAdd (B.cocharacters y)))⁻¹ : ℂˣ).val = ((E.κ (ofAdd y))⁻¹ : ℂˣ).val
  rw [h]


/-- Existence for the local actions requires no ellipticity of the restricted
pair. Every chart over a representative gives the same evaluations. -/
theorem local_character (U : LocalLieFamily C e) (b : RegularParameter π (ρ.comp f) S) :
    ∃ χ : (U.family.data (E.localImage f b)).C → ℂ,
      ∀ X : ToralPoint D K, toralOrbit S X = b.val →
        Nonempty (U.OrdinaryChart (E.localImage f b) X) ∧
        ∀ A : U.OrdinaryChart (E.localImage f b) X, A.Evaluates χ E.inverseValue := by
  obtain ⟨X, hx, hX⟩ := b.property.1
  have hw := weylUnitCentralizer _ C.P.toSplitPinning
  obtain ⟨A⟩ := LocalLieFamily.OrdinaryChart.nonempty U hw _ X (E.localProjects f b X hx)
  obtain ⟨κ, hκ⟩ := E.local_exists_fixed f hx hX A
  refine ⟨A.character κ, fun Y hy => ?_⟩
  exact ⟨LocalLieFamily.OrdinaryChart.nonempty U hw _ Y (E.localProjects f b Y hy),
    fun B => E.local_evaluates f hX (hy.trans hx.symm) A B κ hκ⟩

namespace LocalData.DecomposedPlace
variable [Finite Γ] {A : InducedDiagram E} {p : ℕ} [Fact p.Prime]
  {F₀ : Type*} [Field F₀] [ValuativeRel F₀] [TopologicalSpace F₀]
  [IsNonarchimedeanLocalField F₀] {π₀ : UnramifiedQuotient F₀ Γ} [CharP F₀ p]
  {L : E.LocalData A π₀ e} {hw : ¬ p ∣ Nat.card D.datum.weylGroup} {hg : ¬ p ∣ Nat.card Γ}
  {hc : E.HasChamber} {E f} (P : L.DecomposedPlace hw hg hc π f)

/-- The inverse-parameter character in the local charts. -/
def character (b : RegularParameter π (ρ.comp f) S) := (E.local_character f P.U b).choose

theorem isCharacter (b : RegularParameter π (ρ.comp f) S) : P.IsCharacter b (P.character b) :=
  (E.local_character f P.U b).choose_spec

end LocalData.DecomposedPlace
end RootInduction
end Langlands.Endoscopy.Weighted
