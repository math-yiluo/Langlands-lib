import Langlands.Endoscopy.Rigid.Global.PlusDescent
import Langlands.Endoscopy.LocalDuality.MaximalTorusQuotientProof
import Langlands.GroupScheme.Torus.LatticeGaloisContinuityProof
import Langlands.Stabilization.Elliptic.DualModel

/-! # Descent of quotient torus points in a dual matrix model -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.PlusDescent

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Multiplicative
open GroupScheme.AlgebraicFundamentalGroup Generic Parameter Stabilization.Elliptic

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000

variable {k : Type} [Field k] [CharZero k] {X : ReductiveObject k}
  (h : X.IsValid (AlgebraicClosure k)) (a : CompatibleChoices X.q)
  {L : MatrixLGroup Gal(AlgebraicClosure k/k)} (m : DualModel k X.G L)

local notation "E" => AlgebraicClosure k
local notation "b" => a.source
local notation "P" => project E h.reductive a.source

/-- Restrict a character of the quotient torus in the original dual group. -/
def ordinaryPoint (t : TorusDualPoints a.target) : ComplexGL L.n :=
  m.embed b (t.comp (latticeMap (K := E) a.torusMap).toAddMonoidHom.toMultiplicative)

/-- A central torus point kills the integral coroot lattice. -/
theorem trivial_coroot (z : TorusDualPoints a.source)
    (hc : ∀ g ∈ L.dual, m.embed b z * g = g * m.embed b z)
    (x : a.source.lattice E) (hx : x ∈ a.source.corootImage E) : z (ofAdd x) = 1 := by
  obtain ⟨-, -, -, -, ⟨_, J, _, R, hR, -, he⟩, -⟩ := m.isDual b
  rw [Choice.corootImage_eq_corootSpan a.source.isCover.isConnectedReductive b hR] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rw [he] at hx
    obtain ⟨-, u, hu, -, hmem, -, hconj⟩ := hx
    have h1 := hconj z 1
    rw [hc _ (hmem 1), mul_inv_cancel_right, mul_one] at h1
    exact Units.ext (hu h1).symm
  | zero => rw [ofAdd_zero, map_one]
  | add x y _ _ hx hy => rw [ofAdd_add, map_mul, hx, hy, one_mul]
  | smul n x _ hx => rw [ofAdd_zsmul, map_zpow, hx, one_zpow]

variable {W : Type} [Group W] (q : W →* Gal(AlgebraicClosure k/k))

/-- Fixing one lift over each element of a dense image suffices, since the
other lifts differ by elements of the dual group. -/
theorem fixed_of_lifts (z : TorusDualPoints a.source)
    (hc : ∀ g ∈ L.dual, m.embed b z * g = g * m.embed b z)
    (hd : DenseRange q)
    (hl : ∀ w, ∃ g : ComplexGL L.n, (g, q w) ∈ L.group ∧ g * m.embed b z * g⁻¹ = m.embed b z)
    (σ : Gal(E/k)) (x : a.source.lattice E) : z (ofAdd (torusAction b σ x)) = z (ofAdd x) := by
  obtain ⟨K, hK, hfix⟩ := torusLatticeGaloisContinuity k E a.source.torus
    (isSplitTorus_baseChange_of_isSepClosure a.source.torus a.source.isMaximal.1)
  obtain ⟨w, r, hr, hrw⟩ := hd.exists_mem_open (K.fixingSubgroup_isOpen.leftCoset σ)
    ⟨σ, 1, K.fixingSubgroup.one_mem, mul_one σ⟩
  have hr1 : torusAction b r = 1 := (hfix r ((IntermediateField.mem_fixingSubgroup_iff K r).mp hr)).2
  change σ * r = q w at hrw
  have he : torusAction b (q w⁻¹)⁻¹ = torusAction b σ := by
    rw [map_inv q, inv_inv, ← hrw, map_mul, hr1, mul_one]
  obtain ⟨u, hu, hconj⟩ := (m.isDual b).2.2.2.2.2 (q w⁻¹)
  obtain ⟨g, hg, hgfix⟩ := hl w⁻¹
  have hgu : g⁻¹ * u ∈ L.dual := by
    have hgu := L.group.mul_mem (L.group.inv_mem hg) hu
    change (g⁻¹ * u, (q w⁻¹)⁻¹ * q w⁻¹) ∈ L.group at hgu
    rw [inv_mul_cancel] at hgu
    exact hgu
  have hz : z.comp (torusAction b σ).toAddMonoidHom.toMultiplicative = z := by
    apply (m.isDual b).1
    rw [← he, ← hconj]
    calc u * m.embed b z * u⁻¹ = g * (g⁻¹ * u) * m.embed b z * (g * (g⁻¹ * u))⁻¹ := by rw [mul_inv_cancel_left]
      _ = g * m.embed b z * g⁻¹ := by
        rw [mul_assoc g, ← hc _ hgu, mul_inv_rev, ← mul_assoc, mul_assoc g,
          mul_inv_cancel_right]
      _ = _ := hgfix
  exact DFunLike.congr_fun hz (ofAdd x)

/-- The plus character in the given quotient torus coordinates. -/
def modelCoordinates (s : ReductiveDualPlus h) : TorusDualPoints a.target :=
  s.comp (plusProject h a).toAddMonoidHom.toMultiplicative

/-- Descent in a model of the dual group with no choice of root vectors. -/
theorem existsUnique_model (t : TorusDualPoints a.target)
    (hc : ∀ g ∈ L.dual, ordinaryPoint a m t * g = g * ordinaryPoint a m t)
    (hd : DenseRange q)
    (hl : ∀ w, ∃ g : ComplexGL L.n, (g, q w) ∈ L.group ∧
      g * ordinaryPoint a m t * g⁻¹ = ordinaryPoint a m t) :
    ∃! s : ReductiveDualPlus h, modelCoordinates h a s = t := by
  let z : TorusDualPoints b := t.comp (latticeMap (K := E) a.torusMap).toAddMonoidHom.toMultiplicative
  let f := (MonoidHom.toAdditiveRight z).toIntLinearMap
  have hk : a.source.corootImage E ≤ LinearMap.ker f := by
    intro x hx
    change Additive.ofMul (z (ofAdd x)) = 0
    rw [trivial_coroot a m z hc x hx]
    rfl
  let c := chosenChoice k X.G h.reductive
  let d := ((a.source.corootImage E).liftQ f hk).comp (changePresentation E b c).symm.toLinearMap
  let χ : ReductiveCenterDual h := MonoidHom.toAdditiveRight.symm d.toAddMonoidHom
  have hχ (x : a.source.lattice E) : χ (ofAdd (P x)) = z (ofAdd x) := by
    change Additive.toMul (((a.source.corootImage E).liftQ f hk)
      ((changePresentation E b c).symm (changePresentation E b c (a.source.projection E x)))) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  have hfix : IsGaloisFixedCenter χ := by
    intro σ y
    obtain ⟨x, rfl⟩ := project_surjective (K := E) h.reductive b y
    have hx : fundamentalGroupGalois k X.G E h.reductive σ (P x) = P (torusAction b σ x) := by
      unfold project
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [← Choice.galoisRepresentation_projection, changePresentation_action]
    rw [hx, hχ, hχ]
    exact fixed_of_lifts a m q z hc hd hl σ x
  obtain ⟨s, hs, -⟩ := existsUnique_plus h a χ t (fun x => (hχ x).symm) hfix
  have he : modelCoordinates h a s = t := MonoidHom.ext fun x => hs.2 x.toAdd
  refine ⟨s, he, fun s' hs' => MonoidHom.ext fun x => ?_⟩
  obtain ⟨y, hy⟩ := plusProject_surjective h a x.toAdd
  change s' (ofAdd x.toAdd) = s (ofAdd x.toAdd)
  rw [← hy]
  exact DFunLike.congr_fun (hs'.trans he.symm) (ofAdd y)

end Langlands.Endoscopy.Rigid.Global.PlusDescent
