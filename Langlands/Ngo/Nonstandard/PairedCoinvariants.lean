import Langlands.Ngo.Nonstandard.WeylMonodromyProof
import Langlands.Ngo.Nonstandard.WeylComparisonProof
import Langlands.Ngo.Hitchin.CameralRepresentation
import Langlands.Ngo.Hitchin.CoinvariantFinitenessProof
import Langlands.Endoscopy.Weighted.PairedRootScaling

/-! # Finiteness of paired cameral coinvariants -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.Weighted.PairedCut
open scoped TensorProduct

namespace Langlands.Ngo.Nonstandard
open Hitchin

variable {A B : BasedDatum} {G : Type*} [Group G]

private theorem rational_pair (D : BasedDatum) (a : G →* D.datum.Aut)
    (g : D.datum.weylGroup ⋊[weylAction a] G) (x : D.XQ) (y : D.YQ) :
    D.pairing ((weylLift a g).weightEquiv.toLinearMap.baseChange ℚ x)
      ((cameralRepresentation a g).baseChange ℚ y) = D.pairing x y := by
  obtain ⟨s, u, hs, hu⟩ := clear_multiple x
  obtain ⟨t, v, ht, hv⟩ := clear_multiple y
  have scale (x : D.XQ) (y : D.YQ) : (t : ℚ) * ((s : ℚ) * D.pairing x y) =
      D.pairing ((s : ℚ) • x) ((t : ℚ) • y) := by
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  apply mul_left_cancel₀ (Int.cast_ne_zero.mpr hs : (s : ℚ) ≠ 0)
  apply mul_left_cancel₀ (Int.cast_ne_zero.mpr ht : (t : ℚ) ≠ 0)
  rw [scale, scale, ← map_smul _ (s : ℚ) x, ← map_smul _ (t : ℚ) y, hu, hv]
  change D.pairing (ratMap D.X ((weylLift a g).weightEquiv u))
      (ratMap D.Y (cameralRepresentation a g v)) = _
  rw [pairing_rat, pairing_rat, cameralRepresentation_pair]

variable (ψ : Isogeny A B) (a : G →* A.datum.Aut) (b : G →* B.datum.Aut)
  (E : A.datum.weylGroup ⋊[weylAction a] G ≃* B.datum.weylGroup ⋊[weylAction b] G)
  (he : ∀ g, CompatibleSquare ψ ψ (weylLift a g).weightEquiv.toLinearMap
    (weylLift b (E g)).weightEquiv.toLinearMap)
include he

/-- The covariant cocharacter map intertwines the two cameral representations. -/
theorem cameral_push (g : A.datum.weylGroup ⋊[weylAction a] G) (y : A.YQ) :
    (cameralRepresentation b (E g)).baseChange ℚ (ψ.push y) =
      ψ.push ((cameralRepresentation a g).baseChange ℚ y) := by
  apply pairing_ext B
  intro z
  obtain ⟨x, hx⟩ := ((weylLift b (E g)).weightEquiv.baseChange ℤ ℚ _ _).surjective (ratMap B.X z)
  change (weylLift b (E g)).weightEquiv.toLinearMap.baseChange ℚ x = _ at hx
  rw [← hx, rational_pair B b, ← ψ.transpose, ← ψ.transpose, ← he g x, rational_pair A a]

/-- The finite-coinvariant criterion for the anisotropic locus is identical
for corresponding finite monodromy subgroups. -/
theorem finite_cameral_coinvariants_iff
    (H : Subgroup (A.datum.weylGroup ⋊[weylAction a] G)) [Finite H]
    (K : Subgroup (B.datum.weylGroup ⋊[weylAction b] G)) [Finite K]
    (hk : ∀ g, g ∈ H ↔ E g ∈ K) :
    Finite (Representation.Coinvariants ((cameralRepresentation a).comp H.subtype)) ↔
    Finite (Representation.Coinvariants ((cameralRepresentation b).comp K.subtype)) := by
  have ha := (coinvariantFiniteness _ _ (cameralRepresentation a) H).2 ℚ
  have hb := (coinvariantFiniteness _ _ (cameralRepresentation b) K).2 ℚ
  rw [ha.2 (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), hb.2 (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  constructor
  · intro h y hy
    obtain ⟨x, rfl⟩ := ψ.push.surjective y
    suffices x = 0 by rw [this, map_zero]
    apply h
    intro g hg
    apply ψ.push.injective
    exact (cameral_push ψ a b E he g x).symm.trans (hy (E g) ((hk g).mp hg))
  · intro h x hx
    apply ψ.push.injective
    rw [map_zero]
    apply h
    intro g hg
    obtain ⟨q, rfl⟩ := E.surjective g
    exact (cameral_push ψ a b E he q x).trans (congrArg ψ.push (hx q ((hk q).mpr hg)))

omit he

/-- The Weyl group identification determined by the rational isogeny. -/
def pairedWeyl (ψ : Isogeny A B) : A.datum.weylGroup ≃* B.datum.weylGroup :=
  (weylComparison ψ).exists.choose

theorem pairedWeyl_spec : IntertwinesWeyl ψ (pairedWeyl ψ) :=
  (weylComparison ψ).exists.choose_spec

variable (together : ∀ d, ψ.ActsTogether (a d) (b d))

/-- The extended Weyl identification fixes the common outer coordinate. -/
def pairedWeylEquiv (together : ∀ d, ψ.ActsTogether (a d) (b d)) :
    A.datum.weylGroup ⋊[weylAction a] G ≃* B.datum.weylGroup ⋊[weylAction b] G :=
  (weylMonodromy ψ a b (pairedWeyl ψ) together (pairedWeyl_spec ψ)).2.exists.choose

theorem pairedWeylEquiv_spec (g : A.datum.weylGroup ⋊[weylAction a] G) :
    let e := pairedWeylEquiv ψ a b together
    (e g).left = pairedWeyl ψ g.left ∧ (e g).right = g.right ∧
    CompatibleSquare ψ ψ (weylLift a g).weightEquiv.toLinearMap
      (weylLift b (e g)).weightEquiv.toLinearMap :=
  (weylMonodromy ψ a b (pairedWeyl ψ) together (pairedWeyl_spec ψ)).2.exists.choose_spec g

/-- Only the monodromy subgroup on the first side is needed. -/
theorem finite_paired_coinvariants_iff
    (H : Subgroup (A.datum.weylGroup ⋊[weylAction a] G)) [Finite H] :
    Finite (Representation.Coinvariants ((cameralRepresentation a).comp H.subtype)) ↔
    Finite (Representation.Coinvariants ((cameralRepresentation b).comp
      (H.map (pairedWeylEquiv ψ a b together).toMonoidHom).subtype)) := by
  let e := pairedWeylEquiv ψ a b together
  let : Finite (H.map e.toMonoidHom) := Finite.of_surjective _ (e.subgroupMap H).surjective
  apply finite_cameral_coinvariants_iff ψ a b e (fun g =>
    (pairedWeylEquiv_spec ψ a b together g).2.2)
  intro g
  exact ⟨fun h => ⟨g, h, rfl⟩, fun ⟨x, hx, eq⟩ => (e.injective eq) ▸ hx⟩

/-- In particular this applies to pointed monodromy transported by composition. -/
theorem finite_paired_range_iff {Γ : Type*} [Group Γ]
    (π : Γ →* A.datum.weylGroup ⋊[weylAction a] G) [Finite π.range] :
    Finite (Representation.Coinvariants ((cameralRepresentation a).comp π.range.subtype)) ↔
    Finite (Representation.Coinvariants ((cameralRepresentation b).comp
      ((pairedWeylEquiv ψ a b together).toMonoidHom.comp π).range.subtype)) := by
  rw [MonoidHom.range_comp]
  exact finite_paired_coinvariants_iff ψ a b together π.range

end Langlands.Ngo.Nonstandard
