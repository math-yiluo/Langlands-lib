import Langlands.Stabilization.Local.CentralImage

/-! # The central cocycle and its independence of choices -/

noncomputable section
namespace Langlands.Stabilization.Local.CentralImage

open Endoscopy Endoscopy.Nonstandard Endoscopy.Weighted Endoscopy.MW
open DualTwist TwistedTerms WeilLocalization

universe u

variable {Γ : Type u} [Group Γ] {W : Type} [Group W] [TopologicalSpace W]
  {D : BasedDatum.{0,0,0}} {θ : basedAutomorphisms D.datum D.base}
  {σ : Γ →* D.datum.Aut} {q : W →* Γ}
  {hσ : ∀ g, Commute (σ g) θ.val}

private theorem continuous_reduced (D : BasedDatum.{0,0,0})
    (θ : basedAutomorphisms D.datum D.base) : Continuous (reduced D θ) := by
  apply (QuotientGroup.isQuotientMap_mk (neutral D θ)).continuous_iff.mpr
  let _ := torusGroup D
  exact continuous_id.div' (continuous_action D θ.val)

private theorem reduced_action (hσ : ∀ g, Commute (σ g) θ.val)
    (g : Γ) (v : First D θ) :
    reduced D θ ((terms D θ σ hσ).first g v) = dualAction D (σ g) (reduced D θ v) := by
  obtain ⟨t, rfl⟩ := QuotientGroup.mk'_surjective (neutral D θ) v
  exact difference_action D θ σ hσ g t

private theorem corrected_law {T : Type} [CommGroup T] (x y t s r : T) :
    x * y * t / r = x * t / s * (y * s / r) := by
  rw [div_mul_div_comm, show x * t * (y * s) = x * y * t * s by ac_rfl, mul_comm s r,
    mul_div_mul_right_eq_div]

private theorem exists_image [TopologicalSpace Γ] [DiscreteTopology Γ] (hq : Continuous q)
    (δ : H10 (terms D θ σ hσ) q) : ∃ a, Image hσ δ a := by
  induction δ using Quotient.inductionOn with
  | _ z =>
    obtain ⟨t, ht⟩ := QuotientGroup.mk'_surjective (dualCentre D) z.b
    let f (g : W) := reduced D θ (z.f g) * t / dualAction D (σ (q g)) t
    have central (g : W) : f g ∈ dualCentre D := by
      apply QuotientGroup.eq_iff_div_mem.mp
      change QuotientGroup.mk' (dualCentre D) (reduced D θ (z.f g) * t) =
        (terms D θ σ hσ).second (q g) (QuotientGroup.mk' (dualCentre D) t)
      rw [map_mul, ht, z.compat, mul_comm]
      rfl
    have cf (y : Multiplicative D.Y) : Continuous (fun g => f g y) := by
      have ce : Continuous (evaluation D) := continuous_induced_dom
      have cv : Continuous (fun t : DualTorus D => t y) :=
        (continuous_apply y.toAdd).comp ce
      have c : Continuous (fun g => dualAction D (σ (q g)) t) :=
        (continuous_of_discreteTopology (f := fun a => dualAction D (σ a) t)).comp hq
      exact ((cv.comp ((continuous_reduced D θ).comp z.continuous)).mul
        (continuous_const (y := t y))).div' (cv.comp c)
    let a : centralCocycles D (action D σ q) := ⟨fun g => ⟨f g, central g⟩, by
      constructor
      · exact cf
      · intro g k
        apply Subtype.ext
        change f (g * k) = f g * dualAction D (σ (q g)) (f k)
        unfold f
        rw [z.law, map_mul, reduced_action, map_mul q, map_mul σ, map_mul (dualAction D),
          MulAut.mul_apply, map_div (dualAction D (σ (q g))), map_mul (dualAction D (σ (q g)))]
        exact corrected_law (reduced D θ (z.f g)) (dualAction D (σ (q g)) (reduced D θ (z.f k)))
          t (dualAction D (σ (q g)) t) (dualAction D (σ (q g)) (dualAction D (σ (q k)) t))⟩
    exact ⟨centralClass D _ a, z, t, a, rfl, ht, rfl, fun _ => rfl⟩

private theorem same_class (a b : centralCocycles D (action D σ q)) :
    centralClass D _ a = centralClass D _ b ↔
      ∃ c : dualCentre D, ∀ g, c.val * (dualAction D (σ (q g)) c.val)⁻¹ =
        (a.val g).val / (b.val g).val := by
  refine QuotientGroup.eq_iff_div_mem.trans ?_
  change (∃ c : dualCentre D, coboundary D (action D σ q) c = a.val / b.val) ↔ _
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun g => ?_⟩
    have e := congrArg Subtype.val (congrFun hc g)
    change c.val * dualAction D (σ (q g)) (c.val⁻¹) = _ at e
    rw [map_inv (dualAction D (σ (q g))) c.val] at e
    exact e
  · rintro ⟨c, hc⟩
    refine ⟨c, funext fun g => Subtype.ext ?_⟩
    change c.val * dualAction D (σ (q g)) (c.val⁻¹) = _
    rw [map_inv (dualAction D (σ (q g))) c.val]
    exact hc g

private theorem change_lift {T : Type} [CommGroup T] (s : MulAut T) (x t t' v : T) :
    t' / (t * v) * (s (t' / (t * v)))⁻¹ =
      (v⁻¹ * x * s v * t' / s t') / (x * t / s t) := by
  rw [show v⁻¹ * x * s v * t' = x * (v⁻¹ * s v * t') by ac_rfl,
    mul_div_assoc x (v⁻¹ * s v * t'), mul_div_assoc x t, mul_div_mul_left_eq_div]
  simp only [map_mul, map_inv, div_eq_mul_inv, mul_inv_rev, inv_inv]
  simp only [mul_assoc, mul_left_comm, mul_comm]

set_option maxHeartbeats 800000 in
private theorem unique_image {δ : H10 (terms D θ σ hσ) q}
    {a a' : CentralH1 D (action D σ q)} (ha : Image hσ δ a) (ha' : Image hσ δ a') :
    a' = a := by
  obtain ⟨z, t, b, hz, ht, rfl, hb⟩ := ha
  obtain ⟨z', t', b', hz', ht', rfl, hb'⟩ := ha'
  obtain ⟨v, hv, hv'⟩ : Equivalent z z' := Quotient.exact (hz.trans hz'.symm)
  have hc : t' / (t * reduced D θ v) ∈ dualCentre D := by
    apply QuotientGroup.eq_iff_div_mem.mp
    change QuotientGroup.mk' (dualCentre D) t' = QuotientGroup.mk' (dualCentre D) (t * _)
    rw [map_mul, ht, ht', hv]
    rfl
  apply (same_class b' b).mpr
  refine ⟨⟨_, hc⟩, fun g => ?_⟩
  rw [hb', hb, hv', map_mul, map_mul, map_inv, reduced_action]
  exact change_lift (dualAction D (σ (q g))) (reduced D θ (z.f g)) t t' (reduced D θ v)

/-- Every twisted two-term class has exactly one central image, and every
representative of that image restricts to a representative of the image of
the localized class. -/
theorem centralize : Statement.{u} := by
  intro Γ _ _ _ W _ _ D θ σ hσ q hq δ
  constructor
  · obtain ⟨a, ha⟩ := exists_image hq δ
    exact ⟨a, ha, fun _ => unique_image ha⟩
  · rintro b ⟨z, t, a, rfl, ht, hab, ha⟩ L _ _ j
    refine ⟨z.pull j, t, pull j a, rfl, ht, ?_, fun g => ha (j g)⟩
    obtain ⟨c, hc⟩ := (same_class a b).mp hab
    exact (same_class _ _).mpr ⟨c, fun g => hc (j g)⟩

end Langlands.Stabilization.Local.CentralImage
