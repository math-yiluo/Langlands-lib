import Langlands.Stabilization.Local.LeviComparison
import Langlands.Stabilization.Local.FixedNormProof
import Langlands.Endoscopy.Weighted.PlacedFixedCenterProof

/-! # Comparing twisted Weil classes for a group and a Levi -/

namespace Langlands.Stabilization.Local.LeviComparison

open Endoscopy Endoscopy.Nonstandard Endoscopy.Weighted Endoscopy.MW Multiplicative
open DualTwist TwistedTerms WeilLocalization WeightedCharacters

universe u

variable {Γ : Type u} [Group Γ] {W : Type} [Group W] [TopologicalSpace W]
    {D : BasedDatum.{0,0,0}} {θ : basedAutomorphisms D.datum D.base}
    {σ : Γ →* D.datum.Aut} {q : W →* Γ} {S : Set D.I}

variable (D) in
private theorem prescribe (v : D.simple → ℂˣ) :
    ∃ t : DualTorus D, ∀ i : D.simple, t (ofAdd (D.datum.coroot i)) = v i := by
  let B := D.base.flip.toWeightBasisInt
  let f := B.constr ℤ (fun i => Additive.ofMul (v i))
  let j := (D.datum.corootSpan ℤ).subtype.toAddMonoidHom.toMultiplicative
  have hj : Function.Injective j := fun _ _ h => congrArg ofAdd (Subtype.ext (congrArg toAdd h))
  obtain ⟨t, ht⟩ := Topology.exists_complex_character_extension j hj
    f.toAddMonoidHom.toMultiplicativeLeft
  refine ⟨t, fun i => ?_⟩
  have hi : B i = D.datum.corootSpanMem ℤ i :=
    Subtype.ext (D.base.flip.coe_toWeightBasisInt_apply i)
  change (t.comp j) (ofAdd (D.datum.corootSpanMem ℤ i)) = _
  rw [ht, ← hi]
  change (f (B i)).toMul = _
  rw [show f _ = _ from B.constr_basis ℤ _ i]
  rfl

private theorem root (n : ℕ) (hn : 0 < n) (a : ℂˣ) : ∃ y : ℂˣ, y ^ n = a := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (a : ℂ) hn
  have h : y ≠ 0 := fun hz => a.ne_zero (by rw [← hy, hz, zero_pow hn.ne'])
  exact ⟨Units.mk0 y h, Units.ext hy⟩

private theorem simple_test (t : DualTorus D) :
    t ∈ dualCentre D ↔ ∀ i : D.simple, t (ofAdd (D.datum.coroot i)) = 1 := by
  rw [dualCentre_eq_latticeAnnihilator]
  change t ∈ latticeAnnihilator (Submodule.span ℤ (Set.range D.datum.coroot)).toAddSubgroup ↔ _
  rw [← D.base.span_int_coroot_support, mem_latticeAnnihilator_span]
  constructor
  · exact fun h i => h _ ⟨i, i.property, rfl⟩
  · rintro h _ ⟨i, hi, rfl⟩
    exact h ⟨i, hi⟩

private theorem levi_annihilator (D : BasedDatum.{0,0,0}) (S : Set D.I) :
    leviCentre D S =
      latticeAnnihilator (Submodule.span ℤ (D.datum.coroot '' S)).toAddSubgroup := by
  ext t
  rw [mem_leviCentre, mem_latticeAnnihilator_span]
  constructor
  · rintro h _ ⟨i, hi, rfl⟩
    exact h i hi
  · exact fun h i hi => h _ ⟨i, hi, rfl⟩

private theorem component_eq {A B : Type} [CommGroup A] [CommGroup B]
    [TopologicalSpace B] [IsTopologicalGroup B] (T : Terms Γ A B) :
    (component T : Set B) = connectedComponentIn {b | ∀ g, T.second g b = b} 1 := by
  rw [connectedComponentIn_eq_image (show (1 : B) ∈ {b | ∀ g, T.second g b = b}
    from fun g => map_one _)]
  rfl

private theorem component_le {A B : Type} [CommGroup A] [CommGroup B]
    [TopologicalSpace B] [IsTopologicalGroup B] (T : Terms Γ A B) :
    component T ≤ invariants T := by
  rintro _ ⟨x, _, rfl⟩
  exact x.property

variable [Fintype Γ] (hσ : ∀ g, Commute (σ g) θ.val) (hM : LeviAction σ S)

private theorem full_norm :
    (component (terms D θ σ hσ) : Set (Second D)) =
      Set.range (fun t => QuotientGroup.mk' (dualCentre D) (FixedNorm.product σ t)) := by
  rw [component_eq]
  exact FixedNorm.norm_image σ (dualCentre D)
    (fun g t ht => (dualAction_mem_dualCentre_iff D (σ g) t).mpr ht)
    _ (dualCentre_eq_latticeAnnihilator D)

private theorem levi_norm :
    (component (leviTerms hσ hM) : Set (DualTorus D ⧸ leviCentre D S)) =
      Set.range (fun t => QuotientGroup.mk' (leviCentre D S) (FixedNorm.product σ t)) := by
  rw [component_eq]
  exact FixedNorm.norm_image σ (leviCentre D S) hM.stable _ (levi_annihilator D S)

include hM in
private theorem fixed_kernel (v : Second D)
    (hv : v ∈ invariants (terms D θ σ hσ)) (h0 : down D S v = 1) :
    v ∈ component (terms D θ σ hσ) := by
  obtain ⟨c, rfl⟩ := QuotientGroup.mk'_surjective (dualCentre D) v
  have hc : c ∈ leviCentre D S := (QuotientGroup.eq_one_iff c).mp h0
  let e (t : DualTorus D) (i : D.simple) := t (ofAdd (D.datum.coroot i))
  have he (g : Γ) (i : D.simple) : e (dualAction D (σ g) c) i = e c i := by
    have hh : dualAction D (σ g) c / c ∈ dualCentre D := QuotientGroup.eq_iff_div_mem.mp (hv g)
    exact div_eq_one.mp ((simple_test _).mp hh i)
  have roots (z : ℂˣ) : ∃ y : ℂˣ, y ^ Fintype.card Γ = z ∧ (z = 1 → y = 1) := by
    by_cases hz : z = 1
    · exact ⟨1, by rw [hz, one_pow], fun _ => rfl⟩
    obtain ⟨y, hy⟩ := root (Fintype.card Γ) Fintype.card_pos z
    exact ⟨y, hy, fun h => (hz h).elim⟩
  choose r hr hr1 using roots
  obtain ⟨t, ht⟩ := prescribe D (fun i => r (e c i))
  have htM : t ∈ leviCentre D S := by
    intro i hi
    exact (ht ⟨i, hM.simple hi⟩).trans (hr1 _ (hc i hi))
  have et (g : Γ) (i : D.simple) :
      dualAction D (σ g) t (ofAdd (D.datum.coroot i)) = r (e c i) := by
    obtain ⟨j, hj⟩ := hM.coordinates g i
    have hij : e c j = e c i := (hj c hc).symm.trans (he g i)
    rw [hj t htM, ht, hij]
  change _ ∈ (component (terms D θ σ hσ) : Set (Second D))
  rw [full_norm]
  refine ⟨t, QuotientGroup.eq_iff_div_mem.mpr ((simple_test _).mpr ?_)⟩
  intro i
  rw [MonoidHom.div_apply, div_eq_one, FixedNorm.product, MonoidHom.finsetProd_apply]
  simp only [et, Finset.prod_const, Finset.card_univ, hr]
  rfl

private theorem component_down (v : Second D)
    (hv : v ∈ component (terms D θ σ hσ)) :
    down D S v ∈ component (leviTerms hσ hM) := by
  change v ∈ (component (terms D θ σ hσ) : Set (Second D)) at hv
  rw [full_norm] at hv
  obtain ⟨t, rfl⟩ := hv
  change _ ∈ (component (leviTerms hσ hM) : Set (DualTorus D ⧸ leviCentre D S))
  rw [levi_norm]
  exact ⟨t, rfl⟩

private theorem component_up (v : Second D)
    (hv : v ∈ invariants (terms D θ σ hσ))
    (hc : down D S v ∈ component (leviTerms hσ hM)) :
    v ∈ component (terms D θ σ hσ) := by
  change _ ∈ (component (leviTerms hσ hM) : Set (DualTorus D ⧸ leviCentre D S)) at hc
  rw [levi_norm] at hc
  obtain ⟨t, ht⟩ := hc
  let u := QuotientGroup.mk' (dualCentre D) (FixedNorm.product σ t)
  have hu : u ∈ component (terms D θ σ hσ) := by
    change _ ∈ (component (terms D θ σ hσ) : Set (Second D))
    rw [full_norm]
    exact ⟨t, rfl⟩
  have hk := fixed_kernel hσ hM (v / u)
    ((invariants _).div_mem hv (component_le _ hu)) (by rw [map_div, div_eq_one]; exact ht.symm)
  simpa only [div_mul_cancel] using (component _).mul_mem hk hu

private theorem respects (x y : Cocycle (terms D θ σ hσ) q)
    (h : (coarse _ _).r x y) :
    (coarse _ _).r (project hσ hM x) (project hσ hM y) := by
  obtain ⟨a, c, hc, hb, hf⟩ := h
  refine ⟨a, down D S c, component_down hσ hM c hc, ?_, hf⟩
  change down D S y.b = down D S x.b * _ * _
  rw [hb, map_mul, map_mul]
  rfl

private theorem reflects (hq : Function.Surjective q)
    (x y : Cocycle (terms D θ σ hσ) q)
    (h : (coarse _ _).r (project hσ hM x) (project hσ hM y)) :
    (coarse _ _).r x y := by
  obtain ⟨a, c, hc, hb, hf⟩ := h
  let T := terms D θ σ hσ
  let b := x.b * T.d a
  change ∀ g, y.f g = a⁻¹ * x.f g * T.first (q g) a at hf
  have hcompat (g : W) : T.second (q g) b = b * T.d (y.f g) := by
    have h1 : T.second (q g) x.b = x.b * T.d (x.f g) := x.compat g
    unfold b
    rw [map_mul, h1, ← T.equivariant, hf, map_mul, map_mul, map_inv]
    simp only [← mul_assoc, mul_inv_cancel_right]
  have hv : y.b / b ∈ invariants T := by
    intro g
    obtain ⟨w, rfl⟩ := hq g
    have h2 : T.second (q w) y.b = y.b * T.d (y.f w) := y.compat w
    rw [map_div, h2, hcompat, mul_div_mul_right_eq_div]
  have hd : down D S (y.b / b) = c := by
    change down D S y.b = down D S x.b * down D S (T.d a) * c at hb
    unfold b
    rw [map_div, map_mul, hb, mul_comm _ c, mul_div_cancel_right]
  exact ⟨a, y.b / b, component_up hσ hM _ hv (hd.symm ▸ hc), by
    change y.b = b * (y.b / b)
    rw [mul_comm, div_mul_cancel], hf⟩

omit [Fintype Γ] in
private theorem eq_of_coords {x y : Cocycle (leviTerms hσ hM) q}
    (hf : x.f = y.f) (hb : x.b = y.b) : x = y := by
  cases x
  cases y
  cases hf
  cases hb
  rfl

theorem compare_classes : Statement.{u} := by
  intro Γ _ _ W _ _ D θ σ S hσ hM q hq
  let j : Classes (terms D θ σ hσ) q → Classes (leviTerms hσ hM) q :=
    Quotient.map (project hσ hM) (fun {x y} h => respects hσ hM x y h)
  refine ⟨j, ?_, fun x => rfl, ?_⟩
  · intro x y
    induction x using Quotient.inductionOn with
    | _ x =>
      induction y using Quotient.inductionOn with
      | _ y =>
        intro h
        exact Quotient.sound (reflects hσ hM hq x y (Quotient.exact h))
  · rintro y a ⟨t, ht, ha⟩
    have compat (g : W) : (terms D θ σ hσ).second (q g)
        (QuotientGroup.mk' (dualCentre D) t) =
        QuotientGroup.mk' (dualCentre D) t * (terms D θ σ hσ).d (y.f g) := by
      have h : reduced D θ (y.f g) * t / dualAction D (σ (q g)) t ∈ dualCentre D :=
        ha g ▸ (a.val g).property
      have he : QuotientGroup.mk' (dualCentre D) (reduced D θ (y.f g) * t) =
          QuotientGroup.mk' (dualCentre D) (dualAction D (σ (q g)) t) :=
        QuotientGroup.eq_iff_div_mem.mpr h
      rw [map_mul, mul_comm] at he
      exact he.symm
    let x : Cocycle (terms D θ σ hσ) q :=
      ⟨y.f, y.continuous, y.law, QuotientGroup.mk' (dualCentre D) t, compat⟩
    refine ⟨x, ?_, x, t, a, rfl, rfl, rfl, ha⟩
    exact eq_of_coords hσ hM rfl ht

end Langlands.Stabilization.Local.LeviComparison
