import Langlands.Stabilization.Descent.TamagawaComponents
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic.Abel

/-! # Logarithmic representatives of total cocycles and the identity component -/

noncomputable section

namespace Langlands.Stabilization.Descent

open TwistedElliptic Langlands.Endoscopy.LocalDuality Additive
open scoped Topology

universe u v w

namespace Tamagawa.LogDiagram

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {D : CoeffComplex Γ}
  {U V : Type v} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] (L : LogDiagram D U V)

private theorem exists_cycle (x : L.logs) : ∃ z, L.Represents x z := by
  have hl (σ : Γ) : ∃ y : D.B, L.i (ofMul y) = L.a σ x.val - x.val := x.property.1 σ
  choose y hy using hl
  obtain ⟨c,hc⟩ := x.property.2
  have hloc : IsLocallyConstant y := by
    have he : y = (fun T : U →L[ℝ] U => (Function.invFun L.i (T x.val - x.val)).toMul) ∘ L.a := by
      funext σ
      rw [Function.comp_apply, ← hy, Function.leftInverse_invFun L.injI]
      rfl
    rw [he]
    exact L.loc.comp _
  have hz : D.IsCycle (1,y,c.toMul) := by
    refine ⟨IsLocallyConstant.one, hloc, ?_, ?_, ?_⟩
    · simp
    · intro σ τ
      change D.β σ (y τ) * y σ = D.f 1 * y (σ * τ)
      rw [map_one, one_mul]
      apply ofMul.injective
      apply L.injI
      rw [ofMul_mul, map_add, L.actI, hy, hy, hy, map_sub, sub_add_sub_cancel, map_mul]
      rfl
    · intro σ
      change D.γ σ c.toMul = D.g (y σ) * c.toMul
      apply ofMul.injective
      apply L.injJ
      rw [ofMul_mul, map_add, L.actJ, L.square, hy, map_sub, L.intertwine,
        ofMul_toMul, hc, sub_add_cancel]
  exact ⟨⟨(1,y,c.toMul),hz⟩, hy, hc⟩

variable [Subsingleton D.A]

private theorem unique_cycle {x : L.logs} {z z' : D.cycles}
    (hz : L.Represents x z) (hz' : L.Represents x z') : z = z' := by
  apply Subtype.ext
  refine Prod.ext (Subsingleton.elim _ _) (Prod.ext (funext fun σ => ?_) ?_)
  · exact ofMul.injective (L.injI ((hz.1 σ).trans (hz'.1 σ).symm))
  · exact ofMul.injective (L.injJ (hz.2.trans hz'.2.symm))

private def connecting : L.logs →+ Additive D.H0 where
  toFun x := ofMul (D.classOf (L.exists_cycle x).choose)
  map_zero' := by
    have h : L.Represents 0 1 := ⟨by simp, by simp⟩
    rw [L.unique_cycle (L.exists_cycle 0).choose_spec h, map_one, ofMul_one]
  map_add' x y := by
    obtain ⟨hx,hx'⟩ := (L.exists_cycle x).choose_spec
    obtain ⟨hy,hy'⟩ := (L.exists_cycle y).choose_spec
    have h : L.Represents (x+y) ((L.exists_cycle x).choose * (L.exists_cycle y).choose) := by
      constructor
      · intro σ
        simp only [Subgroup.coe_mul, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, ofMul_mul,
          map_add, hx, hy, AddSubgroup.coe_add, add_sub_add_comm]
      · simp only [Subgroup.coe_mul, Prod.snd_mul, ofMul_mul, map_add, hx', hy',
          AddSubgroup.coe_add]
    rw [L.unique_cycle (L.exists_cycle (x+y)).choose_spec h, map_mul, ofMul_mul]

private theorem connecting_eq {x : L.logs} {z : D.cycles} (h : L.Represents x z) :
    L.connecting x = ofMul (D.classOf z) :=
  congrArg (fun t => ofMul (D.classOf t)) (L.unique_cycle (L.exists_cycle x).choose_spec h)

variable [CompactSpace Γ]

omit [Subsingleton D.A] in
private theorem average (d : Γ → U) (hd : IsLocallyConstant d)
    (hc : ∀ σ τ, L.a σ (d τ) + d σ = d (σ * τ)) :
    ∃ u, ∀ σ, L.a σ u - u = d σ := by
  classical
  let s := hd.range_finite.toFinset
  have hs (x : U) : x ∈ s ↔ ∃ σ, d σ = x := Set.Finite.mem_toFinset _
  have hn : (s.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ⟨d 1, (hs _).mpr ⟨1, rfl⟩⟩).ne'
  let t := ∑ x ∈ s, x
  refine ⟨-((s.card : ℝ)⁻¹ • t), fun σ => ?_⟩
  have ha : ∑ x ∈ s, (L.a σ x + d σ) = t := by
    refine Finset.sum_bij (fun x _ => L.a σ x + d σ) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro x hx
      obtain ⟨τ,rfl⟩ := (hs x).mp hx
      exact (hs _).mpr ⟨σ * τ, (hc σ τ).symm⟩
    · intro x _ y _ he
      have hi (w : U) : L.a σ⁻¹ (L.a σ w) = w := by
        change (L.a σ⁻¹ * L.a σ) w = w
        rw [← map_mul, inv_mul_cancel, map_one]
        rfl
      simpa only [hi] using congrArg (L.a σ⁻¹) (add_right_cancel he)
    · intro x hx
      obtain ⟨τ,rfl⟩ := (hs x).mp hx
      exact ⟨d (σ⁻¹ * τ), (hs _).mpr ⟨_, rfl⟩, by rw [hc, mul_inv_cancel_left]⟩
  rw [Finset.sum_add_distrib, ← map_sum, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ] at ha
  change L.a σ t + _ = t at ha
  rw [map_neg, map_smul, neg_sub_neg, ← smul_sub, ← eq_sub_iff_add_eq'.mpr ha,
    inv_smul_smul₀ hn]

private theorem connecting_surjective
    (hs : ∀ v, (∀ σ, L.b σ v = v) → ∃ u, (∀ σ, L.a σ u = u) ∧ L.F u = v) :
    Function.Surjective L.connecting := by
  intro q
  obtain ⟨q,rfl⟩ := ofMul.surjective q
  induction q using QuotientGroup.induction_on with
  | _ z =>
    let d := fun σ => L.i (ofMul (z.val.2.1 σ))
    have hd : IsLocallyConstant d := z.property.2.1.comp (L.i ∘ ofMul)
    have hc (σ τ : Γ) : L.a σ (d τ) + d σ = d (σ * τ) := by
      have he := z.property.2.2.2.1 σ τ
      rw [Subsingleton.elim (z.val.1 (σ,τ)) 1, map_one, one_mul] at he
      unfold d
      rw [← L.actI, ← map_add, ← ofMul_mul, he]
    obtain ⟨u,hu⟩ := L.average d hd hc
    have hinv (σ : Γ) : L.b σ (L.j (ofMul z.val.2.2) - L.F u) =
        L.j (ofMul z.val.2.2) - L.F u := by
      rw [map_sub, ← L.actJ, z.property.2.2.2.2, ofMul_mul, map_add,
        L.square, ← L.intertwine]
      change L.F (d σ) + _ - _ = _
      rw [← hu, map_sub]
      abel
    obtain ⟨v,hv,hF⟩ := hs _ hinv
    have hmid (σ : Γ) : d σ = L.a σ (u + v) - (u + v) := by
      rw [map_add, hv, add_sub_add_right_eq_sub, hu]
    have hlast : L.j (ofMul z.val.2.2) = L.F (u+v) := by
      rw [map_add, hF, add_sub_cancel]
    let x : L.logs := ⟨u+v, fun σ => ⟨ofMul (z.val.2.1 σ), hmid σ⟩, _, hlast⟩
    exact ⟨x, L.connecting_eq (z := z) ⟨hmid,hlast⟩⟩

private def vectors : AddSubgroup L.logs where
  carrier := {x | (∀ σ, L.a σ x.val = x.val) ∧ L.F x.val = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    exact ⟨fun σ => by simp [hx,hy], by simp [hx',hy']⟩
  neg_mem' := by
    rintro x ⟨hx,hx'⟩
    exact ⟨fun σ => by simp [hx], by simp [hx']⟩

omit [Subsingleton D.A] in
private theorem vectors_open : IsOpen (L.vectors : Set L.logs) := by
  let _ := L.discreteI
  let _ := L.discreteJ
  have he : ∀ᶠ x : L.logs in 𝓝 0, ∀ T ∈ Set.range L.a, T x.val = x.val := by
    apply (Filter.eventually_all_finite L.loc.range_finite).mpr
    rintro _ ⟨σ,rfl⟩
    let g : L.logs → L.i.range := fun x => ⟨L.a σ x.val - x.val, x.property.1 σ⟩
    have hg : Continuous g :=
      ((L.a σ).continuous.comp continuous_subtype_val |>.sub continuous_subtype_val).subtype_mk _
    have h0 : g 0 = 0 := Subtype.ext (by simp [g])
    have hn := (isOpen_discrete ({0} : Set L.i.range)).preimage hg
    filter_upwards [hn.mem_nhds (show (0 : L.logs) ∈ g ⁻¹' {0} from h0)] with x hx
    exact sub_eq_zero.mp (congrArg Subtype.val (show g x = 0 from hx))
  let f : L.logs → L.j.range := fun x => ⟨L.F x.val, x.property.2⟩
  have hf : Continuous f := (L.F.continuous.comp continuous_subtype_val).subtype_mk _
  have h0 : f 0 = 0 := Subtype.ext (by simp [f])
  have hn := (isOpen_discrete ({0} : Set L.j.range)).preimage hf
  apply L.vectors.isOpen_of_mem_nhds (g := 0)
  filter_upwards [he, hn.mem_nhds (show (0 : L.logs) ∈ f ⁻¹' {0} from h0)] with x hx hx'
  exact ⟨fun σ => hx _ ⟨σ,rfl⟩, congrArg Subtype.val (show f x = 0 from hx')⟩

omit [Subsingleton D.A] [CompactSpace Γ] in
private theorem vectors_preconnected : IsPreconnected (L.vectors : Set L.logs) := by
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  have h (z : L.logs) (hz : z ∈ L.vectors) :
      ∃ s : Set L.logs, s ⊆ L.vectors ∧ IsPreconnected s ∧ z ∈ s ∧ 0 ∈ s := by
    have hlin (t : ℝ) : (∀ σ, L.a σ (t • z.val) = t • z.val) ∧ L.F (t • z.val) = 0 :=
      ⟨fun σ => by rw [map_smul, hz.1 σ], by rw [map_smul, hz.2, smul_zero]⟩
    let f : ℝ → L.logs := fun t => ⟨t • z.val, fun σ => by rw [(hlin t).1 σ, sub_self]; simp,
      by rw [(hlin t).2]; simp⟩
    have hf : Continuous f := (continuous_id.smul continuous_const).subtype_mk _
    refine ⟨Set.range f, ?_, isPreconnected_range hf, ⟨1, ?_⟩, ⟨0, ?_⟩⟩
    · rintro _ ⟨t,rfl⟩
      exact hlin t
    · exact Subtype.ext (one_smul ℝ z.val)
    · exact Subtype.ext (zero_smul ℝ z.val)
  obtain ⟨s,hs,hs',hxs,h0s⟩ := h x hx
  obtain ⟨t,ht,ht',hyt,h0t⟩ := h y hy
  exact ⟨s ∪ t, Set.union_subset hs ht, Or.inl hxs, Or.inr hyt, hs'.union 0 h0s h0t ht'⟩

omit [CompactSpace Γ] in
private theorem kernel_iff (x : L.logs) :
    L.connecting x = 0 ↔ ∃ y ∈ L.vectors, (x-y : L.logs).val ∈ L.i.range := by
  obtain ⟨z,hz⟩ := L.exists_cycle x
  rw [L.connecting_eq hz]
  change (↑z : D.H0) = 1 ↔ _
  rw [QuotientGroup.eq_one_iff]
  change (∃ y, D.boundary y = z.val) ↔ _
  constructor
  · rintro ⟨⟨u,b⟩,hu⟩
    have hm (σ : Γ) : D.β σ b / b = z.val.2.1 σ := by
      have h : D.f (u σ) * D.β σ b / b = z.val.2.1 σ := congrArg (fun w => w.2.1 σ) hu
      rwa [Subsingleton.elim (u σ) 1, map_one, one_mul] at h
    have hl : D.g b = z.val.2.2 := congrArg (fun w => w.2.2) hu
    let v := x.val - L.i (ofMul b)
    have hv (σ : Γ) : L.a σ v = v := by
      have h := hz.1 σ
      rw [← hm, ofMul_div, map_sub, L.actI] at h
      unfold v
      rw [map_sub, sub_eq_iff_eq_add.mp h.symm]
      abel
    have hF : L.F v = 0 := by
      unfold v
      rw [map_sub, ← L.square, hl, hz.2, sub_self]
    let y : L.logs := ⟨v, fun σ => by rw [hv, sub_self]; simp, by rw [hF]; simp⟩
    exact ⟨y, ⟨hv,hF⟩, ofMul b, (sub_sub_cancel x.val (L.i (ofMul b))).symm⟩
  · rintro ⟨y,hy,b,hb⟩
    change L.i (ofMul b.toMul) = x.val - y.val at hb
    refine ⟨(1,b.toMul), Prod.ext (Subsingleton.elim _ _) (Prod.ext (funext fun σ => ?_) ?_)⟩
    · change D.f 1 * D.β σ b.toMul / b.toMul = z.val.2.1 σ
      rw [map_one, one_mul]
      apply ofMul.injective
      apply L.injI
      rw [ofMul_div, map_sub, L.actI, hb, map_sub, hy.1 σ, hz.1, sub_sub_sub_cancel_right]
    · change D.g b.toMul = z.val.2.2
      apply ofMul.injective
      apply L.injJ
      rw [L.square, hb, map_sub, hy.2, sub_zero, hz.2]

variable {M : Type w} [AddCommGroup M] {ρ : Representation ℤ Γ M}
  (p : L.logs →+ Additive (fixedDual ρ))

private theorem same_kernel (hp : Continuous p) (ho : IsOpenMap p)
    (hk : ∀ x, p x = 0 ↔ x.val ∈ L.i.range) :
    L.connecting.ker = ((MonoidHom.toAdditive (component ρ)).comp p).ker := by
  have hNeutral : (L.vectors.map p : Set (Additive (fixedDual ρ))) = connectedComponent 0 := by
    have hopen : IsOpen (L.vectors.map p : Set (Additive (fixedDual ρ))) :=
      ho _ L.vectors_open
    have hcl : IsClopen (L.vectors.map p : Set (Additive (fixedDual ρ))) :=
      ⟨(L.vectors.map p).isClosed_of_isOpen hopen, hopen⟩
    have hpre : IsPreconnected (L.vectors.map p : Set (Additive (fixedDual ρ))) :=
      L.vectors_preconnected.image _ hp.continuousOn
    exact Set.Subset.antisymm (hpre.subset_connectedComponent (zero_mem _))
      (hcl.connectedComponent_subset (zero_mem _))
  ext x
  change L.connecting x = 0 ↔ ((p x).toMul : Components ρ) = 1
  rw [L.kernel_iff, QuotientGroup.eq_one_iff]
  change _ ↔ p x ∈ connectedComponent (0 : Additive (fixedDual ρ))
  rw [← hNeutral]
  constructor
  · rintro ⟨y,hy,hxy⟩
    have h := (hk _).mpr hxy
    rw [map_sub, sub_eq_zero] at h
    exact ⟨y,hy,h.symm⟩
  · rintro ⟨y,hy,hxy⟩
    exact ⟨y,hy,(hk _).mp (by rw [map_sub, hxy, sub_self])⟩

end Tamagawa.LogDiagram

private theorem identify_quotients {X Y Z : Type*} [AddCommGroup X] [CommGroup Y] [CommGroup Z]
    (f : X →+ Additive Y) (g : X →+ Additive Z)
    (hf : Function.Surjective f) (hg : Function.Surjective g) (h : f.ker = g.ker) :
    ∃ e : Y ≃* Z, ∀ x, e (f x).toMul = (g x).toMul := by
  let a := QuotientAddGroup.quotientKerEquivOfSurjective f hf
  let b := QuotientAddGroup.quotientKerEquivOfSurjective g hg
  let c := QuotientAddGroup.quotientAddEquivOfEq h
  let e := a.symm.trans (c.trans b)
  refine ⟨AddEquiv.toMultiplicative e, fun x => ?_⟩
  change (b (c (a.symm (a ↑x)))).toMul = _
  rw [a.symm_apply_apply]
  rfl

/-- The component of the exponential of a logarithmic representative
depends only on its class, and this gives the isomorphism of VII.7.14(3). -/
theorem tamagawaComponents : TamagawaComponentsStatement.{u, v, w} := by
  intro Γ _ _ _ D _ U V _ _ _ _ L M _ ρ p hs hsur hp ho hk
  have hc : Function.Surjective (MonoidHom.toAdditive (component ρ)) := by
    intro z
    obtain ⟨t,ht⟩ := QuotientGroup.mk'_surjective
      (Subgroup.connectedComponentOfOne (fixedDual ρ)) z.toMul
    exact ⟨ofMul t, congrArg ofMul ht⟩
  obtain ⟨e,he⟩ := identify_quotients L.connecting ((MonoidHom.toAdditive (component ρ)).comp p)
    (L.connecting_surjective hs) (hc.comp hsur) (L.same_kernel p hp ho hk)
  refine ⟨e, fun x z hz => ?_⟩
  have h := he x
  rw [L.connecting_eq hz] at h
  exact h

end Langlands.Stabilization.Descent
