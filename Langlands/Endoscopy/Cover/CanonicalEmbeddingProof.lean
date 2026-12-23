import Langlands.Endoscopy.Cover.CanonicalEmbeddingPinningChange
import Langlands.Endoscopy.Cover.PinnedTitsProductProof

/-! # Kaletha's canonical L-embedding: proof of `CanonicalEmbeddingStatement` -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical

namespace Langlands.Endoscopy.Cover

open LocalDuality TransferFactor Parameter Generic

universe u v w

namespace CanonicalEmbedding

section Twist

variable {W : Type*} [Group W] {n : ℕ} {grp : Subgroup (ComplexGL n × W)}
  {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootPairing ι ℤ X Y} [Fintype ι]
  [P.IsReduced] {Γ : Type*} [Group Γ] {ρY : Representation ℤ Γ Y} {δ : Γ →* P.Aut}
  {q : W →* Γ} {b b' : P.Base} {j j' : (Multiplicative Y →* ℂˣ) →* ComplexGL n}
  {x x' : ι → Multiplicative ℂ →* ComplexGL n} {s s' : W → ComplexGL n}

omit [P.IsReduced] in
/-- The Tits signs of the dual Tits representatives are the signs `titsSigns` for the positivity
of the base. -/
theorem titsSign_eq_titsSigns (b : P.Base) (v w : P.weylGroup) :
    DualTits.titsSign b v w = titsSigns P b.IsPos v w := by
  unfold DualTits.titsSign DualTits.signSet titsSigns signProd
  refine Finset.prod_congr ?_ fun k _ => rfl
  ext k
  simp only [Finset.mem_filter]
  exact Iff.rfl

omit [Fintype ι] [P.IsReduced] in
/-- If `(g, μ)` relates two twisted pinnings, then `s(w)` acting as `g_w` and `s'(w)` acting as
`g'_w` satisfy `g_w μ = μ g'_w`. -/
theorem twist_aut_mul_eq (H : DualTits.TwistData grp P b ρY δ q j x s)
    (H' : DualTits.TwistData grp P b' ρY δ q j' x' s') {g : ComplexGL n} {μ : P.weylGroup}
    (hj : ∀ t, j' t = g * j (autDual P μ t) * g⁻¹) (hs : ∀ w, s' w = g * s w * g⁻¹) (w : W) :
    H.aut w * μ = μ * H'.aut w := by
  apply autDual_injective
  intro t
  apply H.splitting.injective
  have e1 := H'.conj_section w t
  simp only [hj, hs] at e1
  have e3 : g * (s w * j (autDual P μ t) * (s w)⁻¹) * g⁻¹ =
      g * j (autDual P μ (DualTits.autDual P (H'.aut w) t)) * g⁻¹ := by
    rw [← e1]
    group
  have e2 := mul_left_cancel (mul_right_cancel e3)
  calc j (autDual P (H.aut w * μ) t) = s w * j (autDual P μ t) * (s w)⁻¹ :=
        (H.conj_section w (autDual P μ t)).symm
    _ = j (autDual P μ (DualTits.autDual P (H'.aut w) t)) := e2
    _ = j (autDual P (μ * H'.aut w) t) := rfl

/-- **Change of pinning for twisted pinnings.** If `(g, μ)` carries `(b, j, x)` to `(b', j', x')`
and `s' = Int(g) ∘ s`, then `h = g n(μ) j(u)` conjugates `j(z) n(ω_w) s(w)` into
`j'(z c) n'(ω'_w) s'(w)`, where `c` is the gauge-change product at `δ(q w)` and `u` the product
over the roots made negative by `μ`. -/
theorem twist_conj (hpos : ∀ k, b.IsPos (negIdx P k) ↔ ¬ b.IsPos k)
    (H : DualTits.TwistData grp P b ρY δ q j x s)
    (H' : DualTits.TwistData grp P b' ρY δ q j' x' s') {g : ComplexGL n} {μ : P.weylGroup}
    (htr : IsPinningTransport grp P b b' j j' x x' g μ) (hs : ∀ w, s' w = g * s w * g⁻¹)
    (w : W) (z : Multiplicative Y →* ℂˣ) :
    j' (z * gaugeSigns P b.IsPos (fun k => b.IsPos ((μ : P.Aut).indexEquiv k)) (δ (q w))) *
        DualTits.tits H'.lifts (H'.omega w) * s' w =
      (g * DualTits.tits H.lifts μ * j (negSigns P b.IsPos μ)) *
        (j z * DualTits.tits H.lifts (H.omega w) * s w) *
        (g * DualTits.tits H.lifts μ * j (negSigns P b.IsPos μ))⁻¹ := by
  have hroot := H.splitting.root_hom
  have E := twist_aut_mul_eq H H' htr.2.2.1 hs w
  have hτ : H.aut w = ((H.omega w : P.Aut))⁻¹ * δ (q w) := rfl
  have hτ' : H'.aut w = ((H'.omega w : P.Aut))⁻¹ * δ (q w) := rfl
  -- The Tits element of the second pinning, transported back to the first one.
  have ha'g : DualTits.tits H'.lifts (H'.omega w) =
      g * DualTits.tits H.lifts (μ * H'.omega w * μ⁻¹) * g⁻¹ := by
    have hm := isDualTitsElement_conj htr.symm (DualTits.tits_spec H'.lifts (H'.omega w))
    simp only [inv_inv] at hm
    rw [← DualTits.eq_tits H.lifts hm]
    group
  have hν : ((μ * H'.omega w * μ⁻¹ : P.weylGroup) : P.Aut) =
      μ * δ (q w) * (μ : P.Aut)⁻¹ * (((H.omega w : P.Aut))⁻¹ * δ (q w))⁻¹ := by
    have E' : (H'.omega w : P.Aut) = δ (q w) * (μ : P.Aut)⁻¹ * (H.aut w)⁻¹ * μ := by
      calc (H'.omega w : P.Aut) = δ (q w) * ((μ : P.Aut)⁻¹ * (μ * H'.aut w))⁻¹ := by
            rw [hτ']; group
        _ = δ (q w) * ((μ : P.Aut)⁻¹ * (H.aut w * μ))⁻¹ := by rw [E]
        _ = δ (q w) * (μ : P.Aut)⁻¹ * (H.aut w)⁻¹ * μ := by group
    simp only [Subgroup.coe_mul, InvMemClass.coe_inv]
    rw [E', hτ]
    group
  have hνv : μ * H'.omega w * μ⁻¹ * Langlands.Group.RootBase.weylConj P (H.aut w) μ =
      μ * H.omega w := by
    apply Subtype.ext
    rw [Subgroup.coe_mul, hν, Langlands.Group.RootBase.coe_weylConj, hτ]
    simp only [Subgroup.coe_mul]
    group
  have key := conj_eq_of_titsSigns P b.IsPos hpos μ (H.omega w) (δ (q w))
    ((μ * H'.omega w * μ⁻¹ : P.weylGroup) : P.Aut)
    (Langlands.Group.RootBase.weylConj P (H.aut w) μ : P.Aut)
    (fun k => H.isPos_aut_iff w k) hν rfl j
    (DualTits.tits H.lifts μ) (DualTits.tits H.lifts (H.omega w))
    (DualTits.tits H.lifts (μ * H'.omega w * μ⁻¹))
    (DualTits.tits H.lifts (Langlands.Group.RootBase.weylConj P (H.aut w) μ))
    (DualTits.tits H.lifts (μ * H.omega w)) (s w)
    (fun t => DualTits.tits_conj H.lifts μ t) (fun t => DualTits.tits_conj H.lifts _ t)
    (fun t => H.conj_section w t) (H.section_tits w μ)
    (by rw [DualTits.tits_mul_tits hroot H.lifts, titsSign_eq_titsSigns])
    (by rw [DualTits.tits_mul_tits hroot H.lifts, titsSign_eq_titsSigns, hνv]) z
  rw [htr.2.2.1, ha'g, hs]
  calc _ = g * (j (autDual P μ
        (z * gaugeSigns P b.IsPos (fun k => b.IsPos ((μ : P.Aut).indexEquiv k)) (δ (q w)))) *
          DualTits.tits H.lifts (μ * H'.omega w * μ⁻¹) * s w) * g⁻¹ := by group
    _ = _ := by rw [key]; group

end Twist

section Change

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {i : T.toGrp ⟶ G} {I : Type v} [Fintype I] {P : SplitPairing F K T I} [P.IsReduced]

/-- Positivity for a base is transported by an automorphism carrying its simple roots onto those
of another base. -/
theorem isPos_transport {b b' : P.Base} (μ : P.Aut)
    (hb : ∀ a, a ∈ b'.support ↔ μ.indexEquiv a ∈ b.support) (k : I) :
    b'.IsPos k ↔ b.IsPos (μ.indexEquiv k) := by
  rw [← _root_.Langlands.Endoscopy.Cover.basePositive_root_iff b' k,
    basePositive_transport P μ b b' hb k,
    _root_.Langlands.Endoscopy.Cover.basePositive_root_iff b]

/-- A root is positive exactly when its negative is not. -/
theorem isPos_negIdx (b : P.Base) (k : I) : b.IsPos (negIdx P k) ↔ ¬ b.IsPos k := by
  rw [← _root_.Langlands.Endoscopy.Cover.basePositive_root_iff b,
    ← _root_.Langlands.Endoscopy.Cover.basePositive_root_iff b, root_negIdx,
    basePositive_neg_iff]

variable (hG : IsConnectedReductive G) (hi : IsMaximalTorus i)
  (hT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp)
  (hcl : IsClosedImmersion ((GroupScheme.baseChange (algebraBaseMap F K)).map i).hom.hom.left)
  (hP : IsSplitPairingOf i P)

/-- The gauge change between the base gauges of `b` and of `b'`, where `b'` has the positivity of
`b` transported by `μ`, is the product `gaugeSigns` for the Galois automorphism of `P`. -/
theorem character_gaugeChange {b b' : P.Base} (μ : P.Aut)
    (hb : ∀ k, b'.IsPos k ↔ b.IsPos (μ.indexEquiv k)) (p r : (CoverDatum.ofRoots hG hi hT).Gauge)
    (hp : IsBaseGauge (CoverDatum.ofRoots hG hi hT) P b p)
    (hr : IsBaseGauge (CoverDatum.ofRoots hG hi hT) P b' r) (σ : K ≃ₐ[F] K) :
    AnalyticDual.character _ ((CoverDatum.ofRoots hG hi hT).gaugeChange p r σ) =
      gaugeSigns P b.IsPos (fun k => b.IsPos (μ.indexEquiv k))
        (IsRootDatumOf.galoisRootDatumActionOfClosedSplitTorus F K i hT hcl hP σ) := by
  have hpos : ∀ β, hP.rootIndex β ∈ p.pos ↔ b.IsPos β := fun β =>
    (hp _).trans (_root_.Langlands.Endoscopy.Cover.basePositive_root_iff b β)
  have hrpos : ∀ β, hP.rootIndex β ∈ r.pos ↔ b.IsPos (μ.indexEquiv β) := fun β =>
    ((hr _).trans (_root_.Langlands.Endoscopy.Cover.basePositive_root_iff b' β)).trans (hb β)
  have hact : ∀ β, (CoverDatum.ofRoots hG hi hT).act σ⁻¹ (hP.rootIndex β) =
      hP.rootIndex ((IsRootDatumOf.galoisRootDatumActionOfClosedSplitTorus F K i hT hcl hP
        σ)⁻¹.indexEquiv β) := fun β => by
    rw [ofRoots_act_rootIndex hG hi hT hcl hP, map_inv]
  unfold CoverDatum.gaugeChange gaugeSigns signProd
  rw [MulEquiv.apply_symm_apply]
  symm
  refine Finset.prod_bijective hP.rootIndex hP.rootIndex_bijective (fun β => ?_) (fun β _ => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.Finite.mem_toFinset,
      Set.mem_univ, hact, hpos, hrpos]
  · change tensorPoint P.toLinearMap (-1) (P.root β) =
      tensorPoint (latticePairing _) (-1) (P.root β)
    rw [hP.1]

variable {W : Type w} [Group W] [TopologicalSpace W] (q : W →ₜ* (K ≃ₐ[F] K)) (L : MatrixLGroup W)

include hcl hP in
/-- **Change of pinning.** The canonical embeddings of two related pinned realizations are
conjugate under the dual group, after the gauge change between their base gauges. -/
theorem pinningChange (C : (CoverDatum.ofRoots hG hi hT).TitsSystem) (b : P.Base)
    {j : SplitDual F K T →* ComplexGL L.n} {x : I → Multiplicative ℂ →* ComplexGL L.n}
    {s : W → ComplexGL L.n} (hR : IsPinnedRealization P b q L j x s)
    {p : (CoverDatum.ofRoots hG hi hT).Gauge} {η : weilPullback (C.cocycle p) q →ₜ* L.group}
    (hη : IsCanonicalEmbedding C P b q L j x s p η) {b' : P.Base}
    {j' : SplitDual F K T →* ComplexGL L.n} {x' : I → Multiplicative ℂ →* ComplexGL L.n}
    {s' : W → ComplexGL L.n} (hR' : IsPinnedRealization P b' q L j' x' s')
    (hrel : RelatedPinnings P b L j x s b' j' x' s') {r : (CoverDatum.ofRoots hG hi hT).Gauge}
    {η' : weilPullback (C.cocycle r) q →ₜ* L.group}
    (hη' : IsCanonicalEmbedding C P b' q L j' x' s' r η') :
    ∃ h : L.dual, ∀ z w,
      η' (weilPoint (C.cocycle r) q (z * (CoverDatum.ofRoots hG hi hT).gaugeChange p r (q w)) w) =
        L.includeDual h * η (weilPoint (C.cocycle p) q z w) * (L.includeDual h)⁻¹ := by
  have H : DualTits.TwistData L.group P b (torusAction F K T)
      (IsRootDatumOf.galoisRootDatumActionOfClosedSplitTorus F K i hT hcl hP) q.toMonoidHom j x s :=
    ⟨hR.splitting, ⟨hR.simple.1, hR.simple.2⟩, fun _ => rfl, hR.stable⟩
  have H' : DualTits.TwistData L.group P b' (torusAction F K T)
      (IsRootDatumOf.galoisRootDatumActionOfClosedSplitTorus F K i hT hcl hP) q.toMonoidHom
      j' x' s' :=
    ⟨hR'.splitting, ⟨hR'.simple.1, hR'.simple.2⟩, fun _ => rfl, hR'.stable⟩
  obtain ⟨hp, -, a, ha, hηv⟩ := hη
  obtain ⟨hr, -, a', ha', hη'v⟩ := hη'
  have haw : ∀ w, a w = DualTits.tits H.lifts (H.omega w) := fun w =>
    (H.eq_of_isGaloisWeylTwist (ha w).choose_spec).2
  have ha'w : ∀ w, a' w = DualTits.tits H'.lifts (H'.omega w) := fun w =>
    (H'.eq_of_isGaloisWeylTwist (ha' w).choose_spec).2
  obtain ⟨g, μ, hb, hj, hx, hs⟩ := hrel
  have htr : IsPinningTransport L.group P b b' j j' x x' g.val μ := ⟨g.property, hb, hj, hx⟩
  have hbpos : ∀ k, b'.IsPos k ↔ b.IsPos ((μ : P.Aut).indexEquiv k) :=
    isPos_transport (μ : P.Aut) htr.2.1
  have hmem : g.val * DualTits.tits H.lifts μ * j (negSigns P b.IsPos μ) ∈ L.dual :=
    L.dual.mul_mem (L.dual.mul_mem g.property (DualTits.tits_mem hR.splitting.root_hom H.lifts μ))
      (hR.splitting.torus_mem _)
  refine ⟨⟨_, hmem⟩, fun z w => Subtype.ext ?_⟩
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, hηv, hη'v]
  refine Prod.ext ?_ ?_
  swap
  · change w = 1 * w * 1⁻¹
    group
  change j' _ * a' w * s' w = (g.val * DualTits.tits H.lifts μ * j (negSigns P b.IsPos μ)) *
    (j (AnalyticDual.character _ z) * a w * s w) *
    (g.val * DualTits.tits H.lifts μ * j (negSigns P b.IsPos μ))⁻¹
  rw [map_mul (AnalyticDual.character _) z,
    character_gaugeChange hG hi hT hcl hP (μ : P.Aut) hbpos p r hp hr (q w), haw, ha'w]
  exact twist_conj (isPos_negIdx b) H H' htr hs w _

end Change

end CanonicalEmbedding

open CanonicalEmbedding in
/-- **Kaletha's canonical L-embedding** (Kaletha, §4.1): uniqueness of the base gauge, existence
and uniqueness of the canonical embedding and of the parameter twists, and conjugacy of the
embeddings of related pinnings after the gauge change. -/
theorem canonicalEmbedding : CanonicalEmbeddingStatement := by
  intro F K _ _ _ _ _ _ G _ _ T i hG hi hT I _ P _ hP b W _ _ _ q hq L j x s hR C
  have hcl : IsClosedImmersion
      ((GroupScheme.baseChange (algebraBaseMap F K)).map i).hom.hom.left :=
    hi.2.1.baseChange (algebraBaseMap F K)
  have hL := pinnedTitsProduct F K G T i hG hi hT I P hP b W q hq L j x s hR
  refine ⟨existsUnique_isBaseGauge hG hi hT P hP b, fun p hp =>
    ⟨existsUnique_canonicalEmbedding C P b q L j x s hR hL p hp,
      fun φ => existsUnique_parameterTwist _ q φ, ?_⟩⟩
  intro η hη b' j' x' s' hR' hrel r η' hη'
  exact pinningChange hG hi hT hcl hP q L C b hR hη hR' hrel hη'

end Langlands.Endoscopy.Cover
