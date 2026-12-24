import Langlands.Endoscopy.Cover.RootChiParameter
import Langlands.Endoscopy.Cover.CanonicalEmbeddingConstruction

/-! # The root χ-data cochain: proof of `RootChiParameterStatement`

For the cover datum `CoverDatum.ofRoots` of the absolute roots of a maximal torus, the Weil
choices of Kaletha's Lemma 3.4.4 are the choices of Langlands–Shelstad §2.5, the signed-set
characters are the χ-data, and in the base gauge the signed-set cochain is the cochain `r_p` of
LS §2.5 for the gauge of the base. -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical

namespace Langlands.Endoscopy.Cover

open LocalDuality TransferFactor

universe u v w

namespace RootChiParameter

section Choice

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {R : Type v} [Finite R]
  (D : CoverDatum F K T R) {W : Type w} [Group W] [TopologicalSpace W]
  (q : W →ₜ* (K ≃ₐ[F] K))

/-- LS §2.5: the indices `σ_t⁻¹ a`, for `a` running through representatives of the signed orbits
and `t` through right coset representatives of `W_{±a}`, contain exactly one element of every
opposite pair. -/
theorem choice_flip (reps : Finset R) (trans : R → Finset W)
    (horbit : ∀ b, ∃! a, a ∈ reps ∧ ∃ w, b = D.act (q w) a ∨ b = D.neg (D.act (q w) a))
    (htrans : ∀ a ∈ reps, IsRightTransversalIn (D.weilPairFix q a) Set.univ (trans a : Set W))
    (b : R) :
    (∃ a ∈ reps, ∃ t ∈ trans a, D.neg b = D.act (q t)⁻¹ a) ↔
      ¬ ∃ a ∈ reps, ∃ t ∈ trans a, b = D.act (q t)⁻¹ a := by
  constructor
  · rintro ⟨a, ha, t, ht, hb⟩ ⟨a', ha', t', ht', hb'⟩
    obtain ⟨c, -, hc⟩ := horbit b
    have e1 : a' = c := hc a' ⟨ha', t'⁻¹, Or.inl (by rw [map_inv q]; exact hb')⟩
    have e2 : a = c := hc a ⟨ha, t⁻¹, Or.inr (by rw [map_inv q, ← hb, D.invol])⟩
    obtain rfl : a' = a := e1.trans e2.symm
    have key : D.act (q (t' * t⁻¹)) a' = D.neg a' := by
      rw [map_mul, map_inv q, map_mul, Equiv.Perm.mul_apply, ← hb, D.commute, hb',
        ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]
    obtain ⟨u, -, hu⟩ := (htrans a' ha').2 t' (Set.mem_univ _)
    have h1 : t = u := hu t ⟨ht, Or.inr key⟩
    have h2 : t' = u := hu t' ⟨ht', by rw [mul_inv_cancel]; exact (D.weilPairFix q a').one_mem⟩
    rw [h1, ← h2] at hb
    exact D.free b (hb.trans hb'.symm)
  · intro hnot
    obtain ⟨a, ⟨ha, w, hw⟩, -⟩ := horbit b
    obtain ⟨t, ⟨ht, htw⟩, -⟩ := (htrans a ha).2 w⁻¹ (Set.mem_univ _)
    have htw' : D.act (q (w⁻¹ * t⁻¹)) a = a ∨ D.act (q (w⁻¹ * t⁻¹)) a = D.neg a := htw
    have e : D.act (q t)⁻¹ a = D.act (q w) (D.act (q (w⁻¹ * t⁻¹)) a) := by
      rw [← Equiv.Perm.mul_apply, ← map_mul, ← map_mul, mul_inv_cancel_left, map_inv q t]
    have hc : D.act (q t)⁻¹ a = D.act (q w) a ∨ D.act (q t)⁻¹ a = D.neg (D.act (q w) a) := by
      rcases htw' with h | h
      · exact Or.inl (by rw [e, h])
      · exact Or.inr (by rw [e, h, D.commute])
    refine ⟨a, ha, t, ht, ?_⟩
    rcases hw with hw | hw <;> rcases hc with hc | hc
    · exact absurd ⟨a, ha, t, ht, hw.trans hc.symm⟩ hnot
    · rw [hc, hw]
    · rw [hc, hw, D.invol]
    · exact absurd ⟨a, ha, t, ht, hw.trans hc.symm⟩ hnot

end Choice

/-- Evaluating a dependent extension of a function on a finite set at an element of the set. -/
theorem dite_val {X β : Type*} {S : Finset X} (f : S → β) (d : β) (a : S) :
    (if h : a.val ∈ S then f ⟨a.val, h⟩ else d) = f a := by
  rw [dite_eq_left a.property]

section Roots

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {i : T.toGrp ⟶ G} (hG : IsConnectedReductive G) (hi : IsMaximalTorus i)
  (hT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp)
  {W : Type w} [Group W] [TopologicalSpace W] (q : W →ₜ* (K ≃ₐ[F] K))

/-- The Weil group fixing a root of the cover datum of roots is `W_{+α}`. -/
theorem weilFix_ofRoots (a : ↥(rootFinset K i)) :
    (CoverDatum.ofRoots hG hi hT).weilFix q a =
      plusStabilizer q.toMonoidHom (characterLattice.galoisRepresentation F K T) a.val := by
  ext w
  exact Subtype.ext_iff

/-- The Weil group fixing an opposite pair of roots of the cover datum of roots is `W_{±α}`. -/
theorem weilPairFix_ofRoots (a : ↥(rootFinset K i)) :
    (CoverDatum.ofRoots hG hi hT).weilPairFix q a =
      pmStabilizer q.toMonoidHom (characterLattice.galoisRepresentation F K T) a.val := by
  ext w
  exact or_congr Subtype.ext_iff Subtype.ext_iff

/-- The units of the field of a root of the cover datum of roots are `F_α^×`. -/
theorem fieldUnits_ofRoots (a : ↥(rootFinset K i)) :
    (CoverDatum.ofRoots hG hi hT).fieldUnits a =
      rootFieldUnits (characterLattice.galoisRepresentation F K T) a.val := by
  ext x
  exact forall_congr' fun s => imp_congr_left Subtype.ext_iff

/-- The units of the field of an opposite pair of roots are `F_{±α}^×`. -/
theorem pairUnits_ofRoots (a : ↥(rootFinset K i)) :
    (CoverDatum.ofRoots hG hi hT).pairUnits a =
      pmRootFieldUnits (characterLattice.galoisRepresentation F K T) a.val := by
  ext x
  exact forall_congr' fun s => imp_congr_left (or_congr Subtype.ext_iff Subtype.ext_iff)

/-- The norm predicates of the cover datum of roots and of LS §2.5 agree. -/
theorem isNorm_ofRoots (a : ↥(rootFinset K i)) (x : Kˣ) :
    (CoverDatum.ofRoots hG hi hT).IsNorm a x ↔
      IsRootNorm (characterLattice.galoisRepresentation F K T) a.val x := by
  unfold CoverDatum.IsNorm IsRootNorm
  rw [fieldUnits_ofRoots]
  exact exists_congr fun y => and_congr_right fun _ =>
    exists_congr fun s => and_congr_left fun _ => Subtype.ext_iff

/-- Reciprocity on `W_{+α}` takes values in `F_α^×`. -/
theorem art_mem [TopologicalSpace K] {art : Subgroup W → W → Kˣ}
    (hArt : (CoverDatum.ofRoots hG hi hT).IsArtinFamily q art) (a : ↥(rootFinset K i)) {v : W}
    (hv : v ∈ plusStabilizer q.toMonoidHom (characterLattice.galoisRepresentation F K T) a.val) :
    art (plusStabilizer q.toMonoidHom (characterLattice.galoisRepresentation F K T) a.val) v ∈
      rootFieldUnits (characterLattice.galoisRepresentation F K T) a.val := by
  have h := hArt.field a v (by rwa [weilFix_ofRoots])
  rwa [weilFix_ofRoots, fieldUnits_ofRoots] at h

include hG hT in
/-- The roots of the cover datum are the roots of the split pairing. -/
theorem pairingRootFinset_eq {I : Type v} [Fintype I] {P : SplitPairing F K T I}
    (hP : IsSplitPairingOf i P) : pairingRootFinset P = rootFinset K i := by
  have hfin : (rootSet K i).Finite := roots_baseChange_finite hG i hT
  ext α
  rw [mem_rootFinset hfin]
  have h : α ∈ pairingRootFinset P ↔ α ∈ Set.range P.root := by simp [pairingRootFinset]
  rw [h, hP.2.1]
  rfl

/-- All components of `RootChiFormulas` for the cover datum of the roots of a maximal torus. -/
theorem rootChiFormulas [TopologicalSpace K] {I : Type v} [Fintype I] (P : SplitPairing F K T I)
    (hP : IsSplitPairingOf i P) (b : P.Base) (art : Subgroup W → W → Kˣ)
    (hArt : (CoverDatum.ofRoots hG hi hT).IsArtinFamily q art) :
    RootChiFormulas q art (CoverDatum.ofRoots hG hi hT) P b := by
  have hR := pairingRootFinset_eq hG hT hP
  unfold RootChiFormulas
  dsimp only
  rw [hR, hP.1]
  refine ⟨rfl, CanonicalEmbedding.existsUnique_isBaseGauge hG hi hT P hP b, ?_, ?_, ?_⟩
  · -- From the Weil choices of the cover datum to the choices of LS §2.5.
    intro A
    have hmem : ∀ α ∈ A.reps.map (Function.Embedding.subtype _),
        ∃ h : α ∈ rootFinset K i, (⟨α, h⟩ : ↥(rootFinset K i)) ∈ A.reps := by
      intro α hα
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hα
      exact ⟨a.property, ha⟩
    refine ⟨A.reps.map (Function.Embedding.subtype _),
      fun α => if h : α ∈ rootFinset K i then A.trans ⟨α, h⟩ else ∅,
      fun α => if h : α ∈ rootFinset K i then A.v₀ ⟨α, h⟩ else 1,
      fun α => if h : α ∈ rootFinset K i then A.v₁ ⟨α, h⟩ else 1, ⟨?_, ?_, ?_, ?_, ?_⟩,
      rfl, fun a _ => ⟨dite_val _ _ a, dite_val _ _ a, dite_val _ _ a⟩⟩
    · intro α hα
      obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hα
      exact a.property
    · intro β hβ
      obtain ⟨a, ⟨ha, w, hw⟩, huniq⟩ := A.orbit ⟨β, hβ⟩
      refine ⟨a.val, ⟨Finset.mem_map_of_mem _ ha, w, ?_⟩, ?_⟩
      · rcases hw with h | h
        · exact Or.inl (congrArg Subtype.val h)
        · exact Or.inr (congrArg Subtype.val h)
      · rintro α ⟨hα, w', hw'⟩
        obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp hα
        have e : a' = a := by
          refine huniq a' ⟨ha', w', ?_⟩
          rcases hw' with h | h
          · exact Or.inl (Subtype.ext h)
          · exact Or.inr (Subtype.ext h)
        rw [e]
        rfl
    · intro α hα
      obtain ⟨h, ha⟩ := hmem α hα
      rw [dite_eq_left h, ← weilPairFix_ofRoots hG hi hT q ⟨α, h⟩]
      exact A.transversal _ ha
    · intro α hα
      obtain ⟨h, ha⟩ := hmem α hα
      rw [dite_eq_left h, ← weilFix_ofRoots hG hi hT q ⟨α, h⟩]
      exact A.v₀_mem _ ha
    · intro α hα
      obtain ⟨h, ha⟩ := hmem α hα
      rw [dite_eq_left h, dite_eq_left h, ← weilFix_ofRoots hG hi hT q ⟨α, h⟩,
        ← weilPairFix_ofRoots hG hi hT q ⟨α, h⟩]
      exact A.pair_transversal _ ha
  · -- From the choices of LS §2.5 to the Weil choices of the cover datum.
    intro Λ S v₀ v₁ hc
    have hsub : ∀ α ∈ Λ, α ∈ rootFinset K i := fun α hα => hc.subset hα
    have hreps : ∀ a : ↥(rootFinset K i), a ∈ Λ.subtype (· ∈ rootFinset K i) ↔ a.val ∈ Λ :=
      fun a => Finset.mem_subtype
    have horbit : ∀ b', ∃! a, a ∈ Λ.subtype (· ∈ rootFinset K i) ∧ ∃ w,
        b' = (CoverDatum.ofRoots hG hi hT).act (q w) a ∨
          b' = (CoverDatum.ofRoots hG hi hT).neg ((CoverDatum.ofRoots hG hi hT).act (q w) a) := by
      intro b'
      obtain ⟨α, ⟨hα, w, hw⟩, huniq⟩ := hc.orbit b'.val b'.property
      refine ⟨⟨α, hsub α hα⟩, ⟨(hreps _).2 hα, w, ?_⟩, ?_⟩
      · rcases hw with h | h
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Subtype.ext h)
      · rintro a ⟨ha, w', hw'⟩
        apply Subtype.ext
        refine huniq a.val ⟨(hreps a).1 ha, w', ?_⟩
        rcases hw' with h | h
        · exact Or.inl (congrArg Subtype.val h)
        · exact Or.inr (congrArg Subtype.val h)
    have htrans : ∀ a ∈ Λ.subtype (· ∈ rootFinset K i), IsRightTransversalIn
        ((CoverDatum.ofRoots hG hi hT).weilPairFix q a) Set.univ ((S a.val : Finset W) : Set W) :=
      fun a ha => by
        rw [weilPairFix_ofRoots]
        exact hc.transversal a.val ((hreps a).1 ha)
    refine ⟨{ reps := Λ.subtype (· ∈ rootFinset K i)
              trans := fun a => S a.val
              v₀ := fun a => v₀ a.val
              v₁ := fun a => v₁ a.val
              gauge := ⟨{b' | ∃ a ∈ Λ.subtype (· ∈ rootFinset K i), ∃ t ∈ S a.val,
                  b' = (CoverDatum.ofRoots hG hi hT).act (q t)⁻¹ a},
                fun b' => choice_flip (CoverDatum.ofRoots hG hi hT) q
                  (Λ.subtype (· ∈ rootFinset K i)) (fun a : ↥(rootFinset K i) => S a.val)
                  horbit htrans b'⟩
              orbit := horbit
              transversal := htrans
              v₀_mem := fun a ha => by
                rw [weilFix_ofRoots]
                exact hc.v₀_mem a.val ((hreps a).1 ha)
              pair_transversal := fun a ha => by
                rw [weilFix_ofRoots, weilPairFix_ofRoots]
                exact hc.pm_transversal a.val ((hreps a).1 ha)
              positive := fun b' => Iff.rfl }, ?_, fun a _ => ⟨rfl, rfl, rfl⟩⟩
    rw [Finset.subtype_map, Finset.filter_true_of_mem hsub]
  · -- The Weil χ-data and the cochains.
    intro χ hχ hcont
    refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · intro α hα v hv v' hv'
      have hv₁ : v ∈ (CoverDatum.ofRoots hG hi hT).weilFix q ⟨α, hα⟩ := by
        rwa [weilFix_ofRoots]
      have hv₂ : v' ∈ (CoverDatum.ofRoots hG hi hT).weilFix q ⟨α, hα⟩ := by
        rwa [weilFix_ofRoots]
      have hmul := hArt.mul ⟨α, hα⟩ v hv₁ v' hv₂
      rw [weilFix_ofRoots] at hmul
      unfold weilChi
      rw [hmul]
      exact hχ.map_mul α hα _ (art_mem hG hi hT q hArt ⟨α, hα⟩ hv) _
        (art_mem hG hi hT q hArt ⟨α, hα⟩ hv')
    · intro α hα v hv
      have hneg : plusStabilizer q.toMonoidHom (characterLattice.galoisRepresentation F K T) (-α) =
          plusStabilizer q.toMonoidHom (characterLattice.galoisRepresentation F K T) α := by
        ext w
        change _ = _ ↔ _ = _
        rw [map_neg, neg_inj]
      unfold weilChi
      rw [hneg]
      exact hχ.neg α hα _ (art_mem hG hi hT q hArt ⟨α, hα⟩ hv)
    · intro α hα w v hv
      have hc := hArt.conjugate ⟨α, hα⟩ w v (by rwa [weilFix_ofRoots])
      rw [weilFix_ofRoots, weilFix_ofRoots] at hc
      have hx := art_mem hG hi hT q hArt ⟨α, hα⟩ hv
      calc weilChi q art χ (characterLattice.galoisRepresentation F K T (q.toMonoidHom w) α)
            (w * v * w⁻¹)
          = χ (characterLattice.galoisRepresentation F K T (q w) α)
              (Units.map (q w : K →* K)
                (art (plusStabilizer q.toMonoidHom
                  (characterLattice.galoisRepresentation F K T) α) v)) :=
            congrArg (χ (characterLattice.galoisRepresentation F K T (q w) α)) hc
        _ = χ α (art (plusStabilizer q.toMonoidHom
              (characterLattice.galoisRepresentation F K T) α) v) :=
            hχ.galois (q w) α hα _ hx
    · intro α hα v hv
      obtain ⟨hpair, hnorm⟩ := hArt.transfer ⟨α, hα⟩ v (Subtype.ext hv)
      rw [weilFix_ofRoots, pairUnits_ofRoots] at hpair
      rw [weilFix_ofRoots, isNorm_ofRoots] at hnorm
      unfold weilChi
      rw [hχ.quadratic α hα ⟨q v, hv⟩ _ hpair, ite_eq_right hnorm]
    · intro α hα
      have h1 := hArt.continuous ⟨α, hα⟩
      rw [weilFix_ofRoots] at h1
      exact (hcont α hα).comp_continuous h1.domRestrict
        (fun v => art_mem hG hi hT q hArt ⟨α, hα⟩ v.property)
    · intro p hp A Λ S v₀ v₁ hm w
      obtain ⟨hΛ, hS⟩ := hm
      subst hΛ
      have hApos : ∀ c : ↥(rootFinset K i), c ∈ A.gauge.pos ↔
          choiceGauge q.toMonoidHom (characterLattice.galoisRepresentation F K T)
            (A.reps.map (Function.Embedding.subtype _)) S c.val := by
        intro c
        rw [A.positive c]
        unfold choiceGauge
        constructor
        · rintro ⟨a', ha', t, ht, rfl⟩
          refine ⟨a'.val, Finset.mem_map_of_mem _ ha', t, ?_, rfl⟩
          rw [(hS a' ha').1]
          exact ht
        · rintro ⟨_, hα, t, ht, h⟩
          obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp hα
          refine ⟨a', ha', t, ?_, Subtype.ext h⟩
          rw [← (hS a' ha').1]
          exact ht
      unfold CoverDatum.WeilChoice.chiParameter chiCochain
      rw [map_mul]
      congr 1
      · have hp' : ∀ c : ↥(rootFinset K i), c ∈ p.pos ↔ basePositive P b c.val := hp
        unfold CoverDatum.gaugeChange gaugeSign
        rw [MulEquiv.apply_symm_apply]
        refine Finset.prod_nbij Subtype.val ?_ Subtype.val_injective.injOn ?_ fun c _ => rfl
        · intro c hc
          simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_univ, true_and, hp',
            hApos] at hc ⊢
          exact ⟨c.property, hc⟩
        · intro β hβ
          simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hβ
          obtain ⟨hβR, hβc⟩ := hβ
          refine ⟨⟨β, hβR⟩, ?_, rfl⟩
          simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_univ, true_and,
            Set.mem_ofPred_eq, hp', hApos]
          exact hβc
      · unfold CoverDatum.WeilChoice.product
        rw [MulEquiv.apply_symm_apply, Finset.prod_map]
        refine Finset.prod_congr rfl fun a ha => ?_
        obtain ⟨h1, h2, h3⟩ := hS a ha
        simp only [Function.Embedding.coe_subtype]
        unfold orbitCochain
        rw [h1, h2, h3]
        refine Finset.prod_congr rfl fun t _ => ?_
        simp only [weilFix_ofRoots, weilPairFix_ofRoots]
        rfl

end Roots

end RootChiParameter

/-- **Root χ-data cochains.** For the roots of a maximal torus, the signed-set χ-data cochain of
Kaletha, Definition 3.4.5, recovers the cochain of Langlands–Shelstad §§2.5–2.6. -/
theorem rootChiParameter : RootChiParameterStatement.{u, v, w} := by
  intro F K _ _ _ _ _ _ G _ T i hG hi hT I _ P hP b W _ _ _ q _ art
  exact RootChiParameter.rootChiFormulas hG hi hT q P hP b art

end Langlands.Endoscopy.Cover
