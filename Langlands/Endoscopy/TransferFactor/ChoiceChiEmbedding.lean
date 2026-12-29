import Langlands.Endoscopy.Cover.ChiParameterProof
import Langlands.Endoscopy.TransferFactor.SplittingChangeReduction

/-! # Finite transversals and matrix representatives for the two χ-embeddings -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Weil.Auxiliary

open Cover Cover.ChiParameterProof Cover.RootChiParameter LocalDuality Parameter

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {W : Type u} [Group W] [TopologicalSpace W]

/-- Choose on signed Weil orbits, using just the finite permutation action on the roots. -/
private theorem choices {R : Type u} [Finite R] (D : CoverDatum F K T R)
    (q : W →ₜ* (K ≃ₐ[F] K)) : Nonempty (D.WeilChoice q) := by
  let B : AdmissibleSet W R := ⟨D.act.comp q.toMonoidHom, D.neg, D.invol, D.free,
    fun w => D.commute (q w)⟩
  let reps := (Set.finite_range fun c : B.Orbit => c.out).toFinset
  have horbit (b : R) : ∃! a, a ∈ reps ∧ ∃ w, b = D.act (q w) a ∨ b = D.neg (D.act (q w) a) := by
    have hr (a : R) : (∃ w, b = D.act (q w) a ∨ b = D.neg (D.act (q w) a)) ↔ B.signedRel a b := by
      change _ ↔ ∃ w, D.act (q w) a = b ∨ D.act (q w) a = D.neg b
      constructor
      · rintro ⟨w, h | h⟩
        · exact ⟨w, Or.inl h.symm⟩
        · exact ⟨w, Or.inr (by rw [h, D.invol])⟩
      · rintro ⟨w, h | h⟩
        · exact ⟨w, Or.inl h.symm⟩
        · exact ⟨w, Or.inr (by rw [h, D.invol])⟩
    refine ⟨(Quotient.mk B.signedRel b).out, ⟨by simp [reps], (hr _).2 (Quotient.mk_out b)⟩, ?_⟩
    rintro a ⟨ha, hrel⟩
    obtain ⟨c, rfl⟩ : ∃ c : B.Orbit, c.out = a := by simpa [reps] using ha
    have e : Quotient.mk B.signedRel c.out = Quotient.mk B.signedRel b :=
      Quotient.sound ((hr _).1 hrel)
    rw [Quotient.out_eq] at e
    rw [e]
  have htr (a : R) : ∃ S : Finset W,
      IsRightTransversalIn (D.weilPairFix q a) Set.univ (S : Set W) := by
    have hle : B.act.ker ≤ D.weilPairFix q a := fun w hw => by
      left
      change B.act w a = a
      rw [MonoidHom.mem_ker.mp hw]
      rfl
    have := Subgroup.finiteIndex_of_le hle
    exact exists_finset_transversal _
  choose trans htrans using htr
  exact ⟨{
    reps := reps
    trans := trans
    v₀ := fun _ => 1
    v₁ := flipElement D q
    gauge := ⟨{b | ∃ a ∈ reps, ∃ t ∈ trans a, b = D.act (q t)⁻¹ a},
      fun b => choice_flip D q reps trans horbit (fun a _ => htrans a) b⟩
    orbit := horbit
    transversal := fun a _ => htrans a
    v₀_mem := fun a _ => (D.weilFix q a).one_mem
    pair_transversal := fun a _ => pair_transversal_flipElement D q a
    positive := fun _ => Iff.rfl }⟩

private theorem chiChoice {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {i : T.toGrp ⟶ G} (hG : IsConnectedReductive G) (hi : IsMaximalTorus i)
    (hT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp)
    (q : W →ₜ* (K ≃ₐ[F] K)) :
    ∃ Λ S v₀ v₁, IsChiChoice q.toMonoidHom (characterLattice.galoisRepresentation F K T)
      (rootFinset K i) Λ S v₀ v₁ := by
    obtain ⟨A⟩ := choices (CoverDatum.ofRoots hG hi hT) q
    have hmem : ∀ α ∈ A.reps.map (Function.Embedding.subtype _),
        ∃ h : α ∈ rootFinset K i, (⟨α, h⟩ : ↥(rootFinset K i)) ∈ A.reps := by
      intro α hα
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hα
      exact ⟨a.property, ha⟩
    refine ⟨A.reps.map (Function.Embedding.subtype _),
      fun α => if h : α ∈ rootFinset K i then A.trans ⟨α, h⟩ else ∅,
      fun α => if h : α ∈ rootFinset K i then A.v₀ ⟨α, h⟩ else 1,
      fun α => if h : α ∈ rootFinset K i then A.v₁ ⟨α, h⟩ else 1, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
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

local notation "rX" => characterLattice.galoisRepresentation F K T
local notation "rY" => cocharacterLattice.galoisRepresentation F K T
local notation "Y" => cocharacterLattice (Functor.obj (CommGroupScheme.baseChange (algebraBaseMap F K)) T)

/-- Assemble the LS formula with a representative over each `w` in the prescribed group. -/
theorem embedding {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {i : T.toGrp ⟶ G} (hG : IsConnectedReductive G) (hi : IsMaximalTorus i)
    (hT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp)
    {q : W →* (K ≃ₐ[F] K)} (hq : Continuous q)
    {n : ℕ} {grp : Subgroup (ComplexGL n × W)} {I : Type u} [Fintype I]
    {P : SplitPairing F K T I} (hP : IsSplitPairingOf i P) {b : P.Base}
    {ψ : splitCharacters F K T → W → ℂˣ} (hψ : IsWeilChiDatum q rX (pairingRootFinset P) ψ)
    {j : (Multiplicative Y →* ℂˣ) →* ComplexGL n} {x : I → Multiplicative ℂ →* ComplexGL n}
    {s : W → ComplexGL n} (hs : IsDualSplitting grp P b j x s)
    (hw : ∀ w, ∃ ω m, IsGaloisWeylTwist grp P b rY q j x s w ω m ∧ (m, 1) ∈ grp) :
    ∃ c, IsChiEmbedding grp P b rX rY q ψ j x s c ∧ ∀ w, (c w, w) ∈ grp := by
  obtain ⟨Λ, S, v₀, v₁, hv⟩ := chiChoice hG hi hT { q with continuous_toFun := hq }
  rw [← pairingRootFinset_eq hG hT hP] at hv
  choose ω m hm hmem using hw
  let r := chiCochain q rX P.toLinearMap (pairingRootFinset P) ψ (basePositive P b) Λ S v₀ v₁
  refine ⟨fun w => j (r w) * m w * s w,
    ⟨hψ, Λ, S, v₀, v₁, hv, fun w => ⟨ω w, m w, hm w, rfl⟩⟩, fun w => ?_⟩
  simpa only [Prod.mk_mul_mk, one_mul] using
    grp.mul_mem (grp.mul_mem (hs.torus_mem (r w)) (hmem w)) (hs.section_mem w)

open Data

variable {L : TwistedMatrixLGroup W} {aL : W → ComplexGL L.n} (D : EndoscopicDatum L aL)
  {q : W →* (K ≃ₐ[F] K)} {I J : Type u} [Fintype I] [Fintype J]
  {P : SplitPairing F K T I} {PH : SplitPairing F K T J} {b : P.Base} {bH : PH.Base}
  {ψ : splitCharacters F K T → W → ℂˣ} {j : (Multiplicative (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)) →* ℂˣ) →* ComplexGL L.n}
  {x : I → Multiplicative ℂ →* ComplexGL L.n} {xH : J → Multiplicative ℂ →* ComplexGL L.n}
  {s sH cG cH : W → ComplexGL L.n}

omit [TopologicalSpace W] in
theorem restrict_psi (h : IsRootSubpairing P PH) (hψ : IsWeilChiDatum q rX (pairingRootFinset P) ψ) :
    IsWeilChiDatum q rX (pairingRootFinset PH) ψ := by
  have he : pairingRootFinset PH ⊆ pairingRootFinset P := by
    intro α hα
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hα
    obtain ⟨k, hk, -⟩ := h.root i
    exact Finset.mem_map.mpr ⟨k, Finset.mem_univ _, hk.symm⟩
  exact ⟨fun _ h => hψ.map_mul _ (he h), fun _ h => hψ.neg _ (he h),
    fun _ h => hψ.galois _ (he h), fun _ h => hψ.symmetric _ (he h)⟩

/-- The two representatives induce the same action on the common torus. Their quotient
therefore lies in its centralizer, which equals the torus. -/
theorem third_value {U : Type*} [CommGroup U] {pair : (W → Multiplicative Y →* ℂˣ) → U →* ℂˣ}
    (hpair : IsTorusPairing q rY pair) (point : U) (hR : IsGaloisRootPairing rX rY P)
    (hRH : IsGaloisRootPairing rX rY PH) (h : IsRootSubpairing P PH)
    (hs : IsDualSplitting L.group P b j x s) (hsH : IsDualSplitting D.group PH bH j xH sH)
    (hc : IsChiEmbedding L.group P b rX rY q ψ j x s cG) (hm : ∀ w, (cG w, w) ∈ L.group)
    (hd : IsChiEmbedding D.group PH bH rX rY q ψ j xH sH cH) (hn : ∀ w, (cH w, w) ∈ D.group) :
    ∃ v, IsDeltaIIITwoValue D P b PH bH rX rY q pair point ψ j x xH s sH v := by
  have hdiff (w : W) : ∃ z, j z = cH w * (cG w)⁻¹ := by
    refine hs.centralizer_le (cH w * (cG w)⁻¹) ?_ ?_
    · simpa only [Prod.mk_mul_mk, Prod.inv_mk, mul_inv_cancel] using
        L.group.mul_mem (D.le (hn w)) (L.group.inv_mem (hm w))
    intro t
    let t' := dualAct q rY w⁻¹ t
    have he : dualAct q rY w t' = t := by
      unfold t'
      rw [← dualAct_mul_left, mul_inv_cancel]
      ext y
      simp [dualAct]
    have hg := IsChiEmbedding.conj_torus q rY rX hc w t'
    have hh := IsChiEmbedding.conj_torus q rY rX hd w t'
    rw [he] at hg hh
    conv_lhs => rw [← hg]
    conv_rhs => rw [← hh]
    group
  choose z hz using hdiff
  refine ⟨_, hR, hRH, h, hpair, z, ⟨hs, hsH, cG, cH, hc, hd, fun w => ?_⟩, rfl⟩
  rw [hz, inv_mul_cancel_right]

end Langlands.Endoscopy.TransferFactor.Weil.Auxiliary
