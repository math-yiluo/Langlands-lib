import Langlands.Endoscopy.TransferFactor.WeilLSEquivalence
import Langlands.Endoscopy.TransferFactor.WeilLSComponent
import Langlands.Endoscopy.TransferFactor.WeilRelativeStatements
import Langlands.Endoscopy.TransferFactor.DualSimpleUniqueness
import Langlands.Endoscopy.TransferFactor.SplittingChangeReduction
import Langlands.Endoscopy.LocalDuality.NormalizerCocycleLiftProof
import Langlands.Endoscopy.Cover.PinnedDualGroupLSplitting
import Langlands.Endoscopy.Cover.PinnedDualContinuity

/-! # Torus coordinates of a multiplier centralizing the extension -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme Multiplicative
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.Cover Langlands.Endoscopy.Rigid
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Weil.LS

universe u

section Matrix

variable {Y : Type u} [AddCommGroup Y] {n : ℕ}
  (j : (Multiplicative Y →* ℂˣ) →* ComplexGL n)
  (hj : Function.Injective j) (Q : ComplexGL n) (χ : Fin n → Y)
  (hd : ∀ t, (Q * j t * Q⁻¹).val = Matrix.diagonal (fun i => (t (ofAdd (χ i)) : ℂ)))

include hj hd in
private lemma all_weights (S : AddSubgroup Y) (hs : ∀ i, χ i ∈ S) (y : Y) : y ∈ S := by
  by_contra hy
  have hq : (QuotientAddGroup.mk y : Y ⧸ S) ≠ 0 := by
    rwa [Ne, QuotientAddGroup.eq_zero_iff]
  obtain ⟨ψ, hψ⟩ := exists_dualPoint_ne_one hq
  let t := ψ.comp (QuotientAddGroup.mk' S).toMultiplicative
  have ht (i) : t (ofAdd (χ i)) = 1 := by
    change ψ (ofAdd (QuotientAddGroup.mk (χ i) : Y ⧸ S)) = 1
    rw [(QuotientAddGroup.eq_zero_iff _).mpr (hs i), ofAdd_zero, map_one]
  have h1 : t = 1 := by
    apply hj
    apply mul_left_cancel (a := Q)
    apply mul_right_cancel (b := Q⁻¹)
    apply Units.ext
    rw [hd, hd]
    simp only [ht, MonoidHom.one_apply]
  apply hψ
  change t (ofAdd y) = 1
  rw [h1, MonoidHom.one_apply]

include hj hd in
private lemma continuous_coords {X : Type*} [TopologicalSpace X]
    (t : X → Multiplicative Y →* ℂˣ) (hc : Continuous fun x => j (t x)) (y : Y) :
    Continuous fun x => t x (ofAdd y) := by
  let S : AddSubgroup Y := {
    carrier := {y | Continuous fun x => t x (ofAdd y)}
    zero_mem' := by simp only [Set.mem_ofPred_eq, ofAdd_zero, map_one, continuous_const]
    add_mem' := by
      intro y z hy hz
      simp only [Set.mem_ofPred_eq, ofAdd_add, map_mul] at *
      exact hy.mul hz
    neg_mem' := by
      intro y hy
      simp only [Set.mem_ofPred_eq, ofAdd_neg, map_inv] at *
      exact hy.inv }
  have hs (i) : χ i ∈ S := by
    have h : Continuous (fun x => Q * j (t x) * Q⁻¹) :=
      (continuous_const.mul hc).mul continuous_const
    change Continuous (fun x => t x (ofAdd (χ i)))
    apply Units.isEmbedding_val₀.continuous_iff.mpr
    have h' := (Units.continuous_val.comp h).matrix_elem i i
    simpa only [Function.comp_def, hd, Matrix.diagonal_apply_eq] using h'
  exact all_weights j hj Q χ hd S hs y

end Matrix

section Fixed

variable {W : Type u} [Group W] [TopologicalSpace W] {L : Generic.MatrixLGroup W}
  {I X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
  {P : RootPairing I ℤ X Y} {b : P.Base}
  {j : (Multiplicative Y →* ℂˣ) →* ComplexGL L.n}
  {x : I → Multiplicative ℂ →* ComplexGL L.n}
  {s : W → ComplexGL L.n}

private theorem tits_mem {D : StandardEndoscopicDatum L}
    (h : IsDualSplitting D.group P b j x s) {ω : P.weylGroup} {m : ComplexGL L.n}
    (hm : IsDualTitsElement D.group P b j x ω m) : (m, (1 : W)) ∈ D.group := by
  obtain ⟨l, ms, -, -, hs, rfl⟩ := hm
  induction l generalizing ms with
  | nil => cases hs; exact D.group.one_mem
  | cons i l ih =>
    cases hs with
    | cons hi ht => simpa using D.group.mul_mem (hi.mem (h.root_hom i i.property)) (ih _ ht)

omit [TopologicalSpace W] in
private theorem fixed_on_dense {F K : Type u} [Field F] [Field K] [Algebra F K]
    [IsSepClosure F K] {q : W →* (K ≃ₐ[F] K)} (hq : DenseRange q)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
    (r : Multiplicative (cocharacterLattice ((CommGroupScheme.baseChange
      (algebraBaseMap F K)).obj T)) →* ℂˣ)
    (hr : ∀ w : W, r.comp (cocharacterLattice.galoisRepresentation F K T
        (q w)⁻¹).toAddMonoidHom.toMultiplicative = r) :
    r ∈ fixedDual (torusAction F K T) := by
  obtain ⟨E, he⟩ := NormalizerCocycleLift.exists_finiteGalois_torusAction_eq F K T hT
  intro σ y
  obtain ⟨w, τ, hτ, heq⟩ := hq.exists_mem_open
    (E.toIntermediateField.fixingSubgroup_isOpen.leftCoset σ)
    ⟨σ, 1, E.toIntermediateField.fixingSubgroup.one_mem, mul_one σ⟩
  have hv := DFunLike.congr_fun (hr w⁻¹) (ofAdd y)
  rw [map_inv q, inv_inv] at hv
  change r (ofAdd (torusAction F K T (q w) y)) = _ at hv
  change σ * τ = q w at heq
  rw [← heq, map_mul, Module.End.mul_apply, he τ hτ y] at hv
  exact hv

end Fixed

section Parameter

variable {W : Type u} [Group W] [TopologicalSpace W] {L : Generic.MatrixLGroup W}
    {D : StandardEndoscopicDatum L}

theorem centralizes (z : extensionCentralizerComponent D) : z.val ∈ L.untwisted.dual ∧
    ∀ p ∈ D.group, z.val * p.1 = p.1 * z.val := by
  have hz := z.property
  unfold extensionCentralizerComponent at hz
  exact (connectedComponentIn_subset _ _ hz : z.val ∈
    {c | c ∈ L.untwisted.dual ∧ ∀ p ∈ D.group, c * p.1 = p.1 * c})

theorem one_mem (D : StandardEndoscopicDatum L) : (1 : ComplexGL L.untwisted.n) ∈
    extensionCentralizerComponent D := by
  unfold extensionCentralizerComponent
  exact mem_connectedComponentIn ⟨L.untwisted.dual.one_mem, by simp⟩

theorem preconnected (D : StandardEndoscopicDatum L) :
    PreconnectedSpace (extensionCentralizerComponent D) :=
  isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponentIn

end Parameter

section Choice
variable {F K : Type u} [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [IsSepClosure F K]
  {W : Type u} [Group W] [TopologicalSpace W] {L : Generic.MatrixLGroup W}
  {D : StandardEndoscopicDatum L} {q : W →* (K ≃ₐ[F] K)}
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  {a₀ : AlgebraicFundamentalGroup.Choice F G} [IsAffineHom a₀.cover.X.hom]
  [LocallyOfFiniteType a₀.cover.X.hom] {dsc : GaloisPinningData F K a₀.cover}
  {dG : GaloisPinningData F K G} {dH : GaloisPinningData F K H}
  {ℓ : cocharacterLattice dH.toSplitPinning.torus →+
    cocharacterLattice dG.toSplitPinning.torus}
  {pair : TorusPairingFamily F K W} {art : Subgroup W → W → Kˣ}
  {jH : PinnedDualTorus dH →* ComplexGL L.untwisted.n} {s₀ sH : W → ComplexGL L.untwisted.n}
  {γH : affinePoints H (CommAlgCat.of F F)} {γG : affinePoints G (CommAlgCat.of F F)}
  {c : QuasiSplitChoice F K L.untwisted G H}

/-- Each element of the connected centralizer of the extension gives a
fixed character, depending continuously on the multiplier. -/
theorem family
    (hd : IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c) :
    ∃ t : extensionCentralizerComponent D → Multiplicative (Ylat F K c.torus) →* ℂˣ,
      (∀ z, c.dualTorus (t z) = z.val) ∧ (∀ z, t z ∈ fixedDual (torusAction F K c.torus)) ∧
      (∀ m, Continuous fun z => t z (ofAdd m)) ∧ (∀ z, z.val = 1 → t z = 1) := by
  obtain ⟨-, -, -, -, -, _, ⟨hsG, hsH, _, _, -, hχH, -⟩, -⟩ := hc.deltaIIITwo
  have hex (z : extensionCentralizerComponent D) : ∃ t, c.dualTorus t = z.val :=
    hsG.centralizer_le _ (centralizes z).1 (fun a => (centralizes z).2 _ (hsH.torus_mem a))
  choose t ht using hex
  refine ⟨t, ht, fun z => fixed_on_dense hd.denseRange _ c.isMaximal.1 _ ?_, ?_,
    fun z h => hsG.injective ((ht z).trans (h.trans (map_one _).symm))⟩
  · -- The Weil component matters here because the section need not lie in the dual group.
    intro w
    obtain ⟨-, _, _, _, _, -, hχ⟩ := hχH
    obtain ⟨ω, m, ⟨hm', hact⟩, -⟩ := hχ w
    have hmem : (m * sH w, w) ∈ D.group := by
      simpa using D.group.mul_mem (tits_mem (D := D) hsH hm') (hsH.section_mem w)
    have hcomm : z.val * (m * sH w) = (m * sH w) * z.val := (centralizes z).2 _ hmem
    apply hsG.injective
    rw [← hact, ht]
    simpa only [mul_inv_rev, mul_assoc] using
      (show m * sH w * z.val * (m * sH w)⁻¹ = z.val by rw [← hcomm, mul_inv_cancel_right])
  · obtain ⟨_, _, Ĥ, -, hj, -, -⟩ := hd.dualH
    obtain ⟨Q, χ, hQ⟩ := Ĥ.exists_diagonal_torusEmbedding
    obtain ⟨_, eH, -, heH⟩ := hc.dualTorus_eq
    apply continuous_coords c.dualTorus hsG.injective Q
      (fun i => cocharacterTransport dH eH c.embedding (Ĥ.datum.weightMap (χ i)))
    · intro a
      rw [heH, hj]
      exact hQ (a.comp (cocharacterTransport dH eH c.embedding).toMultiplicative)
    · simp_rw [ht]
      exact continuous_subtype_val

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsSepClosure F K] in
private theorem coroot_trivial {xH : dH.rootIndex → Multiplicative ℂ →* ComplexGL L.untwisted.n}
    (h : IsDualGroupData D.group dH q jH xH) {t : PinnedDualTorus dH}
    {z : extensionCentralizerComponent D} (ht : jH t = z.val)
    (i : dH.rootIndex) : t (ofAdd (dH.toSplitPinning.rootDatum.coroot i)) = 1 := by
  let P := dH.toSplitPinning.rootDatum
  obtain ⟨f, hne, hf⟩ := (h.roots_eq _ (P.ne_zero' i)).2 ⟨i, rfl⟩
  let r : ℂ := t (ofAdd (P.coroot i))
  by_contra hnot
  have hr : r - 1 ≠ 0 := sub_ne_zero.mpr fun eq => hnot (Units.ext eq)
  apply hne
  refine MonoidHom.ext fun d => ?_
  let a := toAdd d / (r - 1)
  have hcomm : f (ofAdd a) * jH t = jH t * f (ofAdd a) := by
    rw [ht]
    exact ((centralizes z).2 _ (hf.1 (ofAdd a))).symm
  have hfix : f (ofAdd (r * a)) = f (ofAdd a) := by
    have hact := hf.2 t (ofAdd a)
    rw [← hcomm, mul_inv_cancel_right, toAdd_ofAdd] at hact
    exact hact.symm
  have ha : r * a = a + toAdd d := by
    dsimp [a]
    field_simp
    ring
  rw [ha, ofAdd_add, ofAdd_toAdd, map_mul] at hfix
  exact mul_left_cancel (hfix.trans (mul_one _).symm)

/-- In any admissible pinning the multiplier has the same coordinates. -/
theorem pinned
    (hd : IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c)
    {z : extensionCentralizerComponent D} {t : Multiplicative (Ylat F K c.torus) →* ℂˣ}
    (ht : c.dualTorus t = z.val)
    {hH : affinePoints H (CommAlgCat.of F K)}
    {eH : dH.toSplitPinning.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torusH}
    (heH : IsConjugatingIso dH c.inclusionH hH eH) :
    jH (t.comp (cocharacterTransport dH eH c.embedding).toMultiplicative) = z.val := by
  obtain ⟨hH₀, eH₀, hconj, hdual⟩ := hc.dualTorus_eq
  obtain ⟨xH, -, -, -, -, -, hL⟩ := hd.dualH
  have hs := (hdual t).symm.trans ht
  have hker (y : cocharacterLattice dH.toSplitPinning.torus)
      (hy : y ∈ dH.toSplitPinning.rootDatum.corootSpan ℤ) :
      (t.comp (cocharacterTransport dH eH₀ c.embedding).toMultiplicative) (ofAdd y) = 1 := by
    change y ∈ Submodule.span ℤ (Set.range dH.toSplitPinning.rootDatum.coroot) at hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact coroot_trivial (z := z) hL.1 hs i
    | zero => simp
    | add x y _ _ hx hy => rw [ofAdd_add, map_mul, hx, hy, one_mul]
    | smul r x _ hx => rw [ofAdd_zsmul, map_zpow, hx, one_zpow]
  have heq : t.comp (cocharacterTransport dH eH c.embedding).toMultiplicative =
      t.comp (cocharacterTransport dH eH₀ c.embedding).toMultiplicative := by
    refine MonoidHom.ext fun ξ => ?_
    change t (Multiplicative.ofAdd (cocharacterTransport dH eH c.embedding
        (Multiplicative.toAdd ξ))) =
      t (Multiplicative.ofAdd (cocharacterTransport dH eH₀ c.embedding
        (Multiplicative.toAdd ξ)))
    generalize Multiplicative.toAdd ξ = y
    rw [← cocharacterTransport_trans dH eH₀ eH c.embedding]
    have hm := sub_mem_corootSpan_of_isConjugatingIso dH hconj heH y
    have h1 : t (Multiplicative.ofAdd (cocharacterTransport dH eH₀ c.embedding
        (y ≫ (eH ≪≫ eH₀.symm).hom - y))) = 1 := hker _ hm
    rw [← sub_add_cancel (y ≫ (eH ≪≫ eH₀.symm).hom) y, map_add, ofAdd_add, map_mul, h1,
      one_mul]
  rw [heq]
  exact hs

end Choice

end Langlands.Endoscopy.TransferFactor.Weil.LS
