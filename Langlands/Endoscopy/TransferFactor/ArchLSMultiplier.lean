import Langlands.Endoscopy.TransferFactor.ArchPointComparison
import Langlands.Endoscopy.TransferFactor.WeilLSProjection
import Langlands.Endoscopy.TransferFactor.WeilLSCoordinates

/-! # The connected centralizer multiplier in the archimedean sign pairing -/

noncomputable section

open Langlands.Endoscopy.TransferFactor.Weil (extensionCentralizerComponent)
open Langlands.Endoscopy.TransferFactor.Weil.LS
  (projection centralizes one_mem preconnected neutral sc_fixed quotient_fixed)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme Multiplicative
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.Cover Langlands.Endoscopy.Rigid
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Arch.Weil.LS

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

section Choice
variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  [IsSepClosure F K]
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
    (hd : TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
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
  · intro w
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

omit [IsSepClosure F K] in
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
    (hd : TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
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

open Langlands.Endoscopy.TransferFactor.Weil.Inner (sc)
open Langlands.Endoscopy.TransferFactor.Arch.Weil.Inner

section Choice
variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  [CharZero F] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K]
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

/-- A continuous system of fixed torus coordinates for the multiplier. -/
structure Coordinates (D : StandardEndoscopicDatum L) (c : QuasiSplitChoice F K L.untwisted G H)
    (t : extensionCentralizerComponent D → Multiplicative (Ylat F K c.torus) →* ℂˣ) : Prop where
  image : ∀ z, c.dualTorus (t z) = z.val
  fixed : ∀ z, t z ∈ fixedDual (torusAction F K c.torus)
  continuous : ∀ m, Continuous fun z => t z (ofAdd m)
  one : ∀ z, z.val = 1 → t z = 1

theorem pairing_mul {U : CommGroupScheme (Spec (CommRingCat.of F))} (hU : IsTorus U.toGrp)
    {χ₁ κ : fixedDual (torusAction F K U)} (hχ₁ : component _ χ₁ = 1)
    {a : TorusH1 F K U} {v : ℂˣ} (h : HasSignValue F K U κ a v) :
    HasSignValue F K U (χ₁ * κ) a v := by
  let _ : Fact Arch.TorusDualityStatement.{u} := ⟨Arch.torusDuality⟩
  obtain ⟨⟨-, -, -, e, he, -⟩, -⟩ := signDuality F K U hU
  apply (he _ _ _).mp
  rw [map_mul, hχ₁, one_mul]
  exact (he _ _ _).mpr h

variable {γH' : affinePoints H (CommAlgCat.of F F)}
  {c' : QuasiSplitChoice F K L.untwisted G H}
  {U : CommGroupScheme (Spec (CommRingCat.of F))}
  {l : (sc a₀ c).scTorus ⟶ U} {r : (sc a₀ c').scTorus ⟶ U}
  {t : extensionCentralizerComponent D → Multiplicative (Ylat F K c.torus) →* ℂˣ}
  {t' : extensionCentralizerComponent D → Multiplicative (Ylat F K c'.torus) →* ℂˣ}

local notation "B" => CommGroupScheme.baseChange (algebraBaseMap F K)

omit [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] in
/-- In the quotient, both restrictions extend to one character in the
identity component. Its value on the saturated difference lattice is one. -/
theorem quotient_multiplier
    (hd : TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH c.imageInG c)
    (hc' : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH' c'.imageInG c')
    (hq : IsInvariantQuotient F K (sc a₀ c).scInclusion (sc a₀ c').scInclusion l r)
    (ht : Coordinates D c t) (ht' : Coordinates D c' t') (z : extensionCentralizerComponent D)
    {h h' : affinePoints G (CommAlgCat.of F K)}
    {e : dG.toSplitPinning.torus ≅ (B).obj c.torus}
    {e' : dG.toSplitPinning.torus ≅ (B).obj c'.torus}
    {hH hH' : affinePoints H (CommAlgCat.of F K)}
    {eH : dH.toSplitPinning.torus ≅ (B).obj c.torusH}
    {eH' : dH.toSplitPinning.torus ≅ (B).obj c'.torusH}
    (φ : (sc a₀ c).scLattice K →+ (sc a₀ c').scLattice K)
    (he : IsConjugatingIso dG c.inclusion h e) (he' : IsConjugatingIso dG c'.inclusion h' e')
    (heH : IsConjugatingIso dH c.inclusionH hH eH)
    (heH' : IsConjugatingIso dH c'.inclusionH hH' eH')
    (hℓ : ∀ y : cocharacterLattice dH.toSplitPinning.torus,
      y ≫ eH.hom ≫ (B).map c.embedding = ℓ y ≫ e.hom)
    (hℓ' : ∀ y : cocharacterLattice dH.toSplitPinning.torus,
      y ≫ eH'.hom ≫ (B).map c'.embedding = ℓ y ≫ e'.hom)
    (hφ : ∀ ν, (sc a₀ c').corootMap K (φ ν) = (sc a₀ c).corootMap K ν ≫ e.inv ≫ e'.hom) :
    ∃ χ₁ : fixedDual (torusAction F K U), component _ χ₁ = 1 ∧
      (∀ ν, χ₁.val (ofAdd (latticeMap l ν)) = t z (ofAdd ((sc a₀ c).corootMap K ν))) ∧
      (∀ ν', χ₁.val (ofAdd (latticeMap r ν')) = t' z (ofAdd ((sc a₀ c').corootMap K ν'))) ∧
      ∀ m ν (n : ℤ), n ≠ 0 → n • m = latticeMap r (φ ν) - latticeMap l ν →
        χ₁.val (ofAdd m) = 1 := by
  obtain ⟨x, hx⟩ := exists_scTorusPoints_cocharacterEval_conj a₀ dG c.inclusion c.isMaximal
    c'.inclusion c'.isMaximal he he' φ hφ
  obtain ⟨p, hl, hr, hs⟩ := projection a₀ c.inclusion c.isMaximal c'.inclusion c'.isMaximal
    l r hq φ x hx
  let χ := fun w => (scRestriction F K (sc a₀ c') (t' w)).comp
    p.toAddMonoidHom.toMultiplicative
  have hright (w) (ν' : (sc a₀ c').scLattice K) :
      χ w (ofAdd (latticeMap r ν')) = t' w (ofAdd ((sc a₀ c').corootMap K ν')) := by
    change t' w (ofAdd ((sc a₀ c').corootMap K (p (latticeMap r ν')))) = _
    rw [hr]
  have hleft (w) (ν : (sc a₀ c).scLattice K) :
      χ w (ofAdd (latticeMap l ν)) = t w (ofAdd ((sc a₀ c).corootMap K ν)) := by
    change t' w (ofAdd ((sc a₀ c').corootMap K (p (latticeMap l ν)))) = _
    obtain ⟨y, hy⟩ := surjective_pinned hd ((sc a₀ c).corootMap K ν ≫ e.inv)
    have hy' : (sc a₀ c).corootMap K ν = ℓ y ≫ e.hom := by
      rw [hy, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    obtain ⟨_, -, -, -, -, -, hL⟩ := hd.dualH
    have hcomp := hL.1.injective ((pinned hd hc' (ht'.image w) heH').trans
      (pinned hd hc (ht.image w) heH).symm)
    rw [hl, hφ, hy', Category.assoc, Iso.hom_inv_id_assoc, ← hℓ, ← hℓ']
    exact DFunLike.congr_fun hcomp (ofAdd y)
  let := preconnected D
  let o : extensionCentralizerComponent D := ⟨1, one_mem D⟩
  have h₀ : χ o = 1 := by
    dsimp [χ]
    rw [ht'.one o rfl]
    rfl
  have hcont (m) : Continuous fun w => χ w (ofAdd m) :=
    ht'.continuous ((sc a₀ c').corootMap K (p m))
  have hf : ∀ w, χ w ∈ fixedDual (torusAction F K U) := by
    apply quotient_fixed (sc a₀ c).scPreimage_isTorus (sc a₀ c').scPreimage_isTorus hq.isTorus
      l r hq.onto χ hcont o h₀
    · intro w σ y
      exact (hleft w _).trans ((sc_fixed (sc a₀ c) _ (ht.fixed w) σ y).trans (hleft w y).symm)
    · intro w σ y
      exact (hright w _).trans ((sc_fixed (sc a₀ c') _ (ht'.fixed w) σ y).trans (hright w y).symm)
  refine ⟨⟨χ z, hf z⟩, neutral _ χ hf hcont o z h₀, hleft z, hright z, ?_⟩
  intro m ν n hn hm
  change t' z (ofAdd ((sc a₀ c').corootMap K (p m))) = 1
  rw [hs m ν n hn hm, map_zero, ofAdd_zero, map_one]

/-- Transport the entire predicate of relative pairing values, so that
the choice of a value from this predicate also agrees. -/
theorem relative_values
    (hd : TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH c.imageInG c)
    (hc' : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH' c'.imageInG c')
    (hq : IsInvariantQuotient F K (sc a₀ c).scInclusion (sc a₀ c').scInclusion l r)
    (ht : Coordinates D c t) (ht' : Coordinates D c' t') (z : extensionCentralizerComponent D)
    {G' : GroupScheme (Spec (CommRingCat.of F))}
    (ψ : affinePoints G' (CommAlgCat.of F K) ≃* affinePoints G (CommAlgCat.of F K))
    (u : (K ≃ₐ[F] K) → affinePoints a₀.cover (CommAlgCat.of F K))
    (g g' : affinePoints G' (CommAlgCat.of F F)) :
    IsDeltaIIIOneRelValue a₀ dG dH ℓ c.inclusion c.isMaximal c'.inclusion c'.isMaximal
      c.inclusionH c'.inclusionH c.embedding c'.embedding l r ψ u g g' c.image c'.image
        (t z * c.sT) (t' z * c'.sT) =
    IsDeltaIIIOneRelValue a₀ dG dH ℓ c.inclusion c.isMaximal c'.inclusion c'.isMaximal
      c.inclusionH c'.inclusionH c.embedding c'.embedding l r ψ u g g' c.image c'.image
        c.sT c'.sT := by
  funext w
  apply propext
  constructor <;>
    rintro ⟨a, κ, ha, ⟨b, b', e, e', d, d', f, f', φ, hb, hb', hd₁, hd₂, hf, hf', hφ,
      hl, hr, hsat⟩, hv⟩ <;>
    obtain ⟨χ₁, hcomp, hl₁, hr₁, hs₁⟩ := quotient_multiplier hd hc hc' hq ht ht' z
      φ hb hb' hd₁ hd₂ hf hf' hφ
  · refine ⟨a, χ₁⁻¹ * κ, ha, ⟨b, b', e, e', d, d', f, f', φ, hb, hb', hd₁, hd₂, hf, hf', hφ,
      ?_, ?_, ?_⟩, pairing_mul hq.isTorus (by rw [map_inv, hcomp, inv_one]) hv⟩
    · intro ν
      exact (congrArg₂ (fun x y : ℂˣ => x⁻¹ * y) (hl₁ ν) (hl ν)).trans (inv_mul_cancel_left _ _)
    · intro ν
      exact (congrArg₂ (fun x y : ℂˣ => x⁻¹ * y) (hr₁ ν) (hr ν)).trans (inv_mul_cancel_left _ _)
    · intro m ν n hn hm
      exact (congrArg₂ (fun x y : ℂˣ => x⁻¹ * y) (hs₁ m ν n hn hm) (hsat m ν n hn hm)).trans
        (by simp)
  · refine ⟨a, χ₁ * κ, ha, ⟨b, b', e, e', d, d', f, f', φ, hb, hb', hd₁, hd₂, hf, hf', hφ,
      ?_, ?_, ?_⟩, pairing_mul hq.isTorus hcomp hv⟩
    · exact fun ν => congrArg₂ (· * ·) (hl₁ ν) (hl ν)
    · exact fun ν => congrArg₂ (· * ·) (hr₁ ν) (hr ν)
    · exact fun m ν n hn hm =>
        (congrArg₂ (· * ·) (hs₁ m ν n hn hm) (hsat m ν n hn hm)).trans (one_mul _)

end Choice

section Choice
variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  [CharZero F] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K]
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
  {E : StandardEndoscopicDatum L}
  {t : extensionCentralizerComponent D → Multiplicative (Ylat F K c.torus) →* ℂˣ}

omit [CharZero F] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] in
theorem exists_coordinates
    (hd : TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c) :
    ∃ t, Coordinates D c t := by
  obtain ⟨t, h, hf, hcont, h₀⟩ := family hd hc
  exact ⟨t, h, hf, hcont, h₀⟩


omit [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] in
/-- The two absolute pairing predicates are constant as the multiplier varies. -/
theorem sc_values (a₀ : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a₀.cover.X.hom]
    [LocallyOfFiniteType a₀.cover.X.hom] (dsc : GaloisPinningData F K a₀.cover)
    (γG : affinePoints G (CommAlgCat.of F F)) (ht : Coordinates D c t)
    (z : extensionCentralizerComponent D) :
    IsDeltaIValue F K (sc a₀ c) dsc c.aData (t z * c.sT) =
      IsDeltaIValue F K (sc a₀ c) dsc c.aData c.sT ∧
    IsDeltaIIIOneValue F K (sc a₀ c) γG c.image (t z * c.sT) =
      IsDeltaIIIOneValue F K (sc a₀ c) γG c.image c.sT := by
  let := preconnected D
  let a := sc a₀ c
  let o : extensionCentralizerComponent D := ⟨1, one_mem D⟩
  let f := fun w => scRestriction F K a (t w)
  have hf (w) := sc_fixed a _ (ht.fixed w)
  let χ : fixedDual (torusAction F K a.scTorus) := ⟨f z, hf z⟩
  have hn : component _ χ = 1 := by
    apply neutral _ f hf (fun y => ht.continuous (a.corootMap K y)) o z
    dsimp [f]
    rw [ht.one o rfl]
    rfl
  have ha (b : TorusH1 F K a.scTorus) (w : ℂˣ) :
      (∃ κ : fixedDual (torusAction F K a.scTorus),
        κ.val = scRestriction F K a (t z * c.sT) ∧ HasSignValue F K a.scTorus κ b w) ↔
      (∃ κ : fixedDual (torusAction F K a.scTorus),
        κ.val = scRestriction F K a c.sT ∧ HasSignValue F K a.scTorus κ b w) := by
    constructor <;> rintro ⟨κ, he, hv⟩
    · refine ⟨χ⁻¹ * κ, ?_, pairing_mul a.scPreimage_isTorus (by rw [map_inv, hn, inv_one]) hv⟩
      change χ.val⁻¹ * κ.val = _
      change κ.val = χ.val * scRestriction F K a c.sT at he
      rw [he]
      exact inv_mul_cancel_left χ.val (scRestriction F K a c.sT)
    · refine ⟨χ * κ, ?_, pairing_mul a.scPreimage_isTorus hn hv⟩
      change χ.val * κ.val = χ.val * scRestriction F K a c.sT
      rw [he]
  constructor
  · funext v
    apply propext
    constructor <;> rintro ⟨hr, hd, s, b, κ, hs, hb, hk, hv⟩
    · obtain ⟨κ', hk', hv'⟩ := (ha b v).mp ⟨κ, hk, hv⟩
      exact ⟨hr, hd, s, b, κ', hs, hb, hk', hv'⟩
    · obtain ⟨κ', hk', hv'⟩ := (ha b v).mpr ⟨κ, hk, hv⟩
      exact ⟨hr, hd, s, b, κ', hs, hb, hk', hv'⟩
  · funext v
    apply propext
    constructor <;> rintro ⟨b, κ, hb, hk, hv⟩
    · obtain ⟨κ', hk', hv'⟩ := (ha b v⁻¹).mp ⟨κ, hk, hv⟩
      exact ⟨b, κ', hb, hk', hv'⟩
    · obtain ⟨κ', hk', hv'⟩ := (ha b v⁻¹).mpr ⟨κ, hk, hv⟩
      exact ⟨b, κ', hb, hk', hv'⟩

/-- The only coordinate to change in an admissible choice. -/
abbrev adjust (c : QuasiSplitChoice F K L.untwisted G H)
    (s : Multiplicative (Ylat F K c.torus) →* ℂˣ) :=
  { c with sT := s * c.sT }

/-- The unchanged extension gives the same comparison of χ-embeddings. -/
theorem choice (hg : E.group = D.group) (z : extensionCentralizerComponent D)
    (hs : E.s = z.val * D.s) (v : AbsoluteValue F ℝ)
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c)
    (ht : Coordinates D c t) :
    IsQuasiSplitChoice E q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG (adjust c (t z)) ∧
    deltaQuasiSplitPart E q a₀ dsc pair s₀ sH v (adjust c (t z)) =
      deltaQuasiSplitPart D q a₀ dsc pair s₀ sH v c ∧
    deltaZero E q a₀ dsc pair s₀ sH v γG (adjust c (t z)) =
      deltaZero D q a₀ dsc pair s₀ sH v γG c := by
  classical
  obtain ⟨hi, hj⟩ := sc_values a₀ dsc γG ht z
  let P := fun A : StandardEndoscopicDatum L => IsDeltaIIITwoValue A c.rootDatum c.base
    c.rootDatumH c.baseH (characterLattice.galoisRepresentation F K c.torus)
    (cocharacterLattice.galoisRepresentation F K c.torus) q (pair c.torus)
    (Abelianization.of c.image) c.weilChi c.dualTorus c.rootHom c.rootHomH s₀ sH
  have hk : P E = P D := by
    funext w
    unfold P IsDeltaIIITwoValue IsDeltaIIITwoCocycle
    rw [hg]
  constructor
  · refine ⟨hc.rational, hc.admissible, hc.point, hc.aDatum, hc.chiDatum, hc.chi_weilChi,
      hc.rootDatum, hc.rootSubpairing, hc.rootsH, hc.dualTorus_eq, ?_, ?_, ?_, ?_⟩
    · change c.dualTorus (t z * c.sT) = _
      rw [map_mul, ht.image, hc.sT, hs]
    · exact (congrArg Exists hi).mpr hc.deltaI
    · exact (congrArg Exists hj).mpr hc.deltaIIIOne
    · exact (congrArg Exists hk).mpr hc.deltaIIITwo
  let value (R : ℂˣ → Prop) := if h : ∃ w, R w then h.choose else 1
  let b := adjust c (t z)
  have hi' : deltaI F K (sc a₀ b) dsc b.aData b.sT = deltaI F K (sc a₀ c) dsc c.aData c.sT :=
    congrArg value hi
  have hj' : deltaIIIOne F K (sc a₀ b) γG b.image b.sT = deltaIIIOne F K (sc a₀ c) γG c.image c.sT :=
    congrArg value hj
  have hk' : deltaIIITwo E b.rootDatum b.base b.rootDatumH b.baseH
      (characterLattice.galoisRepresentation F K b.torus)
      (cocharacterLattice.galoisRepresentation F K b.torus) q (pair b.torus)
      (Abelianization.of b.image) b.weilChi b.dualTorus b.rootHom b.rootHomH s₀ sH =
    deltaIIITwo D c.rootDatum c.base c.rootDatumH c.baseH
      (characterLattice.galoisRepresentation F K c.torus)
      (cocharacterLattice.galoisRepresentation F K c.torus) q (pair c.torus)
      (Abelianization.of c.image) c.weilChi c.dualTorus c.rootHom c.rootHomH s₀ sH := congrArg value hk
  constructor
  · unfold deltaQuasiSplitPart
    rw [hi', hk']
  · unfold deltaZero
    rw [hi', hj', hk']

/-- Transfer an inner form evaluation without changing its cocycle or its quotient. -/
theorem inner (hg : E.group = D.group) (z : extensionCentralizerComponent D)
    (hs : E.s = z.val * D.s) (v : AbsoluteValue F ℝ)
    (hd : TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    {G' : GroupScheme (Spec (CommRingCat.of F))}
    {ψ : affinePoints G' (CommAlgCat.of F K) ≃* affinePoints G (CommAlgCat.of F K)}
    {u : (K ≃ₐ[F] K) → affinePoints a₀.cover (CommAlgCat.of F K)}
    {γH' : affinePoints H (CommAlgCat.of F F)} {g g' : affinePoints G' (CommAlgCat.of F F)} {s : ℂ}
    (hr : IsInnerFormRelativeFactorValue D q a₀ dsc dG dH ℓ pair art jH s₀ sH v ψ u γH g γH' g' s) :
    IsInnerFormRelativeFactorValue E q a₀ dsc dG dH ℓ pair art jH s₀ sH v ψ u γH g γH' g' s := by
  classical
  obtain ⟨c, c', U, l, r, hc, rfl⟩ := hr
  obtain ⟨t, ht⟩ := exists_coordinates hd hc.choice
  obtain ⟨t', ht'⟩ := exists_coordinates hd hc.choice'
  obtain ⟨hb, hQ, -⟩ := choice hg z hs v hc.choice ht
  obtain ⟨hb', hQ', -⟩ := choice hg z hs v hc.choice' ht'
  have he := relative_values hd hc.choice hc.choice' hc.quotient ht ht' z ψ u g g'
  let b := adjust c (t z)
  let b' := adjust c' (t' z)
  let value (R : ℂˣ → Prop) := if h : ∃ w, R w then h.choose else 1
  have heq : deltaIIIOneRel a₀ dG dH ℓ b.inclusion b.isMaximal b'.inclusion b'.isMaximal
      b.inclusionH b'.inclusionH b.embedding b'.embedding l r ψ u g g' b.image b'.image b.sT b'.sT =
    deltaIIIOneRel a₀ dG dH ℓ c.inclusion c.isMaximal c'.inclusion c'.isMaximal
      c.inclusionH c'.inclusionH c.embedding c'.embedding l r ψ u g g' c.image c'.image c.sT c'.sT :=
    congrArg value he
  refine ⟨b, b', U, l, r, ⟨hc.twist, hc.quotient, hb, hb', (congrArg Exists he).mpr hc.deltaIIIOne⟩,
    ?_⟩
  rw [hQ, hQ', heq]

end Choice

end Langlands.Endoscopy.TransferFactor.Arch.Weil.LS
