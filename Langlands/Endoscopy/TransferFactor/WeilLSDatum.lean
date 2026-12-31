import Langlands.Endoscopy.TransferFactor.WeilLSCoordinates
import Langlands.Endoscopy.Data.Out
import Langlands.BaseChange.TwistedCharacter.MatrixSemisimplicity

/-! # Reduction of the LS multiplier to an ordinary equivalence -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme Multiplicative
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj Pointwise

namespace Langlands.Endoscopy.TransferFactor.Weil.LS

universe u

variable {W : Type u} [Group W] [TopologicalSpace W] {L : Generic.MatrixLGroup W}
  {D E : StandardEndoscopicDatum L} {x : ComplexGL L.untwisted.n}

private theorem extension_mem
    (hg : ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.untwisted.n) W x) • D.group = E.group)
    (g : ComplexGL L.untwisted.n) (w : W) :
    (MulAut.conj x g, w) ∈ E.group ↔ (g, w) ∈ D.group := by
  have h : MulAut.conj (x, (1 : W)) (g, w) = (MulAut.conj x g, w) := by
    simp [MulAut.conj_apply, Prod.mk_mul_mk]
  rw [← h, ← hg]
  exact Subgroup.smul_mem_pointwise_smul_iff (a := ConjAct.toConjAct (x, (1 : W)))

omit [TopologicalSpace W] in
private theorem dual_mem (hx : x ∈ L.untwisted.dual) (g : ComplexGL L.untwisted.n) :
    MulAut.conj x g ∈ L.untwisted.dual ↔ g ∈ L.untwisted.dual := by
  let A := L.untwisted.dual
  constructor
  · intro h
    rw [← (MulAut.conj x).symm_apply_apply g]
    exact A.mul_mem (A.mul_mem (A.inv_mem hx) h) hx
  · intro h
    exact A.mul_mem (A.mul_mem hx h) (A.inv_mem hx)

/-- Invert the connected multiplier and pull it back to the first extension. -/
private theorem multiplier (hx : x ∈ L.untwisted.dual)
    (hg : ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.untwisted.n) W x) • D.group = E.group)
    {c : ComplexGL L.untwisted.n} (hc : c ∈ extensionCentralizerComponent E) :
    (MulAut.conj x).symm c⁻¹ ∈ extensionCentralizerComponent D := by
  let A := fun B : StandardEndoscopicDatum L =>
    {g | g ∈ L.untwisted.dual ∧ ∀ p ∈ B.group, g * p.1 = p.1 * g}
  let f := fun g => (MulAut.conj x).symm g⁻¹
  have hf : Continuous f := (continuous_const.mul continuous_inv).mul continuous_const
  have h₁ : 1 ∈ A E := ⟨L.untwisted.dual.one_mem, by simp⟩
  have hmap : Set.MapsTo f (A E) (A D) := by
    rintro g ⟨ha, he⟩
    constructor
    · apply (dual_mem hx _).mp
      rw [show MulAut.conj x (f g) = g⁻¹ from (MulAut.conj x).apply_symm_apply _]
      exact L.untwisted.dual.inv_mem ha
    · rintro ⟨p, w⟩ hp
      have h : Commute g (MulAut.conj x p) := he _ ((extension_mem hg p w).mpr hp)
      apply (MulAut.conj x).injective
      rw [map_mul, map_mul, show MulAut.conj x (f g) = g⁻¹ from (MulAut.conj x).apply_symm_apply _]
      exact h.inv_left.eq
  have hm := hf.continuousOn.mapsTo_connectedComponentIn h₁
  rw [show f 1 = 1 by simp [f]] at hm
  exact connectedComponentIn_mono 1 hmap.image_subset (hm hc)

/-- Conjugation identifies the two full centralizers and hence their
identity components. A central factor drops out of the commutation equation. -/
private theorem adjusted_dual (hx : x ∈ L.untwisted.dual)
    (hg : ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.untwisted.n) W x) • D.group = E.group)
    {b s : ComplexGL L.untwisted.n} (hb : b ∈ Data.center L.untwisted.toMatrixLGroup)
    (hs : MulAut.conj x s = b * E.s) :
    {g | MonoidHom.inl (ComplexGL L.untwisted.n) W g ∈ D.group} =
      connectedComponentIn {g | g ∈ L.untwisted.dual ∧ s * g = g * s} 1 := by
  let e : ComplexGL L.untwisted.n ≃ₜ ComplexGL L.untwisted.n :=
    { (MulAut.conj x).toEquiv with
      continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
      continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const }
  have mem (g) (S : Set (ComplexGL L.untwisted.n)) : e g ∈ e '' S ↔ g ∈ S := by
    constructor
    · rintro ⟨y, hy, he⟩
      exact e.injective he ▸ hy
    · exact fun h => ⟨g, h, rfl⟩
  let C := fun t : ComplexGL L.untwisted.n => {g | g ∈ L.untwisted.dual ∧ t * g = g * t}
  have he : e '' C s = C E.s := by
    ext y
    obtain ⟨g, rfl⟩ := e.surjective y
    rw [mem]
    change (g ∈ L.untwisted.dual ∧ s * g = g * s) ↔
      MulAut.conj x g ∈ L.untwisted.dual ∧ E.s * MulAut.conj x g = MulAut.conj x g * E.s
    rw [dual_mem hx]
    refine and_congr_right fun h => ?_
    rw [← (MulAut.conj x).injective.eq_iff, map_mul, map_mul, hs,
      mul_assoc b, ← mul_assoc (MulAut.conj x g),
      Subgroup.mem_centralizer_iff.mp hb.2 _ ((dual_mem hx g).mpr h), mul_assoc, mul_right_inj]
  have ho : 1 ∈ C s := ⟨L.untwisted.dual.one_mem, by simp⟩
  have hc := e.image_connectedComponentIn ho
  rw [he, show e 1 = 1 from map_one (MulAut.conj x)] at hc
  ext g
  change (g, (1 : W)) ∈ D.group ↔ g ∈ connectedComponentIn (C s) 1
  rw [← extension_mem hg]
  change e g ∈ E.dual ↔ _
  rw [E.mem_dual_iff]
  change e g ∈ connectedComponentIn (C E.s) 1 ↔ _
  rw [← hc, mem]

private theorem standard_mem (D : StandardEndoscopicDatum L) : D.s ∈ L.untwisted.dual := by
  have h := D.s_mem
  change D.s * (1 : ComplexGL L.untwisted.n)⁻¹ ∈ L.untwisted.dual at h
  rwa [inv_one, mul_one] at h

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {q : W →* (K ≃ₐ[F] K)}
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  {a₀ : AlgebraicFundamentalGroup.Choice F G} [IsAffineHom a₀.cover.X.hom]
  [LocallyOfFiniteType a₀.cover.X.hom] {dsc : GaloisPinningData F K a₀.cover}
  {dG : GaloisPinningData F K G} {dH : GaloisPinningData F K H}
  {ℓ : cocharacterLattice dH.toSplitPinning.torus →+
    cocharacterLattice dG.toSplitPinning.torus}
  {pair : TorusPairingFamily F K W} {art : Subgroup W → W → Kˣ}
  {jH : PinnedDualTorus dH →* ComplexGL L.untwisted.n} {s₀ sH : W → ComplexGL L.untwisted.n}

private theorem adjusted_semisimple
    (hd : IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    (z : extensionCentralizerComponent D) :
    Module.End.IsSemisimple (Matrix.toLin' (z.val * D.s).val) := by
  obtain ⟨jG, _, Ĝ, -, hj, -, hG, hcompat⟩ := hd.dualG
  obtain ⟨_, -, -, -, -, -, hH⟩ := hd.dualH
  have hm := L.untwisted.dual.mul_mem (centralizes z).1 (standard_mem D)
  obtain ⟨t, ht⟩ := hG.1.centralizer_le _ hm (fun t => by
    rw [← hcompat.torus]
    have hy : jH (t.comp ℓ.toMultiplicative) ∈ D.dual := hH.1.torus_mem _
    rw [mul_assoc, D.commute_s_of_mem_dual hy, ← mul_assoc,
      show z.val * jH (t.comp ℓ.toMultiplicative) = jH (t.comp ℓ.toMultiplicative) * z.val from
        (centralizes z).2 _ hy, mul_assoc])
  obtain ⟨Q, χ, hQ⟩ := Ĝ.exists_diagonal_torusEmbedding
  rw [← ht, hj]
  apply (Langlands.BaseChange.isSemisimple_toLin'_conj_iff Q⁻¹ _).mp
  rw [inv_inv]
  change Langlands.BaseChange.IsSemisimpleMatrix (Q * Ĝ.torusEmbedding t * Q⁻¹).val
  rw [hQ]
  exact Langlands.BaseChange.isSemisimple_toLin'_diagonal _

/-- Absorb the connected multiplier into the distinguished element, keeping
the extension and its cocycle. The remaining equivalence has central multiplier. -/
theorem intermediate (hx : IsLSEquivalence D E x)
    (hd : IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH) :
    ∃ (z : extensionCentralizerComponent D) (A : StandardEndoscopicDatum L),
      A.group = D.group ∧ A.s = z.val * D.s ∧ A.IsEquivalence E x := by
  obtain ⟨hx, hg, b, hb, c, hc, h⟩ := hx
  let z : extensionCentralizerComponent D := ⟨_, multiplier hx hg hc⟩
  have hs : MulAut.conj x (z.val * D.s) = b * E.s := by
    have hbc := Subgroup.mem_centralizer_iff.mp hb.2 _ (centralizes (D := E) ⟨c, hc⟩).1
    change c * b = b * c at hbc
    change MulAut.conj x D.s = _ at h
    rw [map_mul, show MulAut.conj x z.val = c⁻¹ from (MulAut.conj x).apply_symm_apply _, h,
      ← mul_assoc b, ← hbc, mul_assoc c, inv_mul_cancel_left]
  let A : StandardEndoscopicDatum L :=
    { D with
      s := z.val * D.s
      s_mem := by
        rw [mul_assoc]
        exact L.untwisted.dual.mul_mem (centralizes z).1 D.s_mem
      semisimple := adjusted_semisimple hd z
      dual_eq := adjusted_dual hx hg hb hs
      conj := by
        intro p hp
        let y := (z.val, (1 : W))
        let a := (D.cocycle p.2, (1 : W))
        have he : Commute y p := by
          apply Prod.ext
          · exact (centralizes z).2 p hp
          · exact (one_mul p.2).trans (mul_one p.2).symm
        have ha : Commute y a :=
          Prod.ext (Subgroup.mem_centralizer_iff.mp (D.isCocycle.2.1 p.2).2 _ (centralizes z).1) rfl
        have hy : (z.val * D.s, (1 : W)) = y * (D.s, (1 : W)) := by
          simp [y, Prod.mk_mul_mk]
        rw [hy, mul_inv_rev, mul_assoc y, ← mul_assoc, mul_assoc y, D.conj p hp]
        exact (ha.mul_right he).mul_inv_cancel }
  exact ⟨z, A, rfl, rfl, hx, hg, b, hb, hs⟩

end Langlands.Endoscopy.TransferFactor.Weil.LS
