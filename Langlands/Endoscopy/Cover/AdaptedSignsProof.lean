import Langlands.Endoscopy.Cover.AdaptedSigns
import Langlands.Endoscopy.Cover.WeakChevalleyProof
import Langlands.Endoscopy.Cover.PinningCorrectionProof

/-! # Transport and comparison of adapted matrix points -/

noncomputable section

namespace Langlands.Endoscopy.Cover

open GroupScheme Parameter TransferFactor Multiplicative Langlands.Group.RootBase

universe u v w t

namespace AdaptedSigns

variable {W Γ : Type u} [Group W] [Group Γ] {n : ℕ} {A : Subgroup (ComplexGL n × W)}
  {I : Type v} [Fintype I] {X : Type w} {Y : Type t} [AddCommGroup X] [AddCommGroup Y]
  {P : RootPairing I ℤ X Y} [P.IsReduced] {b : P.Base}
  {ρ : Representation ℤ Γ Y} {δ : Γ →* RootPairing.Aut P} {q : W →* Γ}
  {j : (Multiplicative Y →* ℂˣ) →* ComplexGL n}
  {x : I → Multiplicative ℂ →* ComplexGL n} {s : W → ComplexGL n}
  (D : DualTits.TwistData A P b ρ δ q j x s) {Z Z' : I → ComplexGL n}

private lemma conj_comp {G : Type*} [Group G] (c d z : G) :
    MulAut.conj c (MulAut.conj d z) = MulAut.conj (MulAut.conj c d) (MulAut.conj c z) := by
  simp only [MulAut.conj_apply]
  group

omit [Fintype I] [P.IsReduced] in
private lemma perm_conj (g : P.Aut) (ω : P.weylGroup) (k : I) :
    P.weylGroupToPerm (weylConj P g ω) (g.indexEquiv k) = g.indexEquiv (P.weylGroupToPerm ω k) := by
  have e : (weylConj P g ω : P.Aut) * g = g * ω := by
    rw [coe_weylConj, inv_mul_cancel_right]
  exact congrArg (fun f : P.Aut => f.indexEquiv k) e

private lemma section_action (hZ : IsWeakChevalley D.lifts Z) (w : W) (k : I) :
    EqOrInv (MulAut.conj (s w) (Z k)) (Z ((D.aut w).indexEquiv k)) := by
  obtain ⟨ω, a, rfl⟩ := IsWeakChevalley.exists_simple b k
  let i := (D.aut w).indexEquiv a
  have hs : EqOrInv (MulAut.conj (s w) (Z a)) (Z i) := by
    have h := (hZ.1 a a.property).map (MulAut.conj (s w))
    rw [MulAut.conj_apply (s w) (x _ _), (D.conj_root w a.property).2] at h
    exact h.trans (hZ.1 _ (D.aut_mem_support w _ a.property)).symm
  have h := (hZ.conj_tits ω a).symm.map (MulAut.conj (s w))
  have ht : MulAut.conj (s w) (DualTits.tits D.lifts ω) =
      DualTits.tits D.lifts (weylConj P (D.aut w) ω) := D.section_tits w ω
  rw [conj_comp, ht] at h
  rw [← perm_conj]
  exact h.trans ((hs.map (MulAut.conj _)).trans (hZ.conj_tits _ _))

private lemma ambient (hZ : IsWeakChevalley D.lifts Z) (w : W) (k : I) :
    EqOrInv (MulAut.conj (D.lift w * s w) (Z k)) (Z ((δ (q w)).indexEquiv k)) := by
  have h : (D.omega w : P.Aut) * D.aut w = δ (q w) := by
    rw [DualTits.TwistData.aut, Subgroup.coe_inv, mul_inv_cancel_left]
  rw [map_mul, MulAut.mul_apply, ← h]
  exact ((section_action D hZ w k).map (MulAut.conj (D.lift w))).trans
    (hZ.conj_tits (D.omega w) ((D.aut w).indexEquiv k))

variable {J : Type v} {X' : Type w} [AddCommGroup X'] {R : RootPairing J ℤ X' Y} {a : R.Base}
  {B : Subgroup (ComplexGL n × W)} {π : W →* Equiv.Perm a.support}
  {U U' : a.support → ℂ → ComplexGL n}

private lemma restricted (hZ : IsWeakChevalley D.lifts Z)
    (hπ : ∀ w (i : a.support), ρ (q w) (R.coroot i) = R.coroot (π w i))
    (hU : IsAdaptedAtOne P Z a U) (w : W) (i : a.support) :
    EqOrInv (MulAut.conj (D.lift w * s w) (U ((π w)⁻¹ i) 1)) (U i 1) := by
  obtain ⟨k, hk, hu⟩ := hU ((π w)⁻¹ i)
  obtain ⟨l, hl, hv⟩ := hU i
  have he : k = (δ (q w)).indexEquiv.symm l := by
    apply P.coroot.injective
    rw [← RootPairing.Hom.coroot_coweightMap_apply P P l (δ (q w)).toHom, D.delta, hk, hl,
      ← map_inv q, hπ, map_inv]
  have hkl : (δ (q w)).indexEquiv k = l := by rw [he, Equiv.apply_symm_apply]
  have h := ambient D hZ w k
  rw [hkl] at h
  exact (hu.map _).trans (h.trans hv.symm)

private lemma signed_value {u : Multiplicative ℂ →* ComplexGL n} {v : ComplexGL n} :
    EqOrInv v (u (ofAdd 1)) ↔ ∃ d : ℂˣ, d ^ 2 = 1 ∧ v = u (ofAdd (d : ℂ)) := by
  constructor
  · rintro (h | h)
    · exact ⟨1, one_pow _, h⟩
    · refine ⟨-1, by simp, h.trans ?_⟩
      rw [← map_inv]
      rfl
  · rintro ⟨d, hd, rfl⟩
    have hs : (d : ℂ) ^ 2 = 1 := by rw [← Units.val_pow_eq_pow_val, hd, Units.val_one]
    rcases sq_eq_one_iff.mp hs with h | h
    · rw [h]
    · right
      rw [h, ofAdd_neg, map_inv]

private lemma compare (hZ : IsWeakChevalley D.lifts Z) (hZ' : IsWeakChevalley D.lifts Z')
    (hU : IsAdaptedAtOne P Z a U) :
    IsAdaptedAtOne P Z' a U' ↔ ∀ i, EqOrInv (U' i 1) (U i 1) := by
  constructor
  · intro hU' i
    obtain ⟨k, hk, hu⟩ := hU i
    obtain ⟨l, hl, hv⟩ := hU' i
    obtain rfl := P.coroot.injective (hk.trans hl.symm)
    exact hv.trans ((hZ'.unique_sign hZ _).trans hu.symm)
  · intro hv i
    obtain ⟨k, hk, hu⟩ := hU i
    exact ⟨k, hk, (hv i).trans (hu.trans (hZ.unique_sign hZ' _))⟩

private lemma scaling {y y' : J → Multiplicative ℂ →* ComplexGL n}
    (hy : ∀ i ∈ a.support, IsDualRootHom B j (R.coroot i) (y i))
    (hy' : ∀ i ∈ a.support, IsDualRootHom B j (R.coroot i) (y' i)) :
    let V := fun (i : a.support) (r : ℂ) => y i (ofAdd r)
    let V' := fun (i : a.support) (r : ℂ) => y' i (ofAdd r)
    (∀ i, EqOrInv (V' i 1) (V i 1)) ↔ ∃ d : a.support → ℂˣ,
      (∀ i, d i ^ 2 = 1) ∧ V' = scaleRoots V d := by
  intro V V'
  constructor
  · intro h
    choose d hd he using fun i => signed_value.mp (h i)
    refine ⟨d, hd, ?_⟩
    funext i r
    by_cases hr : r = 0
    · subst r
      simp [scaleRoots, V, V']
    obtain ⟨t, ht⟩ := simpleValues_surjective R a (fun _ => Units.mk0 r hr)
    have ht' : (t (ofAdd (R.coroot i)) : ℂ) = r := congrArg Units.val (congrFun ht i)
    have hc := (hy' i i.2).2 t (ofAdd 1)
    have he' : y' i (ofAdd 1) = y i (ofAdd (d i : ℂ)) := he i
    rw [ht', toAdd_ofAdd, mul_one, he', (hy i i.2).2, ht', toAdd_ofAdd, mul_comm r] at hc
    exact hc.symm
  · rintro ⟨d, hd, he⟩ i
    apply signed_value.mpr
    refine ⟨d i, hd i, ?_⟩
    rw [he, scaleRoots, mul_one]

end AdaptedSigns

theorem adaptedSigns : AdaptedSignsStatement.{u,v,w,t} := by
  intro W Γ _ _ n A I _ X Y _ _ P _ b ρ δ q j x s D Z hZ
  refine ⟨AdaptedSigns.ambient D hZ, ?_⟩
  intro J X' _ R a B π y U hπ hy hU
  refine ⟨AdaptedSigns.restricted D hZ hπ hU, ?_⟩
  intro Z' y' hZ' hy' U'
  exact (AdaptedSigns.compare D hZ hZ' hU).trans (AdaptedSigns.scaling hy hy')

end Langlands.Endoscopy.Cover
