import Langlands.Covering.KazhdanPatterson.SplitMonomialKernel
import Langlands.Group.RankOneBruhatCovering

/-! # The rank-one multiplication step for canonical type A lifts -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear
open GeneralLinear.Iwasawa (diagonalUnits diagonalUnits_mul_mul_apply)
open Matrix (SpecialLinearGroup)
open Matrix.SpecialLinearGroup (toGL toGL_injective transvection)
open Group.RankOneBruhat

variable {F W : Type*} [Field F] [Group W] {r : ℕ}
  {q : W →* SpecialLinearGroup (Fin (r + 1)) F}
  (e : ℕ) (hq : Function.Surjective q) (he : (e : F) ≠ 0)
  (hc : q.ker ≤ Subgroup.center W) (hk : ∀ z ∈ q.ker, z ^ e = 1)

/-- The canonical lift of the upper-unipotent subgroup. -/
abbrev splitUpperHom : slUpperUnipotent (r + 1) F →* W :=
  (slUpperUnipotentSplitting e he q hq hc hk).default.val

private theorem splitUpperHom_projects (a : slUpperUnipotent (r + 1) F) :
    q (splitUpperHom e hq he hc hk a) = a.val :=
  (slUpperUnipotentSplitting e he q hq hc hk).default.property a

private def upperRoot {i j : Fin (r + 1)} (hij : i < j) (a : F) : slUpperUnipotent (r + 1) F :=
  ⟨transvection hij.ne a, by
    change toGL (transvection hij.ne a) ∈ upperUnipotent (r + 1) F
    rw [mem_upperUnipotent_iff]
    constructor
    · intro k l hlk
      change Matrix.transvection i j a k l = 0
      have hentry : ¬ (i = k ∧ j = l) := by rintro ⟨rfl, rfl⟩; exact hij.not_gt hlk
      simp [Matrix.transvection, hentry, hlk.ne.symm]
    · intro k
      change Matrix.transvection i j a k k = 1
      have hentry : ¬ (i = k ∧ j = k) := by rintro ⟨rfl, hk⟩; exact hij.ne hk.symm
      simp [Matrix.transvection, hentry]⟩

private theorem splitUpperHom_root {i j : Fin (r + 1)} (hij : i < j) (a : F) :
    splitUpperHom e hq he hc hk (upperRoot hij a) = transvectionPowerLift e hq hij.ne a := by
  let u := upperRoot hij ((e : F)⁻¹ * a)
  have hroot := transvectionPowerLift_eq_pow e hq hc hk hij.ne a
    (splitUpperHom e hq he hc hk u) (splitUpperHom_projects e hq he hc hk u)
  have hu : u ^ e = upperRoot hij a := by
    apply Subtype.ext
    have h := (transvectionPowerHom e hq hc hk he hij.ne).map_pow
      (Multiplicative.ofAdd ((e : F)⁻¹ * a)) e
    change transvectionPowerLift e hq hij.ne (e • ((e : F)⁻¹ * a)) =
      (transvectionPowerLift e hq hij.ne ((e : F)⁻¹ * a)) ^ e at h
    rw [nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ he, one_mul] at h
    change (transvection hij.ne ((e : F)⁻¹ * a)) ^ e = transvection hij.ne a
    simpa only [map_pow, transvectionPowerLift_projects e hq he] using (congrArg q h).symm
  rw [hroot, ← map_pow, hu]

private theorem monomial_conj_entry (w : Equiv.Perm (Fin (r + 1))) (d : Fin (r + 1) → Fˣ)
    (g : GeneralLinear (r + 1) F) (a b : Fin (r + 1)) :
    (monomialRepresentative w d * g * (monomialRepresentative w d)⁻¹) a b =
      (d (w⁻¹ a) : F) * g (w⁻¹ a) (w⁻¹ b) * ((d (w⁻¹ b))⁻¹ : Fˣ) := by
  rw [monomialRepresentative, mul_inv_rev, ← map_inv diagonalUnits]
  rw [show permutation (r + 1) F w * diagonalUnits d * g *
      (diagonalUnits d⁻¹ * (permutation (r + 1) F w)⁻¹) =
    permutation (r + 1) F w * (diagonalUnits d * g * diagonalUnits d⁻¹) *
      (permutation (r + 1) F w)⁻¹ from by group]
  rw [permutation_conjugate_entry, diagonalUnits_mul_mul_apply]
  rfl

private theorem simpleSwap_lt_of_lt (i : Fin r) {a b : Fin (r + 1)} (hab : a < b)
    (ht : ¬ (a = i.castSucc ∧ b = i.succ)) : simpleSwap i a < simpleSwap i b := by
  simp only [simpleSwap, Equiv.swap_apply_def]
  split_ifs with ha h'a hb h'b <;> simp only [Fin.lt_def, Fin.ext_iff, Fin.val_castSucc,
    Fin.val_succ] at * <;> omega

private theorem simpleWeyl_conj_mem_upper (i : Fin r) (g : slUpperUnipotent (r + 1) F)
    (hg : g.val.val i.castSucc i.succ = 0) :
    simpleWeylMatrix i * g.val * (simpleWeylMatrix i)⁻¹ ∈ slUpperUnipotent (r + 1) F := by
  let w := simpleSwap i
  let d (j : Fin (r + 1)) : Fˣ := if j = i.succ then -1 else 1
  have hw : w⁻¹ = w := by simp [w, simpleSwap]
  have hd : toGL (simpleWeylMatrix i) = monomialRepresentative w d := toGL_simpleWeylMatrix i
  have hgl := (mem_upperUnipotent_iff _ _ (toGL g.val)).mp g.property
  change toGL (simpleWeylMatrix i * g.val * (simpleWeylMatrix i)⁻¹) ∈ upperUnipotent (r + 1) F
  rw [map_mul, map_mul, map_inv, hd, mem_upperUnipotent_iff]
  constructor
  · intro a b hba
    rw [monomial_conj_entry, hw]
    by_cases h : b = i.castSucc ∧ a = i.succ
    · obtain ⟨rfl, rfl⟩ := h
      rw [show w i.succ = i.castSucc by simp [w, simpleSwap],
        show w i.castSucc = i.succ by simp [w, simpleSwap]]
      exact by simp [hg]
    · have hzero : g.val.val (w a) (w b) = 0 := hgl.1 _ _ (simpleSwap_lt_of_lt i hba h)
      change (d (w a) : F) * g.val.val (w a) (w b) * ((d (w b))⁻¹ : Fˣ) = 0
      rw [hzero, mul_zero, zero_mul]
  · intro a
    rw [monomial_conj_entry, hgl.2, mul_one, ← Units.val_mul, mul_inv_cancel]
    rfl

private theorem conj_splitUpperHom_mem {g : W} (u : slUpperUnipotent (r + 1) F)
    (hu : q g * u.val * (q g)⁻¹ ∈ slUpperUnipotent (r + 1) F) :
    g * splitUpperHom e hq he hc hk u * g⁻¹ ∈ (splitUpperHom e hq he hc hk).range := by
  let v : slUpperUnipotent (r + 1) F := ⟨_, hu⟩
  refine ⟨v, ?_⟩
  apply eq_mul_inv_of_mul_eq
  exact unipotentLift_mul_eq_mul e he hc hk (splitUpperHom e hq he hc hk)
    (splitUpperHom_projects e hq he hc hk) v u g (by dsimp [v]; group)

private theorem conj_diagonal_mem_upper (t : slDiagonalTorus r F) (u : slUpperUnipotent (r + 1) F) :
    t.val * u.val * t.val⁻¹ ∈ slUpperUnipotent (r + 1) F := by
  obtain ⟨d, hd⟩ := t.property
  have hD : toGL t.val = monomialRepresentative 1 d.val := by
    rw [← hd, monomialRepresentative, map_one, one_mul]
    exact Units.ext rfl
  have hu := (mem_upperUnipotent_iff _ _ (toGL u.val)).mp u.property
  change toGL (t.val * u.val * t.val⁻¹) ∈ upperUnipotent (r + 1) F
  rw [map_mul, map_mul, map_inv, hD, mem_upperUnipotent_iff]
  constructor
  · intro a b hba
    rw [monomial_conj_entry, inv_one, Equiv.Perm.one_apply, Equiv.Perm.one_apply, hu.1 _ _ hba]
    simp
  · intro a
    rw [monomial_conj_entry, hu.2, mul_one, ← Units.val_mul, mul_inv_cancel]
    rfl

variable (h : HasTrivialCorootDefects e hq he hc hk)

private theorem splitGeneratedMonomial_mem_of_weyl (w : Equiv.Perm (Fin (r + 1))) :
    (powerMonomialLiftData e hq he).weylLift w ∈ splitGeneratedMonomial e hq he hc hk h := by
  rw [MonomialLiftData.weylLift]
  apply Subgroup.list_prod_mem
  intro x hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
  exact splitGeneratedMonomial_mem_of_simple e hq he hc hk h i

private theorem simpleRootWeyl_mem_splitGeneratedMonomial (hr : 2 ≤ r) (i : Fin r) (a : Fˣ) :
    rootWeylPowerLift e hq i.castSucc i.succ (Fin.castSucc_lt_succ (i := i)).ne a ∈
      splitGeneratedMonomial e hq he hc hk h := by
  let M := splitGeneratedMonomial e hq he hc hk h
  have hd := rootCorootPowerLift_mem_splitCorootDiagonal e hq he hc hk h hr
    (Fin.castSucc_lt_succ (i := i)).ne a
  obtain ⟨t, ht⟩ := hd
  have hm := splitGeneratedMonomial_mem_of_simple e hq he hc hk h i
  have hprod := M.mul_mem (ht ▸ splitGeneratedMonomial_mem_of_diagonal e hq he hc hk h t) (M.inv_mem hm)
  change rootCorootPowerLift e hq (Fin.castSucc_lt_succ (i := i)).ne a *
    (rootWeylPowerLift e hq i.castSucc i.succ (Fin.castSucc_lt_succ (i := i)).ne (-1))⁻¹ ∈ M at hprod
  rwa [rootWeylPowerLift_neg e hq he hc hk, inv_inv, rootCorootPowerLift, inv_mul_cancel_right] at hprod

private theorem oppositeSimpleRootWeyl_mem_splitGeneratedMonomial (hr : 2 ≤ r) (i : Fin r) (a : Fˣ) :
    rootWeylPowerLift e hq i.succ i.castSucc (Fin.castSucc_lt_succ (i := i)).ne.symm a ∈
      splitGeneratedMonomial e hq he hc hk h := by
  let m := (powerMonomialLiftData e hq he).simpleWeyl i
  let M := splitGeneratedMonomial e hq he hc hk h
  let w := simpleSwap i
  let d (j : Fin (r + 1)) : Fˣ := if j = i.succ then -1 else 1
  have hd : toGL (q m) = monomialRepresentative w d := by
    rw [(powerMonomialLiftData e hq he).simpleWeyl_projects, toGL_simpleWeylMatrix]
  have h₁ : w i.castSucc = i.succ := by simp [w, simpleSwap]
  have h₂ : w i.succ = i.castSucc := by simp [w, simpleSwap]
  have hscale : d i.castSucc / d i.succ * (-a) = a := by simp [d, (Fin.castSucc_lt_succ (i := i)).ne]
  have heq := monomial_conj_rootWeylPowerLift e hq hc hk m w d hd _ _
    (Fin.castSucc_lt_succ (i := i)).ne (-a)
  simp only [h₁, h₂, hscale] at heq
  rw [← heq]
  have hm := splitGeneratedMonomial_mem_of_simple e hq he hc hk h i
  exact M.mul_mem (M.mul_mem hm (simpleRootWeyl_mem_splitGeneratedMonomial e hq he hc hk h hr i (-a)))
    (M.inv_mem hm)


private theorem conjugatedRoot_mem_upper {g : W} {w : Equiv.Perm (Fin (r + 1))}
    {d : Fin (r + 1) → Fˣ} (hg : toGL (q g) = monomialRepresentative w d)
    {i j : Fin (r + 1)} (hij : i ≠ j) (hw : w i < w j) (a : F) :
    g * transvectionPowerLift e hq hij a * g⁻¹ ∈ (splitUpperHom e hq he hc hk).range := by
  rw [conj_transvectionPowerLift e hq hc hk g hij hw.ne _
    (monomial_conj_transvection (q g) w d hg hij)]
  exact ⟨upperRoot hw _, splitUpperHom_root e hq he hc hk hw _⟩

private theorem simpleWeyl_mul_mem_upper_monomial_upper (hr : 2 ≤ r) (i : Fin r)
    {g : W} (hg : g ∈ doubleCosets (splitUpperHom e hq he hc hk).range
      (splitGeneratedMonomial e hq he hc hk h)) :
    (powerMonomialLiftData e hq he).simpleWeyl i * g ∈ doubleCosets
      (splitUpperHom e hq he hc hk).range (splitGeneratedMonomial e hq he hc hk h) := by
  let s := splitUpperHom e hq he hc hk
  let M := splitGeneratedMonomial e hq he hc hk h
  let rᵢ := (powerMonomialLiftData e hq he).simpleWeyl i
  let i₀ := i.castSucc
  let i₁ := i.succ
  have hlt : i₀ < i₁ := Fin.castSucc_lt_succ
  let A := (transvectionPowerHom e hq hc hk he hlt.ne).range
  let B := (transvectionPowerHom e hq hc hk he hlt.ne.symm).range
  let V := {z : W | ∃ u : slUpperUnipotent (r + 1) F, u.val.val i₀ i₁ = 0 ∧ s u = z}
  refine mul_mem_doubleCosets_of_rankOne (splitGeneratedMonomial_mem_of_simple e hq he hc hk h i)
    A B V ?_ ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨u, rfl⟩
    let c := u.val.val i₀ i₁
    let v := u * upperRoot hlt (-c)
    have hv : v.val.val i₀ i₁ = 0 := by
      change (u.val.val * Matrix.transvection i₀ i₁ (-c)) i₀ i₁ = 0
      rw [Matrix.mul_transvection_apply_same]
      have hu := (mem_upperUnipotent_iff _ _ (toGL u.val)).mp u.property
      change u.val.val i₀ i₁ + -c * toGL u.val i₀ i₀ = 0
      rw [hu.2 i₀, mul_one, add_neg_cancel]
    have huv : v * upperRoot hlt c = u := by
      apply Subtype.ext
      change u.val * transvection hlt.ne (-c) * transvection hlt.ne c = u.val
      rw [mul_assoc, ← Matrix.SpecialLinearGroup.transvection_add, neg_add_cancel]
      simp
    refine ⟨s v, ⟨v, hv, rfl⟩, s (upperRoot hlt c), ?_, ?_⟩
    · exact ⟨Multiplicative.ofAdd c, (splitUpperHom_root e hq he hc hk hlt c).symm⟩
    · rw [← map_mul, huv]
  · rintro _ ⟨u, hu, rfl⟩
    apply conj_splitUpperHom_mem e hq he hc hk u
    rw [(powerMonomialLiftData e hq he).simpleWeyl_projects]
    exact simpleWeyl_conj_mem_upper i u hu
  · rintro _ ⟨c, rfl⟩
    let w := simpleSwap i
    let d (j : Fin (r + 1)) : Fˣ := if j = i₁ then -1 else 1
    have hd : toGL (q rᵢ) = monomialRepresentative w d := by
      rw [(powerMonomialLiftData e hq he).simpleWeyl_projects, toGL_simpleWeylMatrix]
    have hw : w i₁ < w i₀ := by simp [w, i₀, i₁, simpleSwap]
    exact conjugatedRoot_mem_upper e hq he hc hk hd hlt.ne.symm hw c.toAdd
  · rintro _ ⟨c, rfl⟩ hne
    have hcne : c.toAdd ≠ 0 := by
      intro hz
      exact hne ((congrArg (transvectionPowerHom e hq hc hk he hlt.ne)
        (show c = 1 from hz)).trans (map_one _))
    let b := - Units.mk0 c.toAdd⁻¹ (inv_ne_zero hcne)
    have hb : -(↑(b⁻¹) : F) = c.toAdd := by simp [b]
    let y := transvectionPowerLift e hq hlt.ne.symm (b : F)
    have hy : y ∈ B := ⟨Multiplicative.ofAdd (b : F), rfl⟩
    refine ⟨y⁻¹, B.inv_mem hy, rootWeylPowerLift e hq i₁ i₀ hlt.ne.symm b,
      oppositeSimpleRootWeyl_mem_splitGeneratedMonomial e hq he hc hk h hr i b,
      y⁻¹, B.inv_mem hy, ?_⟩
    change transvectionPowerLift e hq hlt.ne c.toAdd =
      y⁻¹ * rootWeylPowerLift e hq i₁ i₀ hlt.ne.symm b * y⁻¹
    rw [rootWeylPowerLift, hb]
    change _ = y⁻¹ * (y * (transvectionPowerLift e hq hlt.ne c.toAdd * y)) * y⁻¹
    group
  · intro n hn
    obtain ⟨w, d, hd⟩ := splitGeneratedMonomial_isMonomial e hq he hc hk h (M.inv_mem hn)
    rcases lt_or_gt_of_ne (w.injective.ne hlt.ne) with hp | hm
    · left
      rintro _ ⟨x, rfl⟩
      change n⁻¹ * transvectionPowerLift e hq hlt.ne x.toAdd * n ∈ s.range
      simpa only [inv_inv] using conjugatedRoot_mem_upper e hq he hc hk hd hlt.ne hp x.toAdd
    · right
      rintro _ ⟨x, rfl⟩
      change n⁻¹ * transvectionPowerLift e hq hlt.ne.symm x.toAdd * n ∈ s.range
      simpa only [inv_inv] using conjugatedRoot_mem_upper e hq he hc hk hd hlt.ne.symm hm x.toAdd

include he hc hk h in
/-- In rank at least two, if the canonical coroot words have trivial defects,
then the subgroup generated by the canonical root lifts has trivial projection kernel. -/
theorem eq_one_of_mem_rootLiftClosure_of_projects_one (hr : 2 ≤ r) {g : W}
    (hg : g ∈ Subgroup.closure {z : W | ∃ (i j : Fin (r + 1)) (hij : i ≠ j) (a : F),
      z = transvectionPowerLift e hq hij a}) (hqg : q g = 1) : g = 1 := by
  let s := splitUpperHom e hq he hc hk
  let U := s.range
  let T := (splitCorootDiagonal e hq he hc hk h).range
  let M := splitGeneratedMonomial e hq he hc hk h
  let R := Set.range (powerMonomialLiftData e hq he).simpleWeyl
  let Γ := Subgroup.closure ((U : Set W) ∪ (T : Set W) ∪ R)
  have hT : T ≤ M := by
    rintro _ ⟨t, rfl⟩
    exact splitGeneratedMonomial_mem_of_diagonal e hq he hc hk h t
  have hΓ : (Γ : Set W) ⊆ doubleCosets U M := by
    apply generated_subset_doubleCosets T hT ?_ R ?_ ?_
    · rintro _ ⟨t, rfl⟩ _ ⟨u, rfl⟩
      apply conj_splitUpperHom_mem e hq he hc hk u
      rw [splitCorootDiagonal_projects]
      exact conj_diagonal_mem_upper t u
    · rintro _ ⟨i, rfl⟩ g' hg'
      exact simpleWeyl_mul_mem_upper_monomial_upper e hq he hc hk h hr i hg'
    · rintro _ ⟨i, rfl⟩
      let m := (powerMonomialLiftData e hq he).simpleWeyl i
      refine ⟨(m * m)⁻¹, T.inv_mem ?_, by change m⁻¹ = (m * m)⁻¹ * m; group⟩
      rw [powSimpleWeyl_sq e hq he hc hk]
      exact rootCorootPowerLift_mem_splitCorootDiagonal e hq he hc hk h hr _ _
  have hMΓ : M ≤ Γ := splitGeneratedMonomial_le e hq he hc hk h Γ
    (fun _ hz => Subgroup.subset_closure (Or.inl (Or.inr hz)))
    (fun i => Subgroup.subset_closure (Or.inr ⟨i, rfl⟩))
  have hroot (i j : Fin (r + 1)) (hij : i ≠ j) (a : F) : transvectionPowerLift e hq hij a ∈ Γ := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Subgroup.subset_closure (Or.inl (Or.inl ⟨upperRoot hlt a,
        splitUpperHom_root e hq he hc hk hlt a⟩))
    · let w := Equiv.swap i j
      let m := (powerMonomialLiftData e hq he).weylLift w
      have hm := hMΓ (splitGeneratedMonomial_mem_of_weyl e hq he hc hk h w)
      obtain ⟨d, hd⟩ := weylMatrix_monomial (F := F) w
      have hd' : toGL (q m) = monomialRepresentative w d :=
        (congrArg toGL ((powerMonomialLiftData e hq he).weylLift_projects w)).trans hd
      let c : F := ↑(d j / d i : Fˣ)
      let b := a / c
      have hcnz : c ≠ 0 := (d j / d i).ne_zero
      have hb : c * b = a := by rw [mul_comm]; exact div_mul_cancel₀ _ hcnz
      have hcj := conj_transvectionPowerLift e hq hc hk m hgt.ne (w.injective.ne hgt.ne) c
        (monomial_conj_transvection (q m) w d hd' hgt.ne) b
      simp only [hb, w, Equiv.swap_apply_left, Equiv.swap_apply_right] at hcj
      rw [← hcj]
      exact Γ.mul_mem (Γ.mul_mem hm (Subgroup.subset_closure
        (Or.inl (Or.inl ⟨upperRoot hgt b, splitUpperHom_root e hq he hc hk hgt b⟩)))) (Γ.inv_mem hm)
  have hgΓ : g ∈ Γ := ((Subgroup.closure_le _).mpr
    (by rintro _ ⟨i, j, hij, a, rfl⟩; exact hroot i j hij a)) hg
  obtain ⟨u, ⟨u₀, rfl⟩, m, hm, v, ⟨v₀, rfl⟩, rfl⟩ := hΓ hgΓ
  obtain ⟨w, d, hd⟩ := splitGeneratedMonomial_isMonomial e hq he hc hk h hm
  have hs (u : slUpperUnipotent (r + 1) F) : q (s u) = u.val :=
    splitUpperHom_projects e hq he hc hk u
  change q (s u₀ * m * s v₀) = 1 at hqg
  have hGL : (1 : GeneralLinear (r + 1) F) = toGL u₀.val * monomialRepresentative w d * toGL v₀.val := by
    simpa only [map_one, map_mul, hs, hd] using congrArg toGL hqg.symm
  let dc := monomialDoubleCosetEquiv (n := r + 1) (K := F)
  have hWD : (w, d) = (1, 1) := dc.injective (by
    change DoubleCoset.mk (upperUnipotent (r + 1) F) (upperUnipotent (r + 1) F)
        (monomialRepresentative w d) =
      DoubleCoset.mk (upperUnipotent (r + 1) F) (upperUnipotent (r + 1) F)
        (monomialRepresentative 1 1)
    apply DoubleCoset.eq.mpr
    exact ⟨toGL u₀.val, u₀.property, toGL v₀.val, v₀.property, by
      simpa only [monomialRepresentative, map_one, one_mul] using hGL⟩)
  have hqm : q m = 1 := by
    apply toGL_injective
    have hw : w = 1 := congrArg Prod.fst hWD
    have hd' : d = 1 := congrArg Prod.snd hWD
    rw [hd, hw, hd']
    simp [monomialRepresentative]
  have hm1 := eq_one_of_mem_splitGeneratedMonomial_of_projects_one e hq he hc hk h hr hm hqm
  have huv : u₀ * v₀ = 1 := by
    apply Subtype.ext
    simpa only [Subgroup.coe_mul, Subgroup.coe_one, map_mul, hqm, mul_one, hs] using hqg
  rw [hm1, mul_one, ← map_mul, huv, map_one]

end Langlands.KazhdanPatterson
