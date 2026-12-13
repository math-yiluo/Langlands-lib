import Langlands.BaseChange.Unitary.PrincipalSeriesElementaryCoroots

/-! # The matrix factors in the spherical integral

See `PrincipalSeriesElementaryFactors.md`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary.SimilitudeModel

open GeneralLinear PrincipalSeries ValuativeRel

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {n : ℕ} [NeZero n] {C : SimilitudeModel S n}
  {G : Type*} [Group G] [TopologicalSpace G] {B : BorelData G}
  {T : TorusCoordinates B} {R : RootData T} {j : Fin R.count}

private theorem factor_reduced {d : ℕ} (h : R.kind j = .reduced d) (z : ℂ) :
    R.rankOneC j z = (1 - ((T.q ^ d : ℕ) : ℂ)⁻¹ * z) / (1 - z) := by
  simp only [RootData.rankOneC, h, RankOneKind.qRoot, RankOneKind.residueDegree]

private theorem factor_multipliable {d : ℕ} (h : R.kind j = .multipliable d) (z : ℂ) :
    R.rankOneC j z = oddMiddleFactor (T.q ^ d) z := by
  have hs : Real.sqrt ((T.q : ℝ) ^ (2 * d)) = (T.q : ℝ) ^ d := by
    rw [Nat.mul_comm, pow_mul, Real.sqrt_sq (by positivity)]
  simp only [RootData.rankOneC, h, RankOneKind.qRoot, RankOneKind.residueDegree,
    RankOneKind.qHalf, Nat.cast_pow, hs, Complex.ofReal_inv, Complex.ofReal_pow,
    Complex.ofReal_natCast, oddMiddleFactor, sq, mul_inv_rev]

variable (M : C.MatrixChart B) {P : Option (StandardLeviShape C.unitary)}
  (hR : C.HasMatrixRootData T R M.incl P) (D : C.EntryDegrees T.q)
  (w : C.unitary.FixedIndex) {p : Fin n} {L : Type*} [Field L] [ValuativeRel L]
  [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  (A : UnramifiedFixedFieldParameter (C.unitary.B w) (C.unitary.fixedConj w w.property) L)

omit [IsTopologicalRing S] [T2Space S] [NeZero n] in
include A in
private theorem card_fixed : T.q ^ (D.degree w / 2) = LocalField.residueCardinality L := by
  have h : (T.q ^ (D.degree w / 2)) ^ 2 = LocalField.residueCardinality L ^ 2 := by
    rw [← pow_mul, Nat.div_mul_cancel (even_iff_two_dvd.mp (D.even w w.property)),
      ← D.card_eq]
    exact A.residueCardinality_eq
  exact Nat.pow_left_injective two_ne_zero h

private theorem no_half_even (hp : p.rev.val = p.val + 1) :
    ¬ M.HasHalfEntry T P (w.val,p,p.rev) := by
  rintro ⟨f, hf, he⟩
  have hne : p ≠ p.rev := by omega
  obtain ⟨_, c, hc, _⟩ := M.long_and_middle_of_entryWeightHom_eq_two_mul T
    (e := (w.val,p,p.rev)) hne hf.1.ne he
  have hrev : c.rev = c := congrArg Prod.snd hc
  have := Fin.val_rev p
  have := Fin.val_rev c
  omega

private theorem half_odd (hp : p.rev.val = p.val + 2)
    (he : C.IsPositiveEntry P (w.val,p,p.rev)) : M.HasHalfEntry T P (w.val,p,p.rev) := by
  have hl : C.IsLongEntry (w.val,p,p.rev) := Prod.ext w.property rfl
  have hc : C.indexConj (w.val,oddMid hp) = (w.val,oddMid hp) :=
    Prod.ext w.property (oddMid_rev hp)
  have hlt : p < oddMid hp := by rw [Fin.lt_def, oddMid_val]; omega
  have hlt' : oddMid hp < p.rev := by rw [Fin.lt_def, oddMid_val]; omega
  refine ⟨(w.val,p,oddMid hp), ⟨hlt, ?_⟩, M.entryWeightHom_long_eq_two_mul T _ _ _ _ hl hc⟩
  intro Q hQ
  have hm : Monotone (Q.blocks w).coordinateBlock := by
    intro i j hij
    by_contra! h
    let b := Q.blocks w
    have hlt := b.index_lt_index_of_block_lt h (b.indexEquiv.symm j).2 (b.indexEquiv.symm i).2
    change b.indexEquiv (b.indexEquiv.symm j) < b.indexEquiv (b.indexEquiv.symm i) at hlt
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hlt
    exact hij.not_gt hlt
  exact le_antisymm (hm hlt.le) ((hm hlt'.le).trans_eq (he.2 Q hQ).symm)

include hR D in
theorem MatrixChart.rankOneC_of_not_long {e : C.MatrixEntry} (he : C.IsPositiveEntry P e)
    (hj : R.root j = M.entryWeightHom T e) (hl : ¬ C.IsLongEntry e) (z : ℂ) :
    R.rankOneC j z = (1 - (LocalField.residueCardinality (C.unitary.B e.1) : ℂ)⁻¹ * z) / (1 - z) := by
  have hk := M.kind_eq_entryKind R hR D he hj
  simp only [entryKind, hl, ↓reduceIte] at hk
  rw [factor_reduced hk, ← D.card_eq]
  rfl

include hR D A in
theorem MatrixChart.rankOneC_middle (hp : p.rev.val = p.val + 1)
    (he : C.IsPositiveEntry P (w.val,p,p.rev))
    (hj : R.root j = M.entryWeightHom T (w.val,p,p.rev)) (z : ℂ) :
    R.rankOneC j z = (1 - (LocalField.residueCardinality L : ℂ)⁻¹ * z) / (1 - z) := by
  have hk := M.kind_eq_entryKind R hR D he hj
  have hl : C.IsLongEntry (w.val,p,p.rev) := Prod.ext w.property rfl
  simp only [entryKind, hl, no_half_even (T := T) (P := P) M w hp, ↓reduceIte] at hk
  rw [factor_reduced hk, card_fixed (T := T) D w A]

include hR D A in
theorem MatrixChart.rankOneC_odd (hp : p.rev.val = p.val + 2)
    (he : C.IsPositiveEntry P (w.val,p,p.rev))
    (hj : R.root j = M.entryWeightHom T (w.val,p,p.rev)) (z : ℂ) :
    R.rankOneC j z = oddMiddleFactor (LocalField.residueCardinality L) z := by
  have hk := M.kind_eq_entryKind R hR D he hj
  have hl : C.IsLongEntry (w.val,p,p.rev) := Prod.ext w.property rfl
  simp only [entryKind, hl, half_odd (T := T) M w hp he, ↓reduceIte] at hk
  rw [factor_multipliable hk, card_fixed (T := T) D w A]

/-- An ambient character realizes the prescribed parameter on the coroot orders. -/
def HasCorootParameter (C : SimilitudeModel S n) (e : C.MatrixEntry)
    (χ : C.principalSeriesBorel.UnramifiedCharacter) (z : ℂ) : Prop :=
  ∀ t : C.T, C.HasCorootOrders e t → z = (χ.toMonoidHom t : ℂ)

variable [LinearOrder C.unitary.W]

include hR D in
/-- The ambient rank-one integral with the factor read in a matrix chart. The
character parameter is specified by its values on elements of the given orders. -/
theorem MatrixChart.hasSphericalIntegral_elementary (h2 : IsUnit (2 : S))
    {e : C.MatrixEntry} (he : C.IsElementaryEntry e) (hp : C.IsPositiveEntry P e)
    (hj : R.root j = M.entryWeightHom T e) {σ : C.unitary.W → Equiv.Perm (Fin n)}
    (hσ : C.IsMirrorFamily σ) (hs : σ = C.entryReflectionFamily e)
    (χ : C.principalSeriesBorel.UnramifiedCharacter) (z : ℂ)
    (hz : C.HasCorootParameter e χ z) (hn : ‖z‖ < 1) :
    (C.principalSeriesBorel_isIwasawa h2).HasSphericalIntegral
      (C.permRepresentative hσ) χ (R.rankOneC j z) := by
  cases he with
  | split w p q hpq =>
    rw [C.entryReflectionFamily_split] at hs
    subst σ
    have hl : ¬ C.IsLongEntry (w.val,p,q) := fun h => w.property.ne' (congrArg Prod.fst h)
    have heq : z = C.splitCorootValue w hpq χ :=
      hz _ (C.hasCorootOrders_split w hpq (Units.mk0 _ (LocalField.uniformizer_ne_zero _))
        (LocalField.ord_uniformizer _))
    rw [M.rankOneC_of_not_long hR D hp hj hl, heq]
    exact C.principalSeriesBorel_hasSphericalIntegral_splitStep w hpq h2 χ (heq ▸ hn)
  | inert w p q hpq hq =>
    rw [C.entryReflectionFamily_inert w hpq hq] at hs
    subst σ
    have hl : ¬ C.IsLongEntry (w.val,p,q) := by
      intro h
      have he : p.rev = q := congrArg Prod.snd h
      have := Fin.val_rev p
      have := Fin.val_rev q
      omega
    have heq : z = C.inertCorootValue w hpq hq χ :=
      hz _ (C.hasCorootOrders_inert w hpq hq (Units.mk0 _ (LocalField.uniformizer_ne_zero _))
        (LocalField.ord_uniformizer _))
    rw [M.rankOneC_of_not_long hR D hp hj hl, heq]
    exact C.principalSeriesBorel_hasSphericalIntegral_inertStep w hpq hq h2 χ (heq ▸ hn)
  | middle w p h =>
    rw [C.entryReflectionFamily_middle] at hs
    subst σ
    let F := C.unitary.fixedLocalData w w.property
    let := F.topology
    let := F.valuativeRel
    let := F.localField
    let A := C.unitary.fixedParameters w w.property
    have heq : z = C.middleCorootValue w h A.toFixedFieldParameter χ :=
      hz _ (C.hasCorootOrders_middle w A h (Units.mk0 _ (LocalField.uniformizer_ne_zero _))
        (LocalField.ord_uniformizer _))
    rw [M.rankOneC_middle hR D w A h hp hj, heq]
    exact C.principalSeriesBorel_hasSphericalIntegral_middleStep w h A.toFixedFieldParameter
      h2 χ (heq ▸ hn)
  | odd w p h =>
    rw [C.entryReflectionFamily_middle] at hs
    subst σ
    let F := C.unitary.fixedLocalData w w.property
    let := F.topology
    let := F.valuativeRel
    let := F.localField
    let A := C.unitary.fixedParameters w w.property
    have heq : z = C.oddCorootValue w h A χ :=
      hz _ (C.hasCorootOrders_odd w A h (Units.mk0 _ (LocalField.uniformizer_ne_zero _))
        (LocalField.ord_uniformizer _))
    rw [M.rankOneC_odd hR D w A h hp hj, heq]
    exact C.principalSeriesBorel_hasSphericalIntegral_oddMiddleStep w h A h2 χ (heq ▸ hn)

/-- In the full chart the parameter hypothesis follows directly from the reflection. -/
theorem hasCorootParameter_full (h2 : IsUnit (2 : S))
    {T : TorusCoordinates C.principalSeriesBorel} (R : RootData T) {j : Fin R.count}
    {e : C.MatrixEntry} (he : C.IsElementaryEntry e)
    {s : C.principalSeriesBorel.W}
    (hs : (C.principalSeriesMatrixModel h2).weylPerm s = C.entryReflectionFamily e)
    (hj : R.root j = (C.fullMatrixChart h2).entryWeightHom T e)
    (χ : C.principalSeriesBorel.UnramifiedCharacter) : C.HasCorootParameter e χ (R.z χ j) := by
  intro t ht
  exact (C.fullMatrixChart h2).z_eq_of_hasCorootOrders C R he (s := s) hs hj (t := t) ht χ

end Langlands.BaseChange.Unitary.SimilitudeModel
