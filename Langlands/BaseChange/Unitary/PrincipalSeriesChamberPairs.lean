import Langlands.BaseChange.Unitary.PrincipalSeriesMatrixChambers
import Langlands.BaseChange.Unitary.PrincipalSeriesIntertwiningFactorization

/-! # Pairing weak chambers by a convergent Weyl translation -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary.SimilitudeModel

open PrincipalSeries StandardLeviShape Langlands.Group.RelativeWeyl

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {n : ℕ} [NeZero n] {C : SimilitudeModel S n}
  {G : Type*} [Group G] [TopologicalSpace G] {B : BorelData G}
  (M : C.MatrixChart B) {T : TorusCoordinates B} {R : RootData T}
  {P : Option (StandardLeviShape C.unitary)}

namespace MatrixChart

/-- Availability of compact representatives of all compatible permutations in the blocks. -/
def HasBlockPermutations (P : Option (StandardLeviShape C.unitary)) : Prop :=
  ∀ σ : C.unitary.W → Equiv.Perm (Fin n), C.IsMirrorFamily σ →
    (∀ w i, blockLabel P w (σ w i) = blockLabel P w i) →
    ∃ x : B.WeylRepresentative, M.model.weylPerm x.classOf = σ

/-- A convergent Weyl translation to an antidominant character with the same coordinate
parameters as the translate by block reversal. -/
structure ChamberPair (P : Option (StandardLeviShape C.unitary)) (R : RootData T)
    (d a : B.UnramifiedCharacter) : Prop where
  anti : R.IsAntidominant a
  reversed : ∀ w i, M.lambda T d (w,i) = M.lambda T a (w, blockReversal P w i)
  convergent : ∃ x : B.WeylRepresentative, x.translate d = a ∧ R.InConvergenceCone d x.classOf

variable {lam : C.unitary.W × Fin n → ℝ}

private theorem exists_sort (hp : M.HasBlockPermutations P) (hl : IsLevelParameter P lam) :
    ∃ x : B.WeylRepresentative,
      (∀ w i, lam (w,M.model.weylPerm x.classOf w i) = lam (w,blockReversal P w i)) ∧
      ∀ e : C.MatrixEntry, C.IsPositiveEntry P e →
        M.model.weylPerm x.classOf e.1 e.2.2 < M.model.weylPerm x.classOf e.1 e.2.1 →
        lam (e.1,blockReversal P e.1 e.2.1) < lam (e.1,blockReversal P e.1 e.2.2) := by
  let Q := levelShape P lam hl
  let r := blockReversal P
  let s := blockReversal (some Q)
  have hs (w i) : blockLabel P w (s w i) = blockLabel P w i ∧ lam (w,s w i) = lam (w,i) :=
    (coordinateBlock_levelShape_eq_iff hl w _ _).mp (Fin.ext (blockLabel_reversal (some Q) w i))
  obtain ⟨x,hx⟩ := hp (s * r) (IsMirrorFamily.mul C (C.isMirrorFamily_blockReversal _)
    (C.isMirrorFamily_blockReversal _)) (fun w i => (hs w (r w i)).1.trans (blockLabel_reversal P w i))
  refine ⟨x, fun w i => ?_, fun e he hi => ?_⟩
  · rw [hx]
    exact (hs w (r w i)).2
  · have hr := C.blockReversal_positiveEntry P e he
    have hb : blockLabel P e.1 (r e.1 e.2.2) = blockLabel P e.1 (r e.1 e.2.1) := by
      simp only [r, blockLabel_reversal]
      exact ((C.isPositiveEntry_iff_blockLabel P e).mp he).2.symm
    apply lt_of_le_of_ne (hl.antitone _ _ _ hr.le hb)
    intro heq
    have hb' : blockLabel (some Q) e.1 (r e.1 e.2.2) = blockLabel (some Q) e.1 (r e.1 e.2.1) :=
      congrArg Fin.val ((coordinateBlock_levelShape_eq_iff hl e.1 _ _).mpr ⟨hb,heq.symm⟩)
    rw [hx] at hi
    exact (blockReversal_lt (some Q) _ hr hb').not_ge hi.le

private theorem chamberPair_of_sort (hR : C.HasMatrixRootData T R M.incl P)
    (hl : IsLevelParameter P lam) (x : B.WeylRepresentative)
    (hx : ∀ w i, lam (w,M.model.weylPerm x.classOf w i) = lam (w,blockReversal P w i))
    (hi : ∀ e : C.MatrixEntry, C.IsPositiveEntry P e →
      M.model.weylPerm x.classOf e.1 e.2.2 < M.model.weylPerm x.classOf e.1 e.2.1 →
      lam (e.1,blockReversal P e.1 e.2.1) < lam (e.1,blockReversal P e.1 e.2.2))
    (d : B.UnramifiedCharacter) (hd : ∀ w i, M.lambda T d (w,i) = lam (w,blockReversal P w i)) :
    M.ChamberPair P R d (x.translate d) := by
  have ha : M.lambda T (x.translate d) = lam := by
    funext z
    obtain ⟨w,i⟩ := z
    rw [M.lambda_translate R, hd, ← hx]
    simp
  refine ⟨M.isAntidominant_of_level hR _ (ha.symm ▸ hl), by rw [ha]; exact hd,
    x, rfl, M.inConvergenceCone_of_strict hR _ _ ?_⟩
  intro e he h
  rw [hd, hd]
  exact hi e he h

theorem exists_chamberPair_of_dominant (hR : C.HasMatrixRootData T R M.incl P)
    (hp : M.HasBlockPermutations P) (d : B.UnramifiedCharacter) (hd : R.IsDominant d) :
    ∃ a, M.ChamberPair P R d a := by
  let f : C.unitary.W × Fin n → ℝ := fun z => M.lambda T d (z.1,blockReversal P z.1 z.2)
  have hl : IsLevelParameter P f := by
    constructor
    · intro w i
      simp only [f, blockReversal_bar, Fin.rev_rev]
      exact M.lambda_indexConj T d (w,blockReversal P w i)
    · intro w i j hij hb
      rcases hij.eq_or_lt with rfl | h
      · exact le_rfl
      exact M.lambda_le_of_dominant hR d hd (w,blockReversal P w j,blockReversal P w i)
        ((C.isPositiveEntry_iff_blockLabel P _).mpr ⟨blockReversal_lt P w h hb,
          by simp only [blockLabel_reversal, hb]⟩)
  obtain ⟨x,hx,hi⟩ := M.exists_sort hp hl
  exact ⟨_, M.chamberPair_of_sort hR hl x hx hi d (by simp only [f, blockReversal_apply_apply,
    implies_true])⟩

theorem exists_chamberPair_of_antidominant (hR : C.HasMatrixRootData T R M.incl P)
    (hp : M.HasBlockPermutations P) (a : B.UnramifiedCharacter) (ha : R.IsAntidominant a) :
    ∃ d, M.ChamberPair P R d a := by
  have hl := M.isLevelParameter_lambda T R hR a ha
  obtain ⟨x,hx,hi⟩ := M.exists_sort hp hl
  let y : B.WeylRepresentative := ⟨x.element⁻¹, B.level.subgroup.inv_mem x.mem_level⟩
  have hy : y.classOf = x.classOf⁻¹ := QuotientGroup.mk_inv _ x.element
  have hd (w i) : M.lambda T (y.translate a) (w,i) = M.lambda T a (w,blockReversal P w i) := by
    rw [M.lambda_translate R, hy, M.weylPerm_inv, inv_inv]
    exact hx w i
  have he : x.translate (y.translate a) = a := by
    apply BorelData.UnramifiedCharacter.ext'
    ext t
    change (a.toMonoidHom (torusAction B.borel.M y.classOf⁻¹ (torusAction B.borel.M x.classOf⁻¹ t)) : ℂ) = _
    rw [hy, inv_inv, map_inv, MulAut.apply_inv_self]
  have h := M.chamberPair_of_sort hR hl x hx hi _ hd
  rw [he] at h
  exact ⟨_,h⟩

end MatrixChart

variable (C)

theorem hasBlockPermutations_full (h2 : IsUnit (2 : S)) :
    (C.fullMatrixChart h2).HasBlockPermutations none := fun _ hσ _ =>
  ⟨_, C.weylPerm_permRepresentative h2 hσ⟩

theorem hasBlockPermutations_levi (h2 : IsUnit (2 : S)) (Q : StandardLeviShape C.unitary) :
    (C.leviMatrixChart h2 Q).HasBlockPermutations (some Q) := fun _ hσ hb =>
  ⟨_, C.weylPerm_leviPermRepresentative h2 Q hσ (fun w i => Fin.ext (hb w i))⟩

end Langlands.BaseChange.Unitary.SimilitudeModel
