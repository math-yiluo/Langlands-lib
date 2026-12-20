import Langlands.Endoscopy.Weighted.StableSplitting
import Langlands.Endoscopy.Weighted.PeelingProof

/-! # Endoscopic splitting on the full coset of a Levi parameter -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open CentralProjection EndoscopicLifts

variable {ι : Type*} [PartialOrder ι] [OrderBot ι] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {G : LeviSpaces ι E}
  {I T : Type*} [CommGroup T] {D : CorootSystem I T} {M : Set I}
  {X : StableRows G D M}

/-- The fixed centre `Y` of the original Levi and the chosen point in the
induced centre. The reference subgroups in `X` are the original fixed centres. -/
structure LeviCoset (X : StableRows G D M) where
  Y : Subgroup T
  s : T
  mem : s ∈ D.center M
  le : Y ≤ D.center M
  elliptic : Y.relIndex (D.center M) ≠ 0
  below : ∀ L, (X.face L).Z ≤ Y
  antitone : Antitone (fun L => (X.face L).Z)
  mono : ∀ {A L}, A ≤ L → (X.face A).roots.val ⊆ (X.face L).roots.val
  product : ∀ L A B, G.d L A B ≠ 0 → (X.face A).Z ⊔ (X.face B).Z = Y
  finite : ∀ L A B, G.d L A B ≠ 0 →
    (X.face L).Z.relIndex ((X.face A).Z ⊓ (X.face B).Z) ≠ 0

namespace LeviCoset
variable (C : LeviCoset X)

def parameters (L : ι) : LiftCoset T := ⟨C.s, (X.face L).Z, C.Y, C.below L⟩

def rep (L : ι) (q : (C.parameters L).Lift) : T := C.s * q.property.choose.val

theorem rep_mem (L : ι) (q : (C.parameters L).Lift) : C.rep L q ∈ D.center M :=
  (D.center M).mul_mem C.mem (C.le q.property.choose.property)

/-- The induced subsystem in the ambient Levi. -/
def node (L : ι) (q : (C.parameters L).Lift) : Node M :=
  ⟨{i | i ∈ (X.face L).roots.val ∧ D.eval i (C.rep L q) = 1},
   fun i hi => ⟨(X.face L).roots.property hi, (C.rep_mem L q).2 i hi⟩⟩

def lifts (L : ι) : EndoscopicLifts T where
  toLiftCoset := C.parameters L
  G := (X.face L).Z
  M := C.Y
  G_le_M := C.below L
  fixedG_le := le_rfl
  fixedM_le := le_rfl
  M' := D.center M
  levi_elliptic := C.elliptic
  induced q := D.center (C.node L q).val

theorem full (L : ι) : (C.lifts L).Full :=
  ⟨rfl, rfl, fun _ _ h => ⟨((X.face L).le h).1, fun i hi => ((X.face L).le h).2 i hi.1⟩⟩

instance finiteLifts [Finite I] (L : ι) : Finite (C.lifts L).inducedElliptic := by
  let Z := (X.face L).Z
  let p := QuotientGroup.mk' Z
  let U := {R : Node M // Z.relIndex (D.center R.val) ≠ 0}
  let V (R : U) : Set (T ⧸ Z) := ↑((D.center R.val.val).map p)
  have hv (R : U) : (V R).Finite := by
    have h : Nat.card ((D.center R.val.val).map p) ≠ 0 := by
      rw [← Subgroup.relIndex_ker, show p.ker = Z from QuotientGroup.ker_mk' _]
      exact R.property
    exact Nat.finite_of_card_ne_zero h
  let W := ⋃ R : U, V R
  have hw (q : (C.lifts L).inducedElliptic) : q.val.val ∈ W := by
    refine Set.mem_iUnion.mpr ⟨⟨C.node L q.val, q.property⟩, ?_⟩
    exact ⟨C.rep L q.val, ⟨(C.rep_mem L q.val).1, fun _ hi => hi.2⟩, q.val.property.choose_spec⟩
  let := (Set.finite_iUnion hv).to_subtype
  exact Finite.of_injective (fun q => (⟨q.val.val, hw q⟩ : W))
    (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun x : W => x.val) h)))

instance fintypeLifts [Finite I] (L : ι) : Fintype (C.lifts L).inducedElliptic := Fintype.ofFinite _

variable {L A B : ι}

theorem projects (ha : A ≤ L) : (C.parameters L).Projects (C.parameters A) :=
  ⟨rfl, rfl, C.antitone ha⟩

theorem cut_node (ha : A ≤ L) (q : (C.parameters L).Lift) :
    (X.face A).cut (C.node L q) = C.node A ((C.projects ha).project q) := by
  let a := (C.projects ha).project q
  have eq : QuotientGroup.mk (C.rep L q) = a.val :=
    (C.projects ha).project_mk q _ q.property.choose_spec
  have hz : (C.rep L q)⁻¹ * C.rep A a ∈ (X.face A).Z :=
    QuotientGroup.eq.mp (eq.trans a.property.choose_spec.symm)
  apply Subtype.ext
  ext i
  change ((i ∈ (X.face L).roots.val ∧ D.eval i (C.rep L q) = 1) ∧ i ∈ (X.face A).roots.val) ↔
    i ∈ (X.face A).roots.val ∧ D.eval i (C.rep A a) = 1
  by_cases hi : i ∈ (X.face A).roots.val
  · have h := ((X.face A).le hz).2 i hi
    rw [map_mul, map_inv, inv_mul_eq_one] at h
    simp [hi, C.mono ha hi, h]
  · simp [hi]

theorem restrict_le (ha : A ≤ L) (q : (C.parameters L).Lift) :
    (C.lifts L).induced q ≤ (C.lifts A).induced ((C.projects ha).project q) := by
  change D.center (C.node L q).val ≤ D.center (C.node A _).val
  rw [← C.cut_node ha q]
  exact (X.face A).center_le _

theorem present_node (ha : A ≤ L) (q : (C.parameters L).Lift) :
    (X.face A).Present (C.node L q) ↔
      centerIndex (C.lifts A).G ((C.lifts A).induced ((C.projects ha).project q)) ≠ 0 := by
  unfold LeviFace.Present LeviFace.Zcut
  rw [C.cut_node ha q]
  rfl

/-- The rows needed for the stable calculation include all starting lifts. -/
def Admitted : Prop := ∀ L (q : (C.lifts L).inducedElliptic), X.admits L (C.node L q.val)

theorem splitPair (hc : C.Admitted) (hd : G.d L A B ≠ 0) :
    (C.lifts L).SplitPair (C.lifts A) (C.lifts B) := by
  obtain ⟨ha,hb,-⟩ := (G.d_ne_zero_iff L A B).mp hd
  refine ⟨C.full L, C.full A, C.full B, C.projects ha, C.projects hb, rfl, rfl,
    C.product L A B hd, C.finite L A B hd, C.restrict_le ha, C.restrict_le hb, ?_⟩
  intro a b
  obtain ⟨⟨q, ea, eb⟩⟩ := LiftCoset.fibre_nonempty (C.projects ha) (C.projects hb)
    (C.product L A B hd) a.val b.val
  have h₁ : (X.face A).Present (C.node L q) := by rw [C.present_node ha q, ea]; exact a.property
  have h₂ : (X.face B).Present (C.node L q) := by rw [C.present_node hb q, eb]; exact b.property
  have hq : (X.face L).Z.relIndex (D.center (C.node L q).val) ≠ 0 := by
    apply Subgroup.relIndex_ne_zero_trans (C.finite L A B hd)
    apply Subgroup.relIndex_inf_ne_zero
    · exact mt (Subgroup.relIndex_eq_zero_of_le_right ((X.face A).center_le _)) h₁
    · exact mt (Subgroup.relIndex_eq_zero_of_le_right ((X.face B).center_le _)) h₂
  have hi := (X.complementary L _ (hc L ⟨q,hq⟩) A B hd h₁ h₂).product
  unfold LeviFace.Zcut at hi
  rw [C.cut_node ha q, C.cut_node hb q, ea, eb] at hi
  exact hi

theorem stableTerm_node [Finite I] (hc : C.Admitted) (hd : G.d L A B ≠ 0)
    (f g : Node M → ℂ) (q : (C.lifts L).inducedElliptic) :
    (X.face A).stableTerm (X.face B) f g (C.node L q.val) =
      (C.splitPair hc hd).term (fun a => f (C.node A a.val)) (fun b => g (C.node B b.val)) q := by
  obtain ⟨ha, hb, -⟩ := (G.d_ne_zero_iff L A B).mp hd
  let P := C.splitPair hc hd
  by_cases hv : (X.face A).Present (C.node L q.val) ∧ (X.face B).Present (C.node L q.val)
  · let a : (C.lifts A).inducedElliptic :=
      ⟨(C.projects ha).project q.val, (C.present_node ha q.val).mp hv.1⟩
    let b : (C.lifts B).inducedElliptic :=
      ⟨(C.projects hb).project q.val, (C.present_node hb q.val).mp hv.2⟩
    rw [P.term_eq _ _ q a b ⟨rfl,rfl⟩]
    simp only [LeviFace.stableTerm, LeviFace.value, ite_eq_left hv.1, ite_eq_left hv.2,
      LeviFace.Zcut, C.cut_node ha q.val, C.cut_node hb q.val, SplitPair.correction,
      Rat.cast_inv, Rat.cast_natCast]
    rfl
  · have he : ∀ a b, ¬ P.Matches q.val a b := by
      intro a b hab
      have ea : (C.projects ha).project q.val = a.val := hab.1
      have eb : (C.projects hb).project q.val = b.val := hab.2
      apply hv
      rw [C.present_node ha q.val, C.present_node hb q.val, ea, eb]
      exact ⟨a.property, b.property⟩
    rw [P.term_zero _ _ q he]
    rcases not_and_or.mp hv with hn | hn <;> simp [LeviFace.stableTerm, LeviFace.value, hn]

variable [Finite I] {Place : Type*}

/-- Expand the stable values of the induced subsystems over the elliptic coset. -/
def endoscopic (J : Set Place → Node M → ℂ) (V : Set Place) (L : ι) : ℂ :=
  (C.lifts L).expand (fun q => (D.tower (D.finiteLifts M)).stable (J V) (C.node L q.val))

/-- Endoscopic splitting with the original determinant, deduced from ordinary
splitting on the admitted nodes of the induced coroot system. -/
theorem splitsOn [Fintype ι] (hc : C.Admitted) (P : PlacePartition Place)
    (J : Set Place → Node M → ℂ) (ho : X.Ordinary P J) :
    SplitsOn P G.d (C.endoscopic J) := by
  let S := fun V => (D.tower (D.finiteLifts M)).stable (J V)
  intro L
  let t := fun A B (q : (C.lifts L).inducedElliptic) =>
    (X.face A).stableTerm (X.face B) (S P.keep) (S P.remove) (C.node L q.val)
  calc
    _ = (C.lifts L).expand (fun q => ∑ A, ∑ B, (G.d L A B : ℂ) * t A B q) := by
      apply congrArg (C.lifts L).expand
      exact funext fun q => X.stable P J ho _ _ (hc L q)
    _ = _ := by
      rw [EndoscopicLifts.expand_sum]
      refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
      by_cases hd : G.d L A B = 0
      · simp [hd]
      rw [mul_assoc]
      apply congrArg ((G.d L A B : ℂ) * ·)
      have e : t A B = (C.splitPair hc hd).term (fun a => S P.keep (C.node A a.val))
          (fun b => S P.remove (C.node B b.val)) :=
        funext (C.stableTerm_node hc hd _ _)
      rw [e, SplitPair.factor]
      rfl

/-- Removal of the second block for the standard comparison. -/
theorem peel [Fintype ι] (hc : C.Admitted) (P : PlacePartition Place)
    (J : Set Place → Node M → ℂ) (ho : X.Ordinary P J)
    (K : Set Place → ι → ℂ) (hk : SplitsOn P G.d K)
    (hw : ∀ L, K P.whole L = C.endoscopic J P.whole L)
    (hr : ∀ L, K P.remove L = C.endoscopic J P.remove L)
    (hn : K P.remove ⊥ ≠ 0) : ∀ L, K P.keep L = C.endoscopic J P.keep L := by
  have h := peeling P G.d G.d (fun _ => 1) K (C.endoscopic J)
    G.d_triangular G.d_triangular (by simp) hk (C.splitsOn hc P J ho)
    (by simpa using hw) (by simpa using hr) hn
  simpa using h

end LeviCoset
end Langlands.Endoscopy.Weighted
