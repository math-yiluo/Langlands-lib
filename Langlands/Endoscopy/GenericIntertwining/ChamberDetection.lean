import Langlands.Endoscopy.GenericIntertwining.RootLeviCoordinates

/-! # Detecting chambers by finitely many nilradical weights -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.GenericIntertwining.ArthurNormalization
open ClassicalTits ClassicalWeight

variable {G : Type*} [Group G] {kind : Kind} {n : ℕ} {k : Type*} [Field k]
    {U : Frame kind n k G} {T M : Subgroup G} {L : Levi kind n}
    {ν : kˣ →* Multiplicative ℤ} {ϖ : kˣ} {α : Weight n}

/-- A central cocharacter preserves all the matrix grades of group elements. -/
def PreservesGrades (U : Frame kind n k G) (T : Subgroup G) (y : Lattice n) : Prop :=
  ∀ g ∈ T, ∀ i j, U.read g i j ≠ 0 → exponent kind y i = exponent kind y j

theorem preservesGrades_iff (hv : (ν ϖ).toAdd ≠ 0) {y : Lattice n} :
    PreservesGrades U T y ↔ CentralIn U T y := by
  constructor
  · intro h g hg s
    ext i j
    rw [torus, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases he : U.read g i j = 0
    · rw [he, zero_mul, mul_zero]
    rw [h g hg i j he, mul_comm]
  · intro h g hg i j hij
    have he := congrFun (congrFun (h g hg ϖ) i) j
    rw [torus, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm _ (U.read g i j)] at he
    have hpow : ϖ ^ exponent kind y i = ϖ ^ exponent kind y j := by
      apply Units.ext
      simp only [Units.val_zpow_eq_zpow_val]
      exact (mul_left_cancel₀ hij he).symm
    have hh := congrArg (fun u => (ν u).toAdd) hpow
    simp only [map_zpow, toAdd_zpow, smul_eq_mul] at hh
    exact mul_right_cancel₀ hv hh

private theorem exponent_combination (x y : Lattice n) (a b : ℤ) (i : Coord kind n) :
    exponent kind (a • x - b • y) i = a * exponent kind x i - b * exponent kind y i := by
  unfold exponent
  split_ifs <;> simp [mul_neg]
  ring

variable [TopologicalSpace G] {η : Type*} {std : η → Parabolic G}

/-- The central coordinate cuts out exactly the split central cocharacters
that remain central in the root Levi. -/
theorem SplitLevis.kernel (h : SplitLevis std M T U L) (ht : IsRootLevi std M T)
    (hv : (ν ϖ).toAdd ≠ 0) (hc : CentralCoordinate U L T α)
    {y : Lattice n} (hy : y ∈ L.splitCenter) : CentralIn U T y ↔ α y = 0 := by
  refine ⟨fun hz => ?_, hc.2 y hy⟩
  by_contra hn
  apply ht.2.1
  refine le_antisymm ?_ ht.1.1
  intro g hg
  apply h.joint g hg
  intro x hx
  suffices CentralIn U T x from this g hg
  apply (preservesGrades_iff hv).mp
  intro t ht i j hij
  let w (z : Bool) := if z then x else y
  have hw (z : Bool) : w z ∈ L.splitCenter := by cases z <;> simp [w, hx, hy]
  have he := (preservesGrades_iff hv).mpr (hc.combination hw false true) t ht i j hij
  have he' := (preservesGrades_iff hv).mpr hz t ht i j hij
  change exponent kind (α y • x - α x • y) i = exponent kind (α y • x - α x • y) j at he
  rw [exponent_combination, exponent_combination, he'] at he
  exact mul_left_cancel₀ hn (sub_left_inj.mp he)

omit [TopologicalSpace G] in
private theorem inLevi {P : Subgroup G} {β : Weight n} (hb : β ∈ nilradicalWeights U L P)
    (hz : ∀ y ∈ L.splitCenter, CentralIn U T y → β y = 0) : β ∈ leviWeights U L T (P ⊓ T) := by
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨hr, y, hy, hp, hpos⟩ := Finset.mem_filter.mp hr
  refine Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨hr, ⟨y, hy, ?_, hpos⟩, ?_⟩, rfl⟩
  · exact fun g hg => hp g hg.1
  · exact fun x hx hc => (restrict_eval r x hx).symm.trans (hz x hx hc)

theorem SplitLevis.active (h : SplitLevis std M T U L) (ht : IsRootLevi std M T)
    (hv : (ν ϖ).toAdd ≠ 0) (hu : U.Faithful) {P : Subgroup G} (hp : SignedChamber U L P) :
    (leviWeights U L T (P ⊓ T)).Nonempty := by
  obtain ⟨α, hc⟩ := h.coordinate ht
  have hz (y) (hy : y ∈ L.splitCenter) := (h.kernel ht hv hc hy).mp
  by_cases ha : α ∈ nilradicalWeights U L P
  · exact ⟨α, inLevi ha hz⟩
  obtain ⟨hn, ha'⟩ := Finset.mem_erase.mp hc.1
  obtain ⟨r, hr, he⟩ := Finset.mem_image.mp ha'
  have he' := (hp.complement hu hn ⟨r, Finset.mem_union_left _ hr, he⟩).mp ha
  exact ⟨-α, inLevi he' (fun y hy h' => by rw [Pi.neg_apply, hz y hy h', neg_zero])⟩

local notation "S" => parabolicsWithLevi std M

theorem WeightPartition.finite_of_splitLevis (p : WeightPartition std M U L)
    (c : ChamberDistance S (chamberDistance std M)) (hv : (ν ϖ).toAdd ≠ 0) (hu : U.Faithful)
    (h : ∀ T, IsRootLevi std M T → SplitLevis std M T U L)
    (hc : ∀ Q ∈ S, SignedChamber U L Q.P) : Set.Finite S := by
  let B := (coroots kind n).image (restrict L)
  refine Set.Finite.of_injOn (f := fun Q : LeviParabolic M => nilradicalWeights U L Q.P)
    ?_ ?_ B.powerset.finite_toSet
  · intro Q _
    exact Finset.mem_powerset.mpr (Finset.image_mono (restrict L) (Finset.filter_subset _ _))
  · intro Q hQ R hR he
    apply c.eq_of_eq_zero Q hQ R hR
    have hem : separatingLevis std M Q R = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro T ht
      obtain ⟨β, hβ⟩ := (h T ht.1).active ht.1 hv hu (hc Q hQ)
      have hm := (p.mem_iff hQ hR (separatingLevis_finite c hQ hR) β).mpr ⟨T, ht, hβ⟩
      change nilradicalWeights U L Q.P = nilradicalWeights U L R.P at he
      rw [he, Finset.sdiff_self] at hm
      exact Finset.notMem_empty _ hm
    change (separatingLevis std M Q R).ncard = 0
    rw [hem, Set.ncard_empty]

end Langlands.Endoscopy.GenericIntertwining.ArthurNormalization
