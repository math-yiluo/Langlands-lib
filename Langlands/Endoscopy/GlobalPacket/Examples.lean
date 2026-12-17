import Langlands.Endoscopy.GlobalPacket.Convention
import Langlands.Automorphic.ConstantUnitaryForm
import Langlands.Automorphic.ConstantRealizationProperties
import Langlands.Automorphic.CuspidalInvariantPairingCriterion

/-! # Discrete sums from the constant automorphic line -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.GlobalPacket.Examples
open Langlands.Global Langlands.Automorphic Langlands.Automorphic.ConstantFunctions
open Packet Parameter.GlobalGL

universe u
variable {E : Type u} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
  (c : E ≃+* E)

section
variable {n : ℕ}
local instance : AddCommGroup (RationalInvariantFunctions E n) := Submodule.addCommGroup _
local instance : AddCommGroup (ContinuousRationalFunctions E n) := Submodule.addCommGroup _
local instance : AddCommGroup (FiniteSmoothRationalFunctions E n) := Submodule.addCommGroup _
local instance : AddCommGroup (AutomorphicForms E n) := Submodule.addCommGroup _
local instance : AddCommGroup (StableAutomorphicFunctions E n) := Submodule.addCommGroup _
local instance (T : OperatorRealization E n) : AddCommGroup T.Space := Submodule.addCommGroup _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
theorem constant_dual : (rankOneCuspidalClass E).IsContragredientOf
    ((rankOneCuspidalClass E).arithmeticComap c) := by
  apply (CuspidalOperatorRealization.isoClass_isContragredientOf_iff
    (rankOneCuspidal E) ((rankOneCuspidal E).arithmeticComap c)).mpr
  let S := realization E 1
  let a := S.arithmeticComapEquiv c
  let b := scalarEquiv E 1
  let B : (S.arithmeticComap c).Space →ₗ[ℂ] S.Space →ₗ[ℂ] ℂ :=
    ((b.symm.toLinearMap).comp a.symm.toLinearMap).smulRight b.symm.toLinearMap
  have hf (d : FiniteAdelicGL E 1) (x : S.Space) : S.finiteRepresentation d x = x := by
    obtain ⟨z,rfl⟩ := b.surjective x
    exact finiteRepresentation_scalarEquiv E 1 d z
  have hk (k : standardInfiniteCompact E 1) (x : S.Space) : S.compactRepresentation k x = x := by
    obtain ⟨z,rfl⟩ := b.surjective x
    exact compactRepresentation_scalarEquiv E 1 k z
  apply CuspidalOperatorRealization.isContragredientOf_of_nonzero_invariant
    (T := rankOneCuspidal E) (S := (rankOneCuspidal E).arithmeticComap c) (B := B)
  · change (S.arithmeticComap c).IsInvariantPairing S B
    refine ⟨?_,?_,?_⟩
    · intro d y x
      exact congrArg₂ (fun v w => b.symm v * b.symm w)
        ((S.arithmeticComapEquiv_symm_finite c d y).trans (hf _ _)) (hf d x)
    · intro k y x
      exact congrArg₂ (fun v w => b.symm v * b.symm w)
        ((S.arithmeticComapEquiv_symm_compact c k y).trans (hk _ _)) (hk k x)
    · intro X y x
      have hy : (S.arithmeticComap c).lieAction X y = 0 := by
        apply a.symm.injective
        refine Eq.trans ?_ a.symm.toLinearMap.map_zero.symm
        let z := ArchimedeanGL.envelopingGenerator E 1 (ArchimedeanGL.complexify E 1 X)
        refine (S.arithmeticComapEquiv_symm_differential c z y).trans ?_
        dsimp [z]
        rw [ArchimedeanLieTransport.envelopingEquiv_generator]
        exact realGenerator_eq_zero _ _ _ _
      rw [hy, show S.lieAction X x = 0 from realGenerator_eq_zero _ _ _ _, map_zero,
        LinearMap.zero_apply, map_zero, add_zero]
  · intro h
    have hh := DFunLike.congr_fun (DFunLike.congr_fun h (a (b 1))) (b 1)
    change b.symm (a.symm (a (b 1))) * b.symm (b 1) = 0 at hh
    simp at hh

end

def oneClass : FixedClass c 1 :=
  ⟨rankOneCuspidalClass E, realization_isoClass_isUnitarizable E 1, constant_dual c⟩

def oneBlock (n : ℕ+) : Block (FixedClass c) := ⟨1,oneClass c,n⟩

/-- The sum `1[1] ⊞ 1[3]`. -/
def four : Blocks c := ⟨{oneBlock c 1, oneBlock c 3}, by simp⟩

theorem degree_four : degree (four c).sum = 4 := by
  have h : oneBlock c 1 ≠ oneBlock c 3 := fun he => (by decide : (1 : ℕ+) ≠ 3)
    (congrArg Block.n he)
  change ∑ b ∈ ({oneBlock c 1, oneBlock c 3} : Finset _), b.degree = 4
  rw [Finset.sum_pair h]
  rfl

theorem four_even : (four c).family.det (z (four c).Index) = 0 := by
  rw [Blocks.det_z, degree_four]
  decide

def short : (four c).Index := ⟨oneBlock c 1, Finset.mem_insert_self ..⟩

def long : (four c).Index :=
  ⟨oneBlock c 3, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩

theorem indices : (Finset.univ : Finset (four c).Index) = {short c, long c} := by
  ext i
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have hi := i.property
  change i.val ∈ ({oneBlock c 1, oneBlock c 3} : Finset _) at hi
  exact (Finset.mem_insert.mp hi).imp (fun h => Subtype.ext h)
    (fun h => Subtype.ext (Finset.mem_singleton.mp h))

theorem distinct : short c ≠ long c :=
  fun he => (by decide : (1 : ℕ+) ≠ 3) (congrArg (fun i : (four c).Index => i.val.n) he)

theorem det_four (x : A (four c).Index) :
    (four c).family.det x = x (short c) + x (long c) := by
  change (∑ i : (four c).Index, x i * (i.val.degree : ZMod 2)) = _
  rw [indices, Finset.sum_pair (distinct c)]
  rw [show (short c).val.degree = 1 from rfl, show (long c).val.degree = 3 from rfl,
    Nat.cast_one, show ((3 : ℕ) : ZMod 2) = 1 by decide, mul_one, mul_one]

/-- For the split even orthogonal example specialize to `RingEquiv.refl E`. -/
theorem orbit_four : (four c).evenOrbitCount = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨0,fun y => ?_⟩
  obtain ⟨a,rfl⟩ := (LinearMap.range (four c).family.det).mkQ_surjective y
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine ⟨a • e (short c), ?_⟩
  rw [det_four]
  simp [e, (distinct c).symm]

theorem plus_central (x : (four c).family.plus) :
    (four c).family.centralRelations.mkQ x.val = 0 := by
  have he := (det_four c x.val).symm.trans x.property
  have heq : x.val (short c) = x.val (long c) :=
    add_right_cancel (he.trans (CharTwo.add_self_eq_zero (x.val (long c))).symm)
  have hx : x.val = x.val (short c) • z (four c).Index := by
    funext i
    have hi := Finset.mem_univ i
    rw [indices, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp [z, heq]
  rw [hx, map_smul, GoodFamily.central_zero, smul_zero]

theorem selected_four {V : Type*} {K : V → Type*} [∀ v, Fintype (K v)] {Irr : V → Type*}
    (D : ∀ v, Localization (four c) (K v))
    {P : ∀ v, PairedPacket (Irr v) (D v).family.Full} (π : Restricted P)
    {R : PairFactors (four c)} (h : R.Signs) : SelectedEven D π h (four_even c) := by
  rw [selectedEven_iff]
  intro x
  rw [test_iff D π h, plus_central, AddChar.map_zero_eq_one, AddChar.map_zero_eq_one]

theorem full_generated (x : (four c).family.Full) :
    x = 0 ∨ x = (four c).family.gen (short c) := by
  obtain ⟨y,rfl⟩ := (four c).family.centralRelations.mkQ_surjective x
  have h₂ : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h₂ ((four c).family.det y) with h | h
  · exact Or.inl (plus_central c ⟨y,h⟩)
  have he : (four c).family.det (e (short c)) = 1 := by
    simp [det_four, e, (distinct c).symm]
  have hz : (four c).family.det (y - e (short c)) = 0 := by rw [map_sub,h,he,sub_self]
  have hh := plus_central c ⟨y - e (short c),hz⟩
  exact Or.inr (sub_eq_zero.mp ((map_sub _ _ _).symm.trans hh))

theorem selected_full_four {V : Type*} {K : V → Type*} [∀ v, Fintype (K v)] {Irr : V → Type*}
    (D : ∀ v, Localization (four c) (K v))
    {P : ∀ v, PairedPacket (Irr v) (D v).family.Full} (π : Restricted P)
    {R : PairFactors (four c)} (h : R.Signs) :
    Selected D π h ↔ (∏ᶠ v, π.localChar v ((D v).full ((four c).family.gen (short c)))) =
      R.root (short c) (long c) := by
  have hgen : h.epsilon ((four c).family.gen (short c)) = R.root (short c) (long c) := by
    rw [h.epsilon_gen, indices, Finset.erase_insert (by simp [distinct]),
      Finset.prod_singleton, show min ((short c).val.n : ℕ) ((long c).val.n : ℕ) = 1 from rfl,
      pow_one]
  have heval : Localization.pairing D π ((four c).family.gen (short c)) =
      ∏ᶠ v, π.localChar v ((D v).full ((four c).family.gen (short c))) :=
    Localization.pairing_apply D π _
  rw [← hgen, ← heval]
  constructor
  · exact fun he => DFunLike.congr_fun (show Localization.pairing D π = h.epsilon from he) _
  · intro he
    unfold Selected
    ext x
    rcases full_generated c x with rfl | rfl
    · simp
    exact he

end Langlands.Endoscopy.GlobalPacket.Examples
