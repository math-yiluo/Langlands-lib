import Langlands.Ngo.Nonstandard.PointedSupport
import Langlands.Geometry.Perverse.FiniteLengthProof
import Langlands.Geometry.Perverse.MiddleAmplitudeProof

/-! # The finite family of supports meeting the open -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.Obj

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support

attribute [local instance 30000] adicDerived

variable {ℓ : ℕ} [Fact ℓ.Prime] {X U : Scheme.{u}}

private theorem support_iso {T B : Heart ℓ X} (e : T ≅ B) :
    closedSupport ℓ T.obj = closedSupport ℓ B.obj := by
  unfold closedSupport
  congr 1
  ext x
  unfold nonzeroLocus
  simp only [Set.mem_ofPred_eq]
  apply exists_congr
  intro n
  let f := (stalk ℓ X x n).mapIso ((heart ℓ X).ι.mapIso e)
  exact not_congr ⟨fun h => h.of_iso f.symm, fun h => h.of_iso f⟩

section Length
variable {E : Type*} [Category* E] [Abelian E]

private def Factor (T B : E) : Prop :=
  Simple T ∧ ∃ (A : E) (i : A ⟶ B) (p : A ⟶ T), Mono i ∧ Epi p

private theorem nonzero_of_factor {T B : E} (h : Factor T B) : ¬ IsZero B := by
  obtain ⟨_, A, i, p, _, _⟩ := h
  intro hB
  have hA := IsZero.of_mono_eq_zero i (hB.eq_zero_of_tgt _)
  exact Simple.not_isZero T (IsZero.of_epi_eq_zero p (hA.eq_zero_of_src _))

/-- Intersect the presenting subobject with the first term. A nonzero map
from the intersection covers the simple quotient. Otherwise the quotient
factors through a subobject of the last term. -/
private theorem supportFactor_of_shortExact
    {S : ShortComplex E} (hs : S.ShortExact)
    {T : E} (hT : Factor T S.X₂) :
    Factor T S.X₁ ∨ Factor T S.X₃ := by
  obtain ⟨ht, A, i, p, hi, hp⟩ := hT
  let g := i ≫ S.g
  by_cases hz : kernel.ι g ≫ p = 0
  · let q := cokernel.desc (kernel.ι g) p hz
    have hq : cokernel.π (kernel.ι g) ≫ q = p := cokernel.π_desc _ _ _
    exact Or.inr ⟨ht, Abelian.coimage g, Abelian.factorThruCoimage g, q,
      inferInstance, epi_of_epi_fac hq⟩
  · have := hs.mono_f
    have hk : (kernel.ι g ≫ i) ≫ S.g = 0 := by rw [Category.assoc]; exact kernel.condition g
    exact Or.inl ⟨ht, kernel g, hs.exact.lift _ hk, kernel.ι g ≫ p,
      mono_of_mono_fac (hs.exact.lift_f _ hk), epi_of_nonzero_to_simple hz⟩

/-- An isomorphism invariant of simple subquotients of an object of finite
length takes finitely many values. No splitting of the simple factors is required. -/
private theorem finite_factor_values {α : Type*} (val : E → α)
    (iso : ∀ {T B : E}, (T ≅ B) → val T = val B) (len : LengthInduction E) (B : E) :
    {Z : α | ∃ T, Factor T B ∧ val T = Z}.Finite := by
  let P (K : E) :=
    {Z : α | ∃ T, Factor T K ∧ val T = Z}
  refine len (fun K => (P K).Finite) ?_ ?_ ?_ ?_ B
  · intro K hK
    apply Set.finite_empty.subset
    rintro _ ⟨T, ht, _⟩
    exact (nonzero_of_factor ht hK).elim
  · intro K hK
    apply (Set.finite_singleton (val K)).subset
    rintro _ ⟨T, ⟨ht, A, i, p, hi, hp⟩, rfl⟩
    have hn : ¬ IsZero A := fun ha =>
      Simple.not_isZero T (IsZero.of_epi_eq_zero p (ha.eq_zero_of_src _))
    have : IsIso i := isIso_of_mono_of_nonzero fun h => hn (IsZero.of_mono_eq_zero _ h)
    have : Simple A := Simple.of_iso (asIso i)
    have : IsIso p := isIso_of_epi_of_nonzero fun h =>
      Simple.not_isZero T (IsZero.of_epi_eq_zero _ h)
    exact iso ((asIso p).symm ≪≫ asIso i)
  · intro K L e hK
    apply hK.subset
    rintro _ ⟨T, ⟨ht, A, i, p, hi, hp⟩, rfl⟩
    exact ⟨T, ⟨ht, A, i ≫ e.inv, p, inferInstance, hp⟩, rfl⟩
  · intro S hs h₁ h₃
    apply (h₁.union h₃).subset
    rintro _ ⟨T, ht, rfl⟩
    rcases supportFactor_of_shortExact hs ht with ha | ha
    · exact Or.inl ⟨T, ha, rfl⟩
    · exact Or.inr ⟨T, ha, rfl⟩

end Length

variable [TopologicalSpace.NoetherianSpace X]

/-- Supports occurring in some perverse degree and meeting the chosen open.
The order is inclusion in the ambient base. -/
def meetingSupports (h : HasMiddleCut ℓ X 0) (C : Db ℓ X) (j : U ⟶ X) : Set (Set X) :=
  {Z | (supportOccurrences ℓ h C Z).Nonempty ∧ (Z ∩ Set.range j.base).Nonempty}

variable {K : Type u} [Field K] (hK : IsFiniteOrGeometric K) (hne : ringChar K ≠ ℓ)
    (a : X ⟶ Spec (.of K)) [LocallyOfFiniteType a] [QuasiCompact a]
    {h : HasMiddleCut ℓ X 0} {C : Db ℓ X} {j : U ⟶ X}

include hK hne a in
/-- Bounded amplitude gives a finite interval of degrees. Apply length
induction separately in each of these degrees. -/
theorem finite_meetingSupports (h : HasMiddleCut ℓ X 0) (C : Db ℓ X) (j : U ⟶ X) :
    (meetingSupports h C j).Finite := by
  obtain ⟨_, _, hb, hv, _⟩ := middleAmplitude K hK ℓ hne X a
  obtain ⟨⟨l, ⟨hl⟩⟩, ⟨u, ⟨hu⟩⟩⟩ := hb C
  let P (n : ℤ) := (perverseCohomology ℓ X h n).obj C
  let : Abelian (Heart ℓ X) := (middleTStructure ℓ X h).abelianHeartFullSubcategory
  have len := finiteLength K hK ℓ hne X a
  have hfin (n : ℤ) : {Z : Set X | ∃ T, IsSupportFactor ℓ T (P n) ∧
      closedSupport ℓ T.obj = Z}.Finite :=
    finite_factor_values (fun T : Heart ℓ X => closedSupport ℓ T.obj) (fun e => support_iso e) len (P n)
  refine ((Set.finite_Icc l u).biUnion (fun n _ => hfin n)).subset ?_
  rintro Z ⟨⟨n, T, ht, rfl⟩, _⟩
  have hn := nonzero_of_factor ht
  have h₁ : l ≤ n := le_of_not_gt fun hlt => hn ((hv C l).2.mp hl n hlt)
  have h₂ : n ≤ u := le_of_not_gt fun hlt => hn ((hv C u).1.mp hu n hlt)
  exact Set.mem_biUnion ⟨h₁, h₂⟩ ⟨T, ht, rfl⟩

include hK hne a in
/-- Every member is an irreducible closed subset whose generic point lies
in the open. -/
theorem meetingSupports_generic [IsOpenImmersion j] (Z : meetingSupports h C j) :
    IsClosed Z.val ∧ IsIrreducible Z.val ∧
      ∃ x ∈ Set.range j.base, IsGenericPoint x Z.val := by
  obtain ⟨⟨n, T, ht, he⟩, meets⟩ := Z.property
  have hc : IsClosed Z.val := he ▸ (show IsClosed (closedSupport ℓ T.obj) from isClosed_closure)
  have hi : IsIrreducible Z.val := he ▸ (simpleSupport K hK ℓ hne X a T).2 ht.1
  have hx := hi.isGenericPoint_genericPoint hc
  exact ⟨hc, hi, hi.genericPoint, (hx.mem_open_set_iff j.isOpenEmbedding.isOpen_range).mpr meets, hx⟩

end Langlands.Ngo.Nonstandard
