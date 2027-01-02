import Langlands.Covering.KazhdanPatterson.KPRankTwoExceptionalParameters
import Langlands.Covering.KazhdanPatterson.KPRankTwoLinearSequence
import Langlands.Representation.Classification.SegmentHeadDecreasingSocle
import Langlands.GaloisCohomology.Local.Arithmetic.Powers

/-! # Finiteness of exceptional rank-two targets at a fixed scalar character -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Langlands.KazhdanPatterson
open Classification
open scoped Classical
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

/-- A character of the multiplicative group of a nonarchimedean local field
of characteristic zero has only finitely many character roots of given
positive order, even without any continuity hypothesis. -/
theorem finite_kpCharacterRoots (ω : Fˣ →* ℂˣ) (n : ℕ) [NeZero n] :
    {η : Fˣ →* ℂˣ | ω = η ^ n}.Finite := by
  let Q := Fˣ ⧸ (powMonoidHom n : Fˣ →* Fˣ).range
  have : Finite Q := GaloisCohomology.Local.finite_quotient_range_powMonoidHom
    (K := F) (n := n) (Nat.cast_ne_zero.mpr (NeZero.ne n))
  let A := {η : Fˣ →* ℂˣ | ω = η ^ n}
  rcases A.eq_empty_or_nonempty with h|⟨η₀,h₀⟩
  · change A.Finite
    rw [h]
    exact Set.finite_empty
  have pow (η : A) (x : Fˣ) : η.val x ^ n = ω x := by
    rw [show ω = η.val ^ n from η.property,MonoidHom.pow_apply]
  let a : A → Q → rootsOfUnity n ℂ := fun η q =>
    ⟨η.val q.out / η₀ q.out,show (η.val q.out / η₀ q.out) ^ n = 1 by
      rw [div_pow,pow η,show η₀ q.out ^ n = ω q.out from pow ⟨η₀,h₀⟩ _,div_self']⟩
  suffices Function.Injective a from Set.finite_coe_iff.mp (Finite.of_injective a this)
  intro η ξ h
  apply Subtype.ext
  ext x : 1
  let q : Q := x
  have he : η.val q.out / η₀ q.out = ξ.val q.out / η₀ q.out :=
    congrArg Subtype.val (congrFun h q)
  rw [div_eq_mul_inv,div_eq_mul_inv] at he
  have he' := mul_right_cancel he
  have ht : q.out / x ∈ (powMonoidHom n : Fˣ →* Fˣ).range := QuotientGroup.eq_iff_div_mem.mp q.out_eq
  obtain ⟨t,ht⟩ := ht
  have htx : q.out = t ^ n * x := (eq_div_iff_mul_eq'.mp ht).symm
  rw [htx,map_mul,map_mul,map_pow,map_pow,pow η,pow ξ] at he'
  exact mul_left_cancel he'

/-- The two orders of a pair differing by the absolute value, with
product fixed by the scalar character. -/
def kpRankTwoAdjacentParameters (ω : Fˣ →* ℂˣ) : Set (Fin 2 → Fˣ →* ℂˣ) :=
  {χ | ∃ η, ω = η ^ 2 ∧ IsRankTwoExceptionalPair χ η}

theorem finite_kpRankTwoAdjacentParameters (ω : Fˣ →* ℂˣ) : (kpRankTwoAdjacentParameters ω).Finite := by
  let h := rankTwoHalfNorm F
  let f := fun η : Fˣ →* ℂˣ => ![η * h, η / h]
  let g := fun η : Fˣ →* ℂˣ => ![η / h, η * h]
  have hf := finite_kpCharacterRoots ω 2
  refine ((hf.image f).union (hf.image g)).subset ?_
  rintro χ ⟨η,hη,hp⟩
  rcases hp with ⟨h₀,h₁⟩|⟨h₁,h₀⟩
  · exact Or.inl ⟨η,hη,by funext i; fin_cases i; exact h₀.symm; exact h₁.symm⟩
  exact Or.inr ⟨η,hη,by funext i; fin_cases i; exact h₀.symm; exact h₁.symm⟩

private theorem adjacent_socle {ω : Fˣ →* ℂˣ} {χ : Fin 2 → Fˣ →* ℂˣ}
    (hχ : χ ∈ kpRankTwoAdjacentParameters ω) (ho : ∀ i, IsOpen ((χ i).ker : Set Fˣ)) :
    ∃ X : SmoothRep.{0,0,0} ℂ (GeneralLinear 2 F), IsIrreducibleSocle (rankTwoLinearPrincipal χ) X.representation := by
  obtain ⟨η,_,hp⟩ := hχ
  have h : η * rankTwoHalfNorm F = η / rankTwoHalfNorm F * kpAbsoluteValueCharacter F := by
    have aux {A : Type} [CommGroup A] (a b : A) : a * b = a / b * b ^ 2 := by
      rw [sq,← _root_.mul_assoc,div_mul_cancel]
    rw [← rankTwoHalfNorm_sq]
    exact aux η _
  rcases hp with ⟨h₀,h₁⟩|⟨h₁,h₀⟩
  · obtain ⟨X,_,hx⟩ := exists_rankTwoSpecialPair χ ho (by rw [h₀,h₁,h])
    exact ⟨X,hx.1.1⟩
  obtain ⟨_,Z,hz⟩ := exists_rankTwoSpecialPair (χ ∘ Fin.rev) (fun i => ho _) (by
    change χ 1 = χ 0 * _
    rw [h₁,h₀,h])
  have he : (χ ∘ Fin.rev) ∘ Fin.rev = χ := by funext i; fin_cases i <;> rfl
  exact ⟨Z,he ▸ hz.1.2.1⟩

/-- Any pairwise inequivalent family of irreducible exceptional targets
with common scalar action is finite. This includes both socles. -/
theorem finite_of_rankTwoExceptionalTargets {I : Type} {W : I → Type}
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)] (ω : Fˣ →* ℂˣ)
    (π : ∀ i, Representation ℂ (GeneralLinear 2 F) (W i)) (hi : ∀ i, (π i).IsIrreducible)
    (hc : ∀ i, HasScalarCharacter (π i) GeneralLinear.scalar ω)
    (he : ∀ i, IsRankTwoExceptionalTarget (π i))
    (hd : ∀ i j, Nonempty ((π i).Equiv (π j)) → i = j) : Finite I := by
  have params (i : I) : ∃ χ ∈ kpRankTwoAdjacentParameters ω,
      (∀ k, IsOpen ((χ k).ker : Set Fˣ)) ∧
      ∃ f : (π i).IntertwiningMap (rankTwoLinearPrincipal χ), Function.Injective f := by
    obtain ⟨χ,ho,hχ,f,hf⟩ := he i
    obtain ⟨η,_,hp⟩ := exists_rankTwoExceptionalPair ho hχ
    exact ⟨χ,⟨η,(rankTwo_scalar_of_embedding (hi i) (hc i) f hf).trans hp.product,hp⟩,ho,f,hf⟩
  choose χ hχ ho hf using params
  have := (finite_kpRankTwoAdjacentParameters ω).to_subtype
  refine Finite.of_injective (fun i => (⟨χ i,hχ i⟩ : kpRankTwoAdjacentParameters ω)) ?_
  intro i j h
  have heq : χ j = χ i := congrArg Subtype.val h.symm
  obtain ⟨X,hX⟩ := adjacent_socle (hχ i) (ho i)
  obtain ⟨f,hf'⟩ := hf i
  obtain ⟨g,hg⟩ := (show ∃ g : (π j).IntertwiningMap (rankTwoLinearPrincipal (χ i)), Function.Injective g by
    rw [← heq]; exact hf j)
  obtain ⟨u⟩ := hX.nonempty_equiv_of_subrepresentation (hi i) f hf'
  obtain ⟨v⟩ := hX.nonempty_equiv_of_subrepresentation (hi j) g hg
  exact hd i j ⟨u.trans v.symm⟩

end Langlands.KazhdanPatterson
