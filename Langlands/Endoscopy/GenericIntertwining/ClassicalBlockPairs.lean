import Langlands.Endoscopy.GenericIntertwining.ClassicalWeightData
import Langlands.Endoscopy.Classical.ReflectionSpectral

/-! # The weight-space pairs of a classical parameter

For a classical group read through a Tits frame with Levi datum `M̂`, the frame weight data of
`ClassicalWeightData` take an arbitrary family `pair` of Weil–Deligne pairs on the dual weights.
This module defines the predicates that pin `pair` to the parameter. The parameter is given by its
weight spaces `X χ` in the standard representation of the dual group, one for each restricted
standard weight `χ` (`standardWeights M̂`). The `β`-weight space of the dual Lie algebra, for
`β = χ - χ'`, is `X χ ⊗ (X χ')^∨` (`ClassicalReflection.mixedL`) when `χ' ≠ -χ`, and the signed
square of `X χ` when `χ' = -χ`. For unitary groups the pairs are taken over `W_F`. The mixed
weight space is then induced from `W_E`, and the pure one is the signed Asai representation.
All pairs are evaluated through `Parameter.artinFactorPair`, as in
`ClassicalReflection.Tower.ReflectionStatement`.

The lemmas show that two families of pinned pairs give the same rank-one factors
(`BlockPairs.leviFactor_eq`) and the same normalizing factors
(`BlockPairs.normalizingFactor_eq`), and likewise for unitary groups.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight
open _root_.Langlands.LocalFactor _root_.Langlands.LocalFactor.CommonClosure
open _root_.Langlands.LocalFactor.CommonClosureWeilDeligne
open _root_.Langlands.LocalFactor.NonabelianSystem.DeligneHenniart
open _root_.Langlands.Endoscopy.Parameter _root_.Langlands.Endoscopy.Parameter.LocalKind
open scoped Classical

universe u v g r w t

namespace ArthurNormalization

variable {k : Kind} {n : ℕ}

/-- The weights of the standard representation of the dual group, restricted to the split
centre of `M̂`: the restrictions of the signed coordinates `± e_i`, together with `0`. -/
def standardWeights (Mhat : Levi k n) : Finset (Weight n) :=
  insert 0 ((Finset.univ.image fun i : Fin n => restrict Mhat (axis i)) ∪
    (Finset.univ.image fun i : Fin n => restrict Mhat (-axis i)))

/-- The restrictions of the absolute coroots to the split centre of `M̂`. -/
def restrictedCoroots (Mhat : Levi k n) : Finset (Weight n) :=
  (coroots k n).image (restrict Mhat)

/-- The sign of the signed square in the dual Lie algebra: the symmetric square (`1`) when the
dual group is symplectic (`G = SO_{2n+1}`, kind `odd`), and the exterior square (`-1`) when it is
orthogonal. -/
def squareSign : Kind → ℂ
  | .odd => 1
  | _ => -1

/-- The pairs of a parameter of `Sp_{2n}`, `SO_{2n+1}`, or a quasi-split `SO_{2n}` or `O_{2n}`,
on the dual weights. `X χ` is the `χ`-weight space of the standard representation
of the dual group, a parameter of `W_F` in matrix form. For restricted standard weights
`χ, χ'` with `β = χ - χ'` a nonzero restricted coroot, `pair β` is equivalent to the factor pair
of `X χ ⊗ (X χ')^∨` if `χ' ≠ -χ`, and of the signed square of `X χ` if `χ' = -χ`. -/
def BlockPairs {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} (Mhat : Levi k n)
    (X : Weight n → Σ d : ℕ, LRep nonarchimedean (ClassicalReflection.Tower.base F) d)
    (pair : Weight n → Pair.{u,v} F (baseExtension F)) : Prop :=
  ∀ χ ∈ standardWeights Mhat, ∀ χ' ∈ standardWeights Mhat,
    χ - χ' ≠ 0 → χ - χ' ∈ restrictedCoroots Mhat →
      (χ' ≠ -χ → Nonempty (WeilDeligneRepresentation.Equiv (pair (χ - χ'))
        (artinFactorPair.{u,v} F (baseExtension F)
          (ClassicalReflection.mixedL (X χ).2 (X χ').2)))) ∧
      (χ' = -χ → Nonempty (WeilDeligneRepresentation.Equiv (pair (χ - χ'))
        (artinFactorPair.{u,v} F (baseExtension F)
          (ClassicalReflection.squareL (squareSign k) (X χ).2))))

/-- The pairs over `W_F` of a parameter of a quasi-split unitary group of the quadratic
extension `E/F`, with residual dimension `r`. `X χ` is the `χ`-weight space of the standard
representation of `GL_N(ℂ)`, a parameter of `W_E` in matrix form. `w ∈ W_F` lies outside `W_E`.
For `β = χ - χ'` a nonzero restricted coroot, `pair β` is equivalent to the induction to `W_F`
of the factor pair of `X χ ⊗ (X χ')^∨` if `χ' ≠ -χ`, and to the factor pair of the signed
Asai representation of `X χ` if `χ' = -χ`. -/
def UnitaryBlockPairs {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (h : Module.finrank F.Carrier E.field = 2) (w : ClassicalReflection.Tower.base F)
    (hw : w ∉ ClassicalReflection.Tower.sub F E) (r : ℕ) (Mhat : Levi k n)
    (X : Weight n → Σ d : ℕ, LRep nonarchimedean (weilSubgroup F E) d)
    (pair : Weight n → Pair.{u,v} F (baseExtension F)) : Prop :=
  ∀ χ ∈ standardWeights Mhat, ∀ χ' ∈ standardWeights Mhat,
    χ - χ' ≠ 0 → χ - χ' ∈ restrictedCoroots Mhat →
      (χ' ≠ -χ → Nonempty (WeilDeligneRepresentation.Equiv (pair (χ - χ'))
        (inducedPair F (baseExtension F) E bot_le
          (artinFactorPair.{u,v} F E (ClassicalReflection.mixedL (X χ).2 (X χ').2))))) ∧
      (χ' = -χ → Nonempty (WeilDeligneRepresentation.Equiv (pair (χ - χ'))
        (artinFactorPair.{u,v} F (baseExtension F)
          (ClassicalReflection.Tower.asaiL r h w hw (X χ).2))))

/-- Every absolute coroot is the difference of two signed coordinates or of a signed coordinate
and `0`. -/
theorem exists_sub_of_mem_coroots {r : Lattice n} (hr : r ∈ coroots k n) :
    ∃ a b : Lattice n, (a = 0 ∨ ∃ i, a = axis i ∨ a = -axis i) ∧
      (b = 0 ∨ ∃ i, b = axis i ∨ b = -axis i) ∧ r = a - b := by
  have hdiff : ∀ i j : Fin n, ∃ a b : Lattice n, (a = 0 ∨ ∃ i, a = axis i ∨ a = -axis i) ∧
      (b = 0 ∨ ∃ i, b = axis i ∨ b = -axis i) ∧ axis i - axis j = a - b :=
    fun i j => ⟨axis i, axis j, Or.inr ⟨i, Or.inl rfl⟩, Or.inr ⟨j, Or.inl rfl⟩, rfl⟩
  have hsum : ∀ i j : Fin n, ∃ a b : Lattice n, (a = 0 ∨ ∃ i, a = axis i ∨ a = -axis i) ∧
      (b = 0 ∨ ∃ i, b = axis i ∨ b = -axis i) ∧ axis i + axis j = a - b :=
    fun i j => ⟨axis i, -axis j, Or.inr ⟨i, Or.inl rfl⟩, Or.inr ⟨j, Or.inr rfl⟩,
      (sub_neg_eq_add _ _).symm⟩
  have hone : ∀ i : Fin n, ∃ a b : Lattice n, (a = 0 ∨ ∃ i, a = axis i ∨ a = -axis i) ∧
      (b = 0 ∨ ∃ i, b = axis i ∨ b = -axis i) ∧ axis i = a - b :=
    fun i => ⟨axis i, 0, Or.inr ⟨i, Or.inl rfl⟩, Or.inl rfl, (sub_zero _).symm⟩
  have key : ∀ s ∈ positive k n, ∃ a b : Lattice n, (a = 0 ∨ ∃ i, a = axis i ∨ a = -axis i) ∧
      (b = 0 ∨ ∃ i, b = axis i ∨ b = -axis i) ∧ s = a - b := by
    intro s hs
    cases k <;>
    simp only [positive, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at hs
    · obtain ⟨p, -, rfl⟩ := hs
      exact hdiff p.1 p.2
    · rcases hs with (⟨p, -, rfl⟩ | ⟨p, -, rfl⟩) | ⟨i, rfl⟩
      · exact hdiff p.1 p.2
      · exact hsum p.1 p.2
      · exact hsum i i
    · rcases hs with (⟨p, -, rfl⟩ | ⟨p, -, rfl⟩) | ⟨i, rfl⟩
      · exact hdiff p.1 p.2
      · exact hsum p.1 p.2
      · exact hone i
    · rcases hs with ⟨p, -, rfl⟩ | ⟨p, -, rfl⟩
      · exact hdiff p.1 p.2
      · exact hsum p.1 p.2
  rcases Finset.mem_union.mp hr with h | h
  · exact key r h
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨a, b, ha, hb, rfl⟩ := key s hs
    exact ⟨b, a, hb, ha, neg_sub a b⟩

/-- The restriction of `0` or of a signed coordinate is a restricted standard weight. -/
theorem restrict_mem_standardWeights (Mhat : Levi k n) {a : Lattice n}
    (ha : a = 0 ∨ ∃ i, a = axis i ∨ a = -axis i) : restrict Mhat a ∈ standardWeights Mhat := by
  unfold standardWeights
  rcases ha with rfl | ⟨i, rfl | rfl⟩
  · rw [map_zero]
    exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  · exact Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

/-- Every dual weight `β` of `n̂_H ∩ 𝔩̂` is a nonzero restricted coroot `χ - χ'` with `χ, χ'`
restricted standard weights. -/
theorem exists_standardWeights_of_mem_leviWeights {K : Type r} [Field K] {G : Type g} [Group G]
    (A : Frame k n K G) (Mhat : Levi k n) {L H : Subgroup G} {β : Weight n}
    (hβ : β ∈ leviWeights A Mhat L H) :
    ∃ χ ∈ standardWeights Mhat, ∃ χ' ∈ standardWeights Mhat,
      χ - χ' ≠ 0 ∧ χ - χ' ∈ restrictedCoroots Mhat ∧ β = χ - χ' := by
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hβ
  rw [Finset.mem_filter] at hr
  obtain ⟨hrc, ⟨y, hy, -, hpos⟩, -⟩ := hr
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_sub_of_mem_coroots hrc
  refine ⟨restrict Mhat a, restrict_mem_standardWeights Mhat ha, restrict Mhat b,
    restrict_mem_standardWeights Mhat hb, ?_, ?_, map_sub _ _ _⟩
  · rw [← map_sub]
    intro h0
    have h1 := congrFun h0 y
    change (if y ∈ Mhat.splitCenter then dotProduct (a - b) y else 0) = 0 at h1
    simp only [hy, ↓reduceIte] at h1
    exact hpos.ne' h1
  · rw [← map_sub]
    exact Finset.mem_image_of_mem _ hrc

/-- Equivalent pairs on the dual weights of `n̂_H ∩ 𝔩̂` give the same rank-one factor. -/
theorem leviFactor_frameWeightData_congr {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    {E : Extension F} {K : Type r} [Field K] {G : Type g} [Group G] [TopologicalSpace G]
    {ι : Type t} [Fintype ι] (C : Conventions.{u,v} F E) (A : Frame k n K G) (Mhat : Levi k n)
    (wt : ι → Lattice n) {pair pair' : Weight n → Pair.{u,v} F E}
    (cont : ∀ β, (pair β).toFiniteRepresentation.IsContinuous)
    (cont' : ∀ β, (pair' β).toFiniteRepresentation.IsContinuous) (lam : ι → ℂ)
    (L H H' : Subgroup G)
    (h : ∀ β ∈ leviWeights A Mhat L H,
      Nonempty (WeilDeligneRepresentation.Equiv (pair β) (pair' β))) :
    leviFactor C (frameWeightData A Mhat wt pair cont) lam L H H' =
      leviFactor C (frameWeightData A Mhat wt pair' cont') lam L H H' := by
  unfold leviFactor
  refine Finset.prod_congr rfl fun β hβ => ?_
  obtain ⟨e⟩ := h β hβ
  exact rankOneFactor_eq_of_equiv C (cont β) (cont' β) e _

/-- Two families of pairs pinned by the same parameter agree on the nonzero restricted
coroots `χ - χ'` up to equivalence. -/
theorem BlockPairs.equiv {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {Mhat : Levi k n}
    {X : Weight n → Σ d : ℕ, LRep nonarchimedean (ClassicalReflection.Tower.base F) d}
    {pair pair' : Weight n → Pair.{u,v} F (baseExtension F)}
    (h : BlockPairs Mhat X pair) (h' : BlockPairs Mhat X pair') {χ χ' : Weight n}
    (hχ : χ ∈ standardWeights Mhat) (hχ' : χ' ∈ standardWeights Mhat) (h0 : χ - χ' ≠ 0)
    (hr : χ - χ' ∈ restrictedCoroots Mhat) :
    Nonempty (WeilDeligneRepresentation.Equiv (pair (χ - χ')) (pair' (χ - χ'))) := by
  by_cases hm : χ' = -χ
  · obtain ⟨e⟩ := (h χ hχ χ' hχ' h0 hr).2 hm
    obtain ⟨e'⟩ := (h' χ hχ χ' hχ' h0 hr).2 hm
    exact ⟨e.trans e'.symm⟩
  · obtain ⟨e⟩ := (h χ hχ χ' hχ' h0 hr).1 hm
    obtain ⟨e'⟩ := (h' χ hχ χ' hχ' h0 hr).1 hm
    exact ⟨e.trans e'.symm⟩

/-- The pairs over `W_F` pinned by the same unitary parameter agree on the nonzero restricted
coroots `χ - χ'` up to equivalence. -/
theorem UnitaryBlockPairs.equiv {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {h : Module.finrank F.Carrier E.field = 2} {w : ClassicalReflection.Tower.base F}
    {hw : w ∉ ClassicalReflection.Tower.sub F E} {r : ℕ} {Mhat : Levi k n}
    {X : Weight n → Σ d : ℕ, LRep nonarchimedean (weilSubgroup F E) d}
    {pair pair' : Weight n → Pair.{u,v} F (baseExtension F)}
    (hp : UnitaryBlockPairs h w hw r Mhat X pair) (hp' : UnitaryBlockPairs h w hw r Mhat X pair')
    {χ χ' : Weight n} (hχ : χ ∈ standardWeights Mhat) (hχ' : χ' ∈ standardWeights Mhat)
    (h0 : χ - χ' ≠ 0) (hr : χ - χ' ∈ restrictedCoroots Mhat) :
    Nonempty (WeilDeligneRepresentation.Equiv (pair (χ - χ')) (pair' (χ - χ'))) := by
  by_cases hm : χ' = -χ
  · obtain ⟨e⟩ := (hp χ hχ χ' hχ' h0 hr).2 hm
    obtain ⟨e'⟩ := (hp' χ hχ χ' hχ' h0 hr).2 hm
    exact ⟨e.trans e'.symm⟩
  · obtain ⟨e⟩ := (hp χ hχ χ' hχ' h0 hr).1 hm
    obtain ⟨e'⟩ := (hp' χ hχ χ' hχ' h0 hr).1 hm
    exact ⟨e.trans e'.symm⟩

/-- The rank-one factors of the frame weight data do not depend on the choice of pairs pinned
by a parameter. -/
theorem BlockPairs.leviFactor_eq {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {K : Type r}
    [Field K] {G : Type g} [Group G] [TopologicalSpace G] {ι : Type t} [Fintype ι]
    (C : Conventions.{u,v} F (baseExtension F)) (A : Frame k n K G) (Mhat : Levi k n)
    (wt : ι → Lattice n)
    {X : Weight n → Σ d : ℕ, LRep nonarchimedean (ClassicalReflection.Tower.base F) d}
    {pair pair' : Weight n → Pair.{u,v} F (baseExtension F)}
    (cont : ∀ β, (pair β).toFiniteRepresentation.IsContinuous)
    (cont' : ∀ β, (pair' β).toFiniteRepresentation.IsContinuous)
    (h : BlockPairs Mhat X pair) (h' : BlockPairs Mhat X pair') (lam : ι → ℂ) :
    leviFactor C (frameWeightData A Mhat wt pair cont) lam =
      leviFactor C (frameWeightData A Mhat wt pair' cont') lam := by
  funext L H H'
  refine leviFactor_frameWeightData_congr C A Mhat wt cont cont' lam L H H' fun β hβ => ?_
  obtain ⟨χ, hχ, χ', hχ', h0, hr, rfl⟩ := exists_standardWeights_of_mem_leviWeights A Mhat hβ
  exact h.equiv h' hχ hχ' h0 hr

/-- The rank-one factors of the frame weight data do not depend on the choice of pairs pinned
by a unitary parameter. -/
theorem UnitaryBlockPairs.leviFactor_eq {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    {E : Extension F} {K : Type r} [Field K] {G : Type g} [Group G] [TopologicalSpace G]
    {ι : Type t} [Fintype ι] {h : Module.finrank F.Carrier E.field = 2}
    {w : ClassicalReflection.Tower.base F} {hw : w ∉ ClassicalReflection.Tower.sub F E} {r : ℕ}
    (C : Conventions.{u,v} F (baseExtension F)) (A : Frame k n K G) (Mhat : Levi k n)
    (wt : ι → Lattice n) {X : Weight n → Σ d : ℕ, LRep nonarchimedean (weilSubgroup F E) d}
    {pair pair' : Weight n → Pair.{u,v} F (baseExtension F)}
    (cont : ∀ β, (pair β).toFiniteRepresentation.IsContinuous)
    (cont' : ∀ β, (pair' β).toFiniteRepresentation.IsContinuous)
    (hp : UnitaryBlockPairs h w hw r Mhat X pair) (hp' : UnitaryBlockPairs h w hw r Mhat X pair')
    (lam : ι → ℂ) :
    leviFactor C (frameWeightData A Mhat wt pair cont) lam =
      leviFactor C (frameWeightData A Mhat wt pair' cont') lam := by
  funext L H H'
  refine leviFactor_frameWeightData_congr C A Mhat wt cont cont' lam L H H' fun β hβ => ?_
  obtain ⟨χ, hχ, χ', hχ', h0, hr, rfl⟩ := exists_standardWeights_of_mem_leviWeights A Mhat hβ
  exact hp.equiv hp' hχ hχ' h0 hr

/-- Arthur's normalizing factors `r_{Q'|Q}(φ_λ)` of the frame weight data do not depend on the
choice of pairs pinned by a parameter. -/
theorem BlockPairs.normalizingFactor_eq {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    {K : Type r} [Field K] {G : Type g} [Group G] [TopologicalSpace G] {κ : Type w}
    {ι : Type t} [Fintype ι] (std : κ → Parabolic G) (M : Subgroup G)
    (C : Conventions.{u,v} F (baseExtension F)) (A : Frame k n K G) (Mhat : Levi k n)
    (wt : ι → Lattice n)
    {X : Weight n → Σ d : ℕ, LRep nonarchimedean (ClassicalReflection.Tower.base F) d}
    {pair pair' : Weight n → Pair.{u,v} F (baseExtension F)}
    (cont : ∀ β, (pair β).toFiniteRepresentation.IsContinuous)
    (cont' : ∀ β, (pair' β).toFiniteRepresentation.IsContinuous)
    (h : BlockPairs Mhat X pair) (h' : BlockPairs Mhat X pair') (lam : ι → ℂ)
    (Q Q' : LeviParabolic M) :
    normalizingFactor std M C (frameWeightData A Mhat wt pair cont) lam Q Q' =
      normalizingFactor std M C (frameWeightData A Mhat wt pair' cont') lam Q Q' := by
  unfold normalizingFactor
  rw [BlockPairs.leviFactor_eq C A Mhat wt cont cont' h h' lam]

/-- Arthur's normalizing factors `r_{Q'|Q}(φ_λ)` of the frame weight data do not depend on the
choice of pairs pinned by a unitary parameter. -/
theorem UnitaryBlockPairs.normalizingFactor_eq {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    {E : Extension F} {K : Type r} [Field K] {G : Type g} [Group G] [TopologicalSpace G]
    {κ : Type w} {ι : Type t} [Fintype ι] {h : Module.finrank F.Carrier E.field = 2}
    {w : ClassicalReflection.Tower.base F} {hw : w ∉ ClassicalReflection.Tower.sub F E} {r : ℕ}
    (std : κ → Parabolic G) (M : Subgroup G) (C : Conventions.{u,v} F (baseExtension F))
    (A : Frame k n K G) (Mhat : Levi k n) (wt : ι → Lattice n)
    {X : Weight n → Σ d : ℕ, LRep nonarchimedean (weilSubgroup F E) d}
    {pair pair' : Weight n → Pair.{u,v} F (baseExtension F)}
    (cont : ∀ β, (pair β).toFiniteRepresentation.IsContinuous)
    (cont' : ∀ β, (pair' β).toFiniteRepresentation.IsContinuous)
    (hp : UnitaryBlockPairs h w hw r Mhat X pair) (hp' : UnitaryBlockPairs h w hw r Mhat X pair')
    (lam : ι → ℂ) (Q Q' : LeviParabolic M) :
    normalizingFactor std M C (frameWeightData A Mhat wt pair cont) lam Q Q' =
      normalizingFactor std M C (frameWeightData A Mhat wt pair' cont') lam Q Q' := by
  unfold normalizingFactor
  rw [UnitaryBlockPairs.leviFactor_eq C A Mhat wt cont cont' hp hp' lam]

end ArthurNormalization

end Langlands.Endoscopy.GenericIntertwining
