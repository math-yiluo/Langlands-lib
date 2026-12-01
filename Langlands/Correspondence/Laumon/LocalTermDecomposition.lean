import Langlands.MathlibBase
import WeilConjectures.TraceFormula.LocalTerm

/-!
# Local terms over a decomposition of an open and closed part

For a Borel–Moore section `α` of a scheme `X` proper over `Spec k` and an open and closed
subscheme `j : B ⟶ X` proper over `k`, if the image of `B` is the disjoint union of the images of
finitely many open and closed subschemes `j_i : B_i ⟶ X` proper over `k`, then the local term of
`α` along `B` is the sum of its local terms along the `B_i` (`localTerm_eq_sum_localTerm`). When
the underlying space of `B` is finite and discrete, `B` is the disjoint union of its one-point open
subschemes, and the local term along `B` is the sum of the local terms along these
(`localTerm_eq_sum_localTerm_singletonOpens`).

## Main definitions

- `openSubOver X U`, `openSubOverι X U`: the open subscheme of `X : Over (Spec k)` on an open set
  `U`, as an object of `Over (Spec k)`, and its inclusion.
- `optionPieces V B'`, `optionPiecesι v j'`: a family indexed by `Option ι` that is `v : V ⟶ X` at
  `none` and `j' i : B' i ⟶ X` at `some i`.
- `singletonOpens y`: the open set `{y}` of a scheme with discrete underlying space.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

section OpenSubscheme

variable {k : Type u} [Field k] (X : Over (Spec (.of k))) (U : X.left.Opens)

/-- The open subscheme of `X` on an open set `U`, as a scheme over `Spec k`. -/
noncomputable def openSubOver : Over (Spec (.of k)) :=
  Over.mk (U.ι ≫ X.hom)

/-- The inclusion over `Spec k` of the open subscheme `openSubOver X U` into `X`. -/
noncomputable def openSubOverι : openSubOver X U ⟶ X :=
  Over.homMk U.ι rfl

@[simp]
lemma openSubOverι_left : (openSubOverι X U).left = U.ι := rfl

instance : IsOpenImmersion (openSubOverι X U).left :=
  inferInstanceAs (IsOpenImmersion U.ι)

lemma range_openSubOverι : Set.range (openSubOverι X U).left.base = U :=
  U.range_ι

variable {X U}

/-- The inclusion of an open subscheme on an open and closed set is a closed immersion. -/
lemma isClosedImmersion_openSubOverι (hU : IsClosed (U : Set X.left)) :
    IsClosedImmersion (openSubOverι X U).left :=
  IsClosedImmersion.of_isPreimmersion _ (by rw [range_openSubOverι]; exact hU)

lemma quasiCompact_openSubOver_hom [QuasiCompact X.hom] (hU : IsClosed (U : Set X.left)) :
    QuasiCompact (openSubOver X U).hom := by
  have := isClosedImmersion_openSubOverι hU
  exact inferInstanceAs (QuasiCompact ((openSubOverι X U).left ≫ X.hom))

lemma isProper_openSubOver_hom [IsProper X.hom] (hU : IsClosed (U : Set X.left)) :
    IsProper (openSubOver X U).hom := by
  have := isClosedImmersion_openSubOverι hU
  exact inferInstanceAs (IsProper ((openSubOverι X U).left ≫ X.hom))

end OpenSubscheme

section OptionPieces

variable {k : Type u} [Field k] {X V : Over (Spec (.of k))} {ι : Type*}

/-- The family of schemes over `Spec k` indexed by `Option ι` which is `V` at `none` and `B' i` at
`some i`. -/
noncomputable def optionPieces (V : Over (Spec (.of k))) (B' : ι → Over (Spec (.of k))) :
    Option ι → Over (Spec (.of k))
  | none => V
  | some i => B' i

/-- The family of morphisms `optionPieces V B' o ⟶ X` which is `v` at `none` and `j' i` at
`some i`. -/
noncomputable def optionPiecesι {B' : ι → Over (Spec (.of k))} (v : V ⟶ X)
    (j' : ∀ i, B' i ⟶ X) : ∀ o, optionPieces V B' o ⟶ X
  | none => v
  | some i => j' i

variable {B' : ι → Over (Spec (.of k))}

instance quasiCompact_optionPieces_hom [QuasiCompact V.hom] [∀ i, QuasiCompact (B' i).hom]
    (o : Option ι) : QuasiCompact (optionPieces V B' o).hom := by
  cases o
  · exact (inferInstance : QuasiCompact V.hom)
  · exact (inferInstance : QuasiCompact (B' _).hom)

instance isProper_optionPieces_hom [IsProper V.hom] [∀ i, IsProper (B' i).hom]
    (o : Option ι) : IsProper (optionPieces V B' o).hom := by
  cases o
  · exact (inferInstance : IsProper V.hom)
  · exact (inferInstance : IsProper (B' _).hom)

variable (v : V ⟶ X) (j' : ∀ i, B' i ⟶ X)

instance isOpenImmersion_optionPiecesι [IsOpenImmersion v.left]
    [∀ i, IsOpenImmersion (j' i).left] (o : Option ι) :
    IsOpenImmersion (optionPiecesι v j' o).left := by
  cases o
  · exact (inferInstance : IsOpenImmersion v.left)
  · exact (inferInstance : IsOpenImmersion (j' _).left)

instance isClosedImmersion_optionPiecesι [IsClosedImmersion v.left]
    [∀ i, IsClosedImmersion (j' i).left] (o : Option ι) :
    IsClosedImmersion (optionPiecesι v j' o).left := by
  cases o
  · exact (inferInstance : IsClosedImmersion v.left)
  · exact (inferInstance : IsClosedImmersion (j' _).left)

/-- If the image of `v` is disjoint from the images of the pairwise disjoint `j' i`, then the images
of the `optionPiecesι v j' o` are pairwise disjoint. -/
lemma pairwise_disjoint_range_optionPiecesι
    (hv : ∀ i, Disjoint (Set.range v.left.base) (Set.range (j' i).left.base))
    (hdisj : Pairwise fun i i' ↦
      Disjoint (Set.range (j' i).left.base) (Set.range (j' i').left.base)) :
    Pairwise fun o o' ↦ Disjoint (Set.range (optionPiecesι v j' o).left.base)
      (Set.range (optionPiecesι v j' o').left.base) := by
  intro o o' hoo'
  cases o with
  | none =>
    cases o' with
    | none => exact absurd rfl hoo'
    | some i' => exact hv i'
  | some i =>
    cases o' with
    | none => exact (hv i).symm
    | some i' => exact hdisj (fun h ↦ hoo' (congrArg some h))

lemma iUnion_range_optionPiecesι :
    ⋃ o, Set.range (optionPiecesι v j' o).left.base =
      Set.range v.left.base ∪ ⋃ i, Set.range (j' i).left.base :=
  Set.iUnion_option _

end OptionPieces

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] in
/-- **Local terms are additive over a decomposition of an open and closed part.** Let `X` be
proper over `Spec k`, `α` a Borel–Moore section of `X`, and `j : B ⟶ X` an open and closed
immersion with `B` proper over `k`. If the images of finitely many open and closed immersions
`j_i : B_i ⟶ X`, with each `B_i` proper over `k`, are pairwise disjoint with union the image of
`j`, then `LT_B(α) = ∑_i LT_{B_i}(α)`. -/
theorem localTerm_eq_sum_localTerm {X : Over (Spec (.of k))} [IsProper X.hom]
    (α : BorelMooreSection ℓ X)
    {B : Over (Spec (.of k))} [QuasiCompact B.hom] [IsProper B.hom] (j : B ⟶ X)
    [IsOpenImmersion j.left] [IsClosedImmersion j.left]
    {ι : Type*} [Fintype ι] (B' : ι → Over (Spec (.of k))) [∀ i, QuasiCompact (B' i).hom]
    [∀ i, IsProper (B' i).hom] (j' : ∀ i, B' i ⟶ X) [∀ i, IsOpenImmersion (j' i).left]
    [∀ i, IsClosedImmersion (j' i).left]
    (hdisj : Pairwise fun i i' ↦
      Disjoint (Set.range (j' i).left.base) (Set.range (j' i').left.base))
    (hcover : ⋃ i, Set.range (j' i).left.base = Set.range j.left.base) :
    α.localTerm j = ∑ i, α.localTerm (j' i) := by
  classical
  -- the complement `V` of the image of `B`, an open and closed subscheme of `X`
  let V : X.left.Opens :=
    ⟨(Set.range j.left.base)ᶜ, j.left.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hV : IsClosed (V : Set X.left) := j.left.isOpenEmbedding.isOpen_range.isClosed_compl
  have := isClosedImmersion_openSubOverι hV
  have := quasiCompact_openSubOver_hom hV
  have := isProper_openSubOver_hom hV
  have hrV : Set.range (openSubOverι X V).left.base = (Set.range j.left.base)ᶜ :=
    range_openSubOverι X V
  have hsub (i : ι) : Set.range (j' i).left.base ⊆ Set.range j.left.base :=
    hcover ▸ Set.subset_iUnion (fun i ↦ Set.range (j' i).left.base) i
  -- the decomposition `X = V ⊔ ⨆ B_i`
  have h1 := BorelMooreSection.integral_eq_sum_localTerm (optionPieces (openSubOver X V) B')
    (optionPiecesι (openSubOverι X V) j')
    (pairwise_disjoint_range_optionPiecesι _ _
      (fun i ↦ hrV ▸ disjoint_compl_left.mono_right (hsub i)) hdisj)
    (by rw [iUnion_range_optionPiecesι, hrV, hcover, Set.compl_union_self]) α
  -- the decomposition `X = V ⊔ B`
  have h2 := BorelMooreSection.integral_eq_sum_localTerm
    (optionPieces (openSubOver X V) fun _ : Unit ↦ B)
    (optionPiecesι (openSubOverι X V) fun _ : Unit ↦ j)
    (pairwise_disjoint_range_optionPiecesι _ _ (fun _ ↦ hrV ▸ disjoint_compl_left)
      (fun i i' h ↦ absurd (Subsingleton.elim i i') h))
    (by rw [iUnion_range_optionPiecesι, hrV, Set.iUnion_const, Set.compl_union_self]) α
  rw [Fintype.sum_option] at h1 h2
  rw [Fintype.sum_unique] at h2
  exact add_left_cancel (h2.symm.trans h1)

section Points

/-- The open set `{y}` of a scheme `Y` whose underlying space is discrete. -/
def singletonOpens {Y : Scheme.{u}} [DiscreteTopology Y] (y : Y) : Y.Opens :=
  ⟨{y}, isOpen_discrete _⟩

@[simp]
lemma coe_singletonOpens {Y : Scheme.{u}} [DiscreteTopology Y] (y : Y) :
    (singletonOpens y : Set Y) = {y} :=
  rfl

variable {k : Type u} [Field k] {B X : Over (Spec (.of k))} [DiscreteTopology B.left]

/-- The point of the one-point open subscheme `openSubOver B (singletonOpens b)`. -/
def singletonOpensPoint (b : B.left) : (openSubOver B (singletonOpens b)).left :=
  ⟨b, rfl⟩

lemma eq_singletonOpensPoint (b : B.left) (y : (openSubOver B (singletonOpens b)).left) :
    y = singletonOpensPoint b :=
  Subtype.ext y.2

lemma openSubOverι_singletonOpensPoint (b : B.left) :
    (openSubOverι B (singletonOpens b)).left (singletonOpensPoint b) = b :=
  rfl

instance (b : B.left) : IsClosedImmersion (openSubOverι B (singletonOpens b)).left :=
  isClosedImmersion_openSubOverι (isClosed_discrete _)

instance [QuasiCompact B.hom] (b : B.left) : QuasiCompact (openSubOver B (singletonOpens b)).hom :=
  quasiCompact_openSubOver_hom (isClosed_discrete _)

instance [IsProper B.hom] (b : B.left) : IsProper (openSubOver B (singletonOpens b)).hom :=
  isProper_openSubOver_hom (isClosed_discrete _)

variable (j : B ⟶ X)

instance [IsOpenImmersion j.left] (b : B.left) :
    IsOpenImmersion (openSubOverι B (singletonOpens b) ≫ j).left :=
  inferInstanceAs (IsOpenImmersion ((openSubOverι B (singletonOpens b)).left ≫ j.left))

instance [IsClosedImmersion j.left] (b : B.left) :
    IsClosedImmersion (openSubOverι B (singletonOpens b) ≫ j).left :=
  inferInstanceAs (IsClosedImmersion ((openSubOverι B (singletonOpens b)).left ≫ j.left))

lemma range_openSubOverι_singletonOpens_comp (b : B.left) :
    Set.range (openSubOverι B (singletonOpens b) ≫ j).left.base = {j.left b} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    obtain rfl := eq_singletonOpensPoint b y
    rfl
  · rintro rfl
    exact ⟨singletonOpensPoint b, rfl⟩

end Points

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] in
/-- **Local terms on a finite discrete open and closed part are sums over its points.** Let `X`
be proper over `Spec k`, `α` a Borel–Moore section of `X`, and `j : B ⟶ X` an open and closed
immersion with `B` proper over `k` whose underlying space is finite and discrete. Then `LT_B(α)` is
the sum over the points `b` of `B` of the local terms of `α` along the one-point open subschemes
`{b} ⟶ B ⟶ X`. -/
theorem localTerm_eq_sum_localTerm_singletonOpens {X : Over (Spec (.of k))} [IsProper X.hom]
    (α : BorelMooreSection ℓ X) {B : Over (Spec (.of k))} [QuasiCompact B.hom] [IsProper B.hom]
    (j : B ⟶ X) [IsOpenImmersion j.left] [IsClosedImmersion j.left] [Fintype B.left]
    [DiscreteTopology B.left] :
    α.localTerm j = ∑ b : B.left, α.localTerm (openSubOverι B (singletonOpens b) ≫ j) := by
  refine localTerm_eq_sum_localTerm α j _ _ (fun b b' hbb' ↦ ?_) ?_
  · dsimp only
    rw [range_openSubOverι_singletonOpens_comp, range_openSubOverι_singletonOpens_comp,
      Set.disjoint_singleton]
    exact fun h ↦ hbb' (j.left.isOpenEmbedding.injective h)
  · simp_rw [range_openSubOverι_singletonOpens_comp]
    exact Set.iUnion_singleton_eq_range _

end Langlands.Henniart.Laumon
