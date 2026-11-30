import Langlands.Global.AdelicLocalInclusion

/-!
# Splitting actual adelic points at a finite set of places

For an affine group scheme `G` over a number field `F` and a finite set `T` of places, the
actual adelic points `G(𝔸_F)` are the topological direct product of the local point groups
`G(F_i)`, `i ∈ T`, and the subgroup of adelic points whose components at the places of `T` are
the identity.  See `AdelicFiniteSetSplit.md`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Filter
open scoped CategoryTheory.MonObj RestrictedProduct

namespace Langlands.Global

section Generic

variable {H M : Type*} [Group H] [Group M] [TopologicalSpace H] [TopologicalSpace M]
  [IsTopologicalGroup H]

/-- A continuous projection `p` with a continuous section `s` whose image commutes with a
subgroup `J` equal to the kernel of `p` identifies `M × J` with `H`. -/
def splitMulHomeomorph (p : H →ₜ* M) (s : M →ₜ* H) (J : Subgroup H)
    (hps : ∀ x, p (s x) = x) (hJ : ∀ x, x ∈ J ↔ p x = 1)
    (hcomm : ∀ (x : M) (y : J), Commute (s x) (y : H)) : (M × J) ≃ₜ* H where
  toFun a := s a.1 * (a.2 : H)
  invFun x := (p x, ⟨(s (p x))⁻¹ * x, (hJ _).mpr (by rw [map_mul, map_inv, hps, inv_mul_cancel])⟩)
  left_inv a := by
    have hp : p (s a.1 * (a.2 : H)) = a.1 := by
      rw [map_mul, hps, (hJ _).mp a.2.property, mul_one]
    apply Prod.ext hp
    apply Subtype.ext
    change (s (p (s a.1 * (a.2 : H))))⁻¹ * (s a.1 * (a.2 : H)) = a.2
    rw [hp, inv_mul_cancel_left]
  right_inv x := mul_inv_cancel_left _ _
  map_mul' a b := by
    change s (a.1 * b.1) * ((a.2 : H) * (b.2 : H)) =
      (s a.1 * (a.2 : H)) * (s b.1 * (b.2 : H))
    rw [map_mul]
    exact (hcomm b.1 a.2).mul_mul_mul_comm (s a.1) (b.2 : H)
  continuous_toFun := (s.continuous.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)
  continuous_invFun := p.continuous.prodMk
    ((((s.continuous.comp p.continuous).inv).mul continuous_id).subtype_mk _)

@[simp] theorem splitMulHomeomorph_apply (p : H →ₜ* M) (s : M →ₜ* H) (J : Subgroup H)
    (hps : ∀ x, p (s x) = x) (hJ : ∀ x, x ∈ J ↔ p x = 1)
    (hcomm : ∀ (x : M) (y : J), Commute (s x) (y : H)) (a : M × J) :
    splitMulHomeomorph p s J hps hJ hcomm a = s a.1 * (a.2 : H) := rfl

@[simp] theorem splitMulHomeomorph_symm_apply_fst (p : H →ₜ* M) (s : M →ₜ* H) (J : Subgroup H)
    (hps : ∀ x, p (s x) = x) (hJ : ∀ x, x ∈ J ↔ p x = 1)
    (hcomm : ∀ (x : M) (y : J), Commute (s x) (y : H)) (x : H) :
    ((splitMulHomeomorph p s J hps hJ hcomm).symm x).1 = p x := rfl

@[simp] theorem splitMulHomeomorph_symm_apply_snd (p : H →ₜ* M) (s : M →ₜ* H) (J : Subgroup H)
    (hps : ∀ x, p (s x) = x) (hJ : ∀ x, x ∈ J ↔ p x = 1)
    (hcomm : ∀ (x : M) (y : J), Commute (s x) (y : H)) (x : H) :
    (((splitMulHomeomorph p s J hps hJ hcomm).symm x).2 : H) = (s (p x))⁻¹ * x := rfl

end Generic

namespace AdelicGroupPoints

set_option backward.isDefEq.respectTransparency false

variable (F : Type u) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
  (T : Finset (Place F))

private local instance : DecidableEq (Place F) := Classical.decEq _

/-- The local family equal to `y` at the places of `T` and to the identity elsewhere. -/
def finiteSetFamily (y : ∀ i : T, PlaceGroupPoints F G i) (j : Place F) :
    PlaceGroupPoints F G j :=
  if h : j ∈ T then y ⟨j, h⟩ else 1

omit [IsAffine G.X.left] in
theorem finiteSetFamily_of_mem (y : ∀ i : T, PlaceGroupPoints F G i) {j : Place F}
    (h : j ∈ T) : finiteSetFamily F G T y j = y ⟨j, h⟩ := by
  unfold finiteSetFamily
  simp [h]

omit [IsAffine G.X.left] in
theorem finiteSetFamily_of_not_mem (y : ∀ i : T, PlaceGroupPoints F G i) {j : Place F}
    (h : j ∉ T) : finiteSetFamily F G T y j = 1 := by
  unfold finiteSetFamily
  simp [h]

omit [NumberField F] in
theorem eventually_not_mem_finset : ∀ᶠ j : Place F in cofinite, j ∉ T :=
  T.finite_toSet.eventually_cofinite_notMem

omit [IsAffine G.X.left] in
private theorem finiteSetFamily_isAdelic (y : ∀ i : T, PlaceGroupPoints F G i) :
    IsAdelicFamily F G (finiteSetFamily F G T y) := by
  apply isAdelicFamily_of_eventually_eq F G _ 1
  filter_upwards [Sum.inr_injective.tendsto_cofinite.eventually (eventually_not_mem_finset F T)]
    with v hv
  rw [finiteSetFamily_of_not_mem F G T y hv, map_one]

omit [IsAffine G.X.left] in
private theorem continuous_finiteSetFamily (j : Place F) :
    Continuous fun y : (∀ i : T, PlaceGroupPoints F G i) => finiteSetFamily F G T y j := by
  by_cases h : j ∈ T
  · have : (fun y : (∀ i : T, PlaceGroupPoints F G i) => finiteSetFamily F G T y j) =
        fun y => y ⟨j, h⟩ := funext fun y => finiteSetFamily_of_mem F G T y h
    rw [this]
    exact continuous_apply (⟨j, h⟩ : T)
  · have : (fun y : (∀ i : T, PlaceGroupPoints F G i) => finiteSetFamily F G T y j) =
        fun _ => 1 := funext fun y => finiteSetFamily_of_not_mem F G T y h
    rw [this]
    exact continuous_const

/-- Insertion of local points at the places of a finite set, with the identity elsewhere. -/
def finiteSetInsertionHom : (∀ i : T, PlaceGroupPoints F G i) →* AdelicGroupPoints F G where
  toFun y := glue F G (finiteSetFamily F G T y) (finiteSetFamily_isAdelic F G T y)
  map_one' := by
    apply ext_atPlace F G
    intro j
    rw [atPlace_glue, map_one]
    by_cases h : j ∈ T
    · rw [finiteSetFamily_of_mem F G T _ h]; rfl
    · rw [finiteSetFamily_of_not_mem F G T _ h]
  map_mul' y z := by
    apply ext_atPlace F G
    intro j
    rw [map_mul (atPlace F G j), atPlace_glue, atPlace_glue, atPlace_glue]
    by_cases h : j ∈ T
    · simp only [finiteSetFamily_of_mem F G T _ h]; rfl
    · simp only [finiteSetFamily_of_not_mem F G T _ h, mul_one]

@[simp] theorem atPlace_finiteSetInsertionHom (y : ∀ i : T, PlaceGroupPoints F G i)
    (j : Place F) :
    atPlace F G j (finiteSetInsertionHom F G T y) = finiteSetFamily F G T y j :=
  atPlace_glue F G _ (finiteSetFamily_isAdelic F G T y) j

theorem continuous_finiteSetInsertionHom : Continuous (finiteSetInsertionHom F G T) := by
  refine (G.continuous_affinePoints_iff _ _).mpr fun a => ?_
  let f : (∀ i : T, PlaceGroupPoints F G i) → AdeleRing (𝓞 F) F := fun y =>
    G.affinePointEvaluation (CommAlgCat.of F (AdeleRing (𝓞 F) F)) (finiteSetInsertionHom F G T y) a
  have he (y : ∀ i : T, PlaceGroupPoints F G i) (j : Place F) :
      adeleProjection F j (f y) =
        G.affinePointEvaluation (placeCompletion F j) (finiteSetFamily F G T y j) a :=
    glue_evaluation F G _ (finiteSetFamily_isAdelic F G T y) a j
  have hf (j : Place F) : Continuous fun y => adeleProjection F j (f y) := by
    simp_rw [he]
    exact (G.continuous_affinePointEvaluation (placeCompletion F j) a).comp
      (continuous_finiteSetFamily F G T j)
  have hfst : Continuous fun y => (f y).1 := continuous_pi fun w => hf (.inl w)
  have ha : ∀ᶠ v : FinitePlace F in cofinite, ∀ y : (∀ i : T, PlaceGroupPoints F G i),
      (f y).2 v ∈ v.adicCompletionIntegers F := by
    filter_upwards [Sum.inr_injective.tendsto_cofinite.eventually (eventually_not_mem_finset F T),
      eventually_atPlace_evaluation_mem F G 1 a] with v hv ha
    intro y
    have h := he y (.inr v)
    change (f y).2 v = _ at h
    rw [h, finiteSetFamily_of_not_mem F G T y hv]
    simpa using ha
  let S : Set (FinitePlace F) := {v | ∀ y : (∀ i : T, PlaceGroupPoints F G i),
    (f y).2 v ∈ v.adicCompletionIntegers F}
  have hS : cofinite ≤ 𝓟 S := le_principal_iff.mpr ha
  let f' : (∀ i : T, PlaceGroupPoints F G i) →
      Πʳ v : FinitePlace F, [v.adicCompletion F, v.adicCompletionIntegers F]_[𝓟 S] :=
    fun y => ⟨fun v => (f y).2 v, eventually_principal.mpr fun v hv => hv y⟩
  have hf' : Continuous f' :=
    RestrictedProduct.continuous_rng_of_principal_iff_forall.mpr fun v => hf (.inr v)
  exact hfst.prodMk ((RestrictedProduct.continuous_inclusion hS).comp hf')

/-- Insertion of local points at the places of `T`, as a continuous homomorphism. -/
def finiteSetInsertion : (∀ i : T, PlaceGroupPoints F G i) →ₜ* AdelicGroupPoints F G where
  toMonoidHom := finiteSetInsertionHom F G T
  continuous_toFun := continuous_finiteSetInsertionHom F G T

@[simp] theorem atPlace_finiteSetInsertion (y : ∀ i : T, PlaceGroupPoints F G i) (j : Place F) :
    atPlace F G j (finiteSetInsertion F G T y) = finiteSetFamily F G T y j :=
  atPlace_glue F G _ (finiteSetFamily_isAdelic F G T y) j

theorem atPlace_finiteSetInsertion_of_mem (y : ∀ i : T, PlaceGroupPoints F G i) {j : Place F}
    (h : j ∈ T) : atPlace F G j (finiteSetInsertion F G T y) = y ⟨j, h⟩ := by
  rw [atPlace_finiteSetInsertion, finiteSetFamily_of_mem F G T y h]

theorem atPlace_finiteSetInsertion_of_not_mem (y : ∀ i : T, PlaceGroupPoints F G i)
    {j : Place F} (h : j ∉ T) : atPlace F G j (finiteSetInsertion F G T y) = 1 := by
  rw [atPlace_finiteSetInsertion, finiteSetFamily_of_not_mem F G T y h]

/-- The projection to the local points at the places of `T`. -/
def finiteSetProjection : AdelicGroupPoints F G →ₜ* (∀ i : T, PlaceGroupPoints F G i) where
  toFun x i := atPlace F G i x
  map_one' := funext fun i => map_one (atPlace F G i)
  map_mul' x y := funext fun i => map_mul (atPlace F G i) x y
  continuous_toFun := continuous_pi fun i => (atPlace F G i).continuous

omit [IsAffine G.X.left] in
@[simp] theorem finiteSetProjection_apply (x : AdelicGroupPoints F G) (i : T) :
    finiteSetProjection F G T x i = atPlace F G i x := rfl

theorem finiteSetProjection_insertion (y : ∀ i : T, PlaceGroupPoints F G i) :
    finiteSetProjection F G T (finiteSetInsertion F G T y) = y := by
  funext i
  rw [finiteSetProjection_apply, atPlace_finiteSetInsertion_of_mem F G T y i.property]

/-- The adelic points whose components at the places of `T` are the identity. -/
def awayKernel : Subgroup (AdelicGroupPoints F G) where
  carrier := {x | ∀ i ∈ T, atPlace F G i x = 1}
  one_mem' i _ := map_one (atPlace F G i)
  mul_mem' hx hy i hi := by rw [map_mul, hx i hi, hy i hi, mul_one]
  inv_mem' hx i hi := by rw [map_inv, hx i hi, inv_one]

omit [IsAffine G.X.left] in
theorem mem_awayKernel (x : AdelicGroupPoints F G) :
    x ∈ awayKernel F G T ↔ ∀ i ∈ T, atPlace F G i x = 1 := Iff.rfl

omit [IsAffine G.X.left] in
theorem mem_awayKernel_iff_projection (x : AdelicGroupPoints F G) :
    x ∈ awayKernel F G T ↔ finiteSetProjection F G T x = 1 := by
  rw [mem_awayKernel]
  constructor
  · intro h
    funext i
    exact h i i.property
  · intro h i hi
    exact congrFun h ⟨i, hi⟩

theorem isClosed_awayKernel : IsClosed (awayKernel F G T : Set (AdelicGroupPoints F G)) := by
  have : (awayKernel F G T : Set (AdelicGroupPoints F G)) =
      ⋂ i ∈ T, (atPlace F G i) ⁻¹' {1} := by
    ext x
    simp [mem_awayKernel]
  rw [this]
  exact isClosed_biInter fun i _ => isClosed_singleton.preimage (atPlace F G i).continuous

theorem commute_finiteSetInsertion (y : ∀ i : T, PlaceGroupPoints F G i)
    (x : awayKernel F G T) : Commute (finiteSetInsertion F G T y) (x : AdelicGroupPoints F G) := by
  change _ * _ = _ * _
  apply ext_atPlace F G
  intro j
  simp only [map_mul]
  by_cases h : j ∈ T
  · rw [x.property j h, mul_one, one_mul]
  · rw [atPlace_finiteSetInsertion_of_not_mem F G T y h, mul_one, one_mul]

/-- The decomposition `G(𝔸_F) = Π_{i ∈ T} G(F_i) × G(𝔸_F)^T`. -/
def finiteSetDecomposition :
    ((∀ i : T, PlaceGroupPoints F G i) × awayKernel F G T) ≃ₜ* AdelicGroupPoints F G :=
  splitMulHomeomorph (finiteSetProjection F G T) (finiteSetInsertion F G T) (awayKernel F G T)
    (finiteSetProjection_insertion F G T) (mem_awayKernel_iff_projection F G T)
    (commute_finiteSetInsertion F G T)

theorem finiteSetDecomposition_apply
    (a : (∀ i : T, PlaceGroupPoints F G i) × awayKernel F G T) :
    finiteSetDecomposition F G T a = finiteSetInsertion F G T a.1 * (a.2 : AdelicGroupPoints F G) :=
  rfl

theorem atPlace_finiteSetDecomposition_of_mem
    (a : (∀ i : T, PlaceGroupPoints F G i) × awayKernel F G T) {j : Place F} (h : j ∈ T) :
    atPlace F G j (finiteSetDecomposition F G T a) = a.1 ⟨j, h⟩ := by
  rw [finiteSetDecomposition_apply, map_mul, atPlace_finiteSetInsertion_of_mem F G T _ h,
    a.2.property j h, mul_one]

theorem atPlace_finiteSetDecomposition_of_not_mem
    (a : (∀ i : T, PlaceGroupPoints F G i) × awayKernel F G T) {j : Place F} (h : j ∉ T) :
    atPlace F G j (finiteSetDecomposition F G T a) = atPlace F G j (a.2 : AdelicGroupPoints F G) := by
  rw [finiteSetDecomposition_apply, map_mul, atPlace_finiteSetInsertion_of_not_mem F G T _ h,
    one_mul]

theorem finiteSetDecomposition_symm_fst (x : AdelicGroupPoints F G) (i : T) :
    ((finiteSetDecomposition F G T).symm x).1 i = atPlace F G i x := rfl

theorem atPlace_finiteSetDecomposition_symm_snd_of_not_mem (x : AdelicGroupPoints F G)
    {j : Place F} (h : j ∉ T) :
    atPlace F G j (((finiteSetDecomposition F G T).symm x).2 : AdelicGroupPoints F G) =
      atPlace F G j x := by
  have hx := atPlace_finiteSetDecomposition_of_not_mem F G T
    ((finiteSetDecomposition F G T).symm x) h
  rw [ContinuousMulEquiv.apply_symm_apply] at hx
  exact hx.symm

section Functorial

variable {G} {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffine H.X.left] (f : G ⟶ H)

/-- The local point maps of `f` at the places of `T`. -/
def finiteSetLocalMap :
    (∀ i : T, PlaceGroupPoints F G i) →* (∀ i : T, PlaceGroupPoints F H i) where
  toFun y i := G.affinePointsTarget f (placeCompletion F i) (y i)
  map_one' := funext fun i => map_one (G.affinePointsTarget f (placeCompletion F i))
  map_mul' _ _ := funext fun i => map_mul (G.affinePointsTarget f (placeCompletion F i)) _ _

omit [IsAffine G.X.left] [IsAffine H.X.left] in
@[simp] theorem finiteSetLocalMap_apply (y : ∀ i : T, PlaceGroupPoints F G i) (i : T) :
    finiteSetLocalMap F T f y i = G.affinePointsTarget f (placeCompletion F i) (y i) := rfl

theorem map_finiteSetInsertion (y : ∀ i : T, PlaceGroupPoints F G i) :
    map F G H f (finiteSetInsertion F G T y) =
      finiteSetInsertion F H T (finiteSetLocalMap F T f y) := by
  apply ext_atPlace F H
  intro j
  rw [atPlace_map]
  by_cases h : j ∈ T
  · rw [atPlace_finiteSetInsertion_of_mem F G T y h, atPlace_finiteSetInsertion_of_mem F H T _ h]
    rfl
  · rw [atPlace_finiteSetInsertion_of_not_mem F G T y h,
      atPlace_finiteSetInsertion_of_not_mem F H T _ h, map_one]

omit [IsAffine G.X.left] [IsAffine H.X.left] in
theorem map_mem_awayKernel {x : AdelicGroupPoints F G} (hx : x ∈ awayKernel F G T) :
    map F G H f x ∈ awayKernel F H T := by
  intro i hi
  rw [atPlace_map, hx i hi, map_one]

/-- The restriction of `map f` to the away subgroups. -/
def awayKernelMap : awayKernel F G T →* awayKernel F H T where
  toFun x := ⟨map F G H f x, map_mem_awayKernel F T f x.property⟩
  map_one' := Subtype.ext (map_one (map F G H f))
  map_mul' x y := Subtype.ext (map_mul (map F G H f) (x : AdelicGroupPoints F G) y)

omit [IsAffine G.X.left] [IsAffine H.X.left] in
@[simp] theorem awayKernelMap_coe (x : awayKernel F G T) :
    (awayKernelMap F T f x : AdelicGroupPoints F H) = map F G H f x := rfl

theorem map_finiteSetDecomposition
    (a : (∀ i : T, PlaceGroupPoints F G i) × awayKernel F G T) :
    map F G H f (finiteSetDecomposition F G T a) =
      finiteSetDecomposition F H T (finiteSetLocalMap F T f a.1, awayKernelMap F T f a.2) := by
  rw [finiteSetDecomposition_apply, finiteSetDecomposition_apply, map_mul,
    map_finiteSetInsertion]
  rfl

end Functorial

end AdelicGroupPoints

end Langlands.Global
