import Langlands.Ngo.Nonstandard.SupportPartition
import Langlands.Geometry.Perverse.ClosedImageProof
import Langlands.Geometry.Perverse.OrdinaryBoundsProof

/-! # Concentration of the support rows away from strict supersets -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open scoped CategoryTheory.Obj ENat

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support

attribute [local instance 30000] adicDerived

section Vanishing
variable {E D : Type*} [Category* E] [Category* D] [Abelian E] [Preadditive D]

/-- For a split object of finite length, vanishing after an additive functor
can be tested on simple subobjects, without exactness of the functor. -/
theorem SplitSubobjects.map_isZero (F : E ⥤ D) (hf : F.Additive) {A : E}
    (sp : SplitSubobjects A) (len : LengthInduction E)
    (test : ∀ (T : E) (_ : Simple T) (i : T ⟶ A), Mono i → IsZero (F.obj T)) :
    IsZero (F.obj A) := by
  refine len (fun X => ∀ i : X ⟶ A, Mono i → IsZero (F.obj X))
    (fun _ hz _ _ => F.map_isZero hz) test ?_ ?_ A (𝟙 _) inferInstance
  · intro X Y u hx i hi
    exact (hx (u.hom ≫ i) inferInstance).of_iso (F.mapIso u.symm)
  · intro S hs h₁ h₃ i hi
    have := hs.mono_f
    have := (sp.of_mono i) _ S.f inferInstance
    let s := ShortComplex.Splitting.ofExactOfRetraction S hs.exact
      (retraction S.f) (IsSplitMono.id _) hs.epi_g
    have : Mono s.s := mono_of_mono_fac s.s_g
    have hL := h₁ (S.f ≫ i) inferInstance
    have hR := h₃ (s.s ≫ i) inferInstance
    apply (IsZero.iff_id_eq_zero _).mpr
    rw [← F.map_id, ← s.id, F.map_add, F.map_comp, F.map_comp,
      hL.eq_zero_of_src (F.map S.f), hR.eq_zero_of_src (F.map s.s), comp_zero, comp_zero, add_zero]

end Vanishing

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}} [TopologicalSpace.NoetherianSpace X]
    {h : HasMiddleCut ℓ X 0} {A C : Db ℓ X} {Z : Set X} {S : ℤ → Heart ℓ X}
    {s : ∀ n, Retract (S n) ((perverseCohomology ℓ X h n).obj C)}
    {K : Type u} [Field K]

/-- The support of each degree of the summand is contained in its label. -/
theorem IsSupportSummand.closedSupport_subset (hs : IsSupportSummand h C Z S s)
    (len : LengthInduction (Heart ℓ X)) (degrees : SplitPerverseDegrees ℓ h A)
    (c : Retract C A) (hc : IsClosed Z) (n : ℤ) : closedSupport ℓ (S n).obj ⊆ Z := by
  let : Abelian (Heart ℓ X) := (middleTStructure ℓ X h).abelianHeartFullSubcategory
  refine closure_minimal ?_ hc
  rintro x ⟨q, hx⟩
  by_contra hn
  apply hx
  have hsp := (splitSubobjects_of_degrees len degrees c n).of_mono (s n).i
  refine hsp.map_isZero ((heart ℓ X).ι ⋙ stalk ℓ X x q) ?_ len ?_
  · constructor
    intro K L f g
    exact (stalk ℓ X x q).map_add (f := f.hom) (g := g.hom)
  intro T ht i hi
  let : Simple T := ht
  have he := (hs n).of_mono i
  by_contra hT
  exact hn (he ▸ (show x ∈ closedSupport ℓ T.obj from subset_closure ⟨q, hT⟩))

/-- A perverse object supported on a closed set of dimension `z` has
ordinary stalks only in degree `-z` at its generic point. -/
theorem stalk_vanish_of_support (hne : ringChar K ≠ ℓ) (a : X ⟶ Spec (.of K))
    [LocallyOfFiniteType a] [QuasiCompact a] (T : Heart ℓ X)
    (ht : closedSupport ℓ T.obj ⊆ Z) {x : X} (hx : IsGenericPoint x Z)
    {z : ℕ} (hd : topologicalKrullDim Z = (z : ℕ∞)) (m : ℤ) (hm : m ≠ -(z : ℤ)) :
    IsZero ((stalk ℓ X x m).obj T.obj) := by
  have he : closure ({x} : Set X) = Z := hx
  rcases hm.lt_or_gt with hlt | hgt
  · let I := Scheme.IdealSheafData.vanishingIdeal (⟨Z, hx.isClosed⟩ : TopologicalSpace.Closeds X)
    let i := I.subschemeι
    have hr : Set.range i.base = Z := by
      rw [show i = I.subschemeι from rfl, I.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
      rfl
    have : TopologicalSpace.NoetherianSpace I.subscheme := i.isClosedEmbedding.isInducing.noetherianSpace
    have hdim : topologicalKrullDim I.subscheme ≤ (z : ℕ∞) := by
      rw [i.isClosedEmbedding.isEmbedding.topologicalKrullDim_eq_range]
      exact (show topologicalKrullDim (Set.range i.base) = (z : ℕ∞) by rw [hr, hd]).le
    obtain ⟨r, _, b, image⟩ := closedImage K ℓ hne X _ a i
    have := (image T.obj).mp (hr.symm ▸ ht)
    let e : T.obj ≅ (push ℓ i r).obj ((pull ℓ i).obj T.obj) :=
      asIso ((pullPush ℓ i r).unit.app T.obj)
    have hg := (b _ 0).2.mp ((ge ℓ X 0).prop_of_iso e T.property.2)
    have hge := ordinary_of_ge ℓ _ 0 z hdim hg
    obtain ⟨y, hy⟩ := show x ∈ Set.range i.base from hr.symm ▸ hx.mem
    rw [← hy]
    apply (isZero_stalk_pull_iff ℓ i T.obj y m).mpr
    exact (fiber ℓ _ _).map_isZero ((DerivedCategory.isGE_iff _ _).mp hge m (by omega))
  · by_contra hn
    obtain ⟨hm', hd'⟩ := T.property.1 x m hn
    rw [he, hd] at hd'
    have : z ≤ (0 - m).toNat := Nat.cast_le.mp hd'
    omega

/-- Away from the distinguished ordinary degree the only possible
contributions at the generic point come from strict supersets. -/
def ConcentratedRows (h : HasMiddleCut ℓ X 0) (C : Db ℓ X)
    (F : allSupports h C → ℤ → Heart ℓ X) (i : allSupports h C) (x : X) (z : ℕ) : Prop :=
  ∀ t, ¬ i < t → ∀ m : ℤ, m ≠ -(z : ℤ) → ∀ n,
    IsZero ((stalk ℓ X x m).obj (F t n).obj)

/-- This is the vanishing test in the support row filtration. -/
theorem concentratedRows_of_summands (hK : IsFiniteOrGeometric K) (hne : ringChar K ≠ ℓ)
    (a : X ⟶ Spec (.of K)) [LocallyOfFiniteType a] [QuasiCompact a]
    (degrees : SplitPerverseDegrees ℓ h A) (c : Retract C A)
    {F : allSupports h C → ℤ → Heart ℓ X}
    {u : ∀ t n, Retract (F t n) ((perverseCohomology ℓ X h n).obj C)}
    (hu : ∀ t, IsSupportSummand h C t.val (F t) (u t))
    {i : allSupports h C} {x : X} (hx : IsGenericPoint x i.val)
    {z : ℕ} (hd : topologicalKrullDim i.val = (z : ℕ∞)) : ConcentratedRows h C F i x z := by
  intro t hn m hm n
  have hc := (meetingSupports_generic hK hne a t).1
  have ht := (hu t).closedSupport_subset (finiteLength K hK ℓ hne X a) degrees c hc n
  by_cases hxt : x ∈ t.val
  · have hle : i ≤ t := (hx.mem_closed_set_iff hc).mp hxt
    have hti := hle.eq_of_not_lt hn
    subst t
    exact stalk_vanish_of_support hne a _ ht hx hd m hm
  · by_contra hnt
    exact hxt (ht (subset_closure ⟨m, hnt⟩))

end Langlands.Ngo.Nonstandard
