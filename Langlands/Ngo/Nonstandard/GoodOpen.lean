import Langlands.Ngo.Nonstandard.Boundary
import Langlands.Geometry.Perverse.OpenIntermediateProof
import Langlands.Geometry.Perverse.NonzeroLocus
import Langlands.Geometry.Perverse.GeometricBoundsProof
import WeilConjectures.CategoryTheory.Triangulated.TStructure.ShortExact
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-! # From full support to comparison on the good open -/

noncomputable section
set_option autoImplicit false

universe u v

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Obj

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse

attribute [local instance 30000] adicDerived

variable {ℓ : ℕ} [Fact ℓ.Prime] {X U : Scheme.{u}}

/-- Each simple perverse subquotient has support the entire space. -/
def FullSupportFactors (K : Heart ℓ X) : Prop :=
  OnSimpleSubquotients (fun S => closedSupport ℓ S.obj = Set.univ) K

theorem survives_open_of_full_support [TopologicalSpace.NoetherianSpace U] [Nonempty U]
    (j : U ⟶ X) [IsOpenImmersion j] (h : PreservesHeart ℓ j) (K : Heart ℓ X)
    (hK : closedSupport ℓ K.obj = Set.univ) : ¬ IsZero ((restrictHeart ℓ j h).obj K) := by
  intro hz
  apply (nonzeroLocus_meets_iff ℓ j K.obj).mp _ ((isZero_heart_iff ℓ _).mp hz)
  apply (closure_inter_open_nonempty_iff j.isOpenEmbedding.isOpen_range).mp
  change (closedSupport ℓ K.obj ∩ Set.range j.base).Nonempty
  rw [hK, Set.univ_inter]
  exact Set.range_nonempty _

section FiniteType

variable (F : Type u) [Field F] (hF : IsFiniteOrGeometric F) (hne : ringChar F ≠ ℓ)
    (a : X ⟶ Spec (.of F)) [LocallyOfFiniteType a] [QuasiCompact a]
    (j : U ⟶ X) [IsOpenImmersion j] (h : PreservesHeart ℓ j) {K L : Heart ℓ X}

include hF hne a

set_option maxHeartbeats 1000000 in
theorem FullSupportFactors.noBoundarySubquotients [Nonempty U]
    (len : LengthInduction (Heart ℓ X)) (hK : FullSupportFactors K) :
    NoBoundarySubquotients (restrictHeart ℓ j h) K := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian a
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace a
  have : IsNoetherian X := ⟨⟩
  have : TopologicalSpace.NoetherianSpace U := j.isOpenEmbedding.isInducing.noetherianSpace
  have : QuasiCompact j := ⟨fun _ _ _ ↦ TopologicalSpace.NoetherianSpace.isCompact _⟩
  let := abelianMiddle F hF ℓ hne X a
  let := abelianMiddle F hF ℓ hne U (j ≫ a)
  obtain ⟨_, _, _, _, _, _, r, _⟩ := openIntermediate F hF ℓ hne X U a j
  have := r.isLeftAdjoint
  apply noBoundarySubquotients_of_simple len
  intro A S i p hi hp hs
  exact survives_open_of_full_support j h S (hK A S i p hi hp hs)

set_option maxHeartbeats 1000000 in
theorem iso_on_good_open (hK : NoBoundarySubquotients (restrictHeart ℓ j h) K)
    (hL : NoBoundarySubquotients (restrictHeart ℓ j h) L)
    (e : (restrictHeart ℓ j h).obj K ≅ (restrictHeart ℓ j h).obj L) : Nonempty (K ≅ L) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian a
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace a
  have : IsNoetherian X := ⟨⟩
  have : TopologicalSpace.NoetherianSpace U := j.isOpenEmbedding.isInducing.noetherianSpace
  have : QuasiCompact j := ⟨fun _ _ _ ↦ TopologicalSpace.NoetherianSpace.isCompact _⟩
  let := abelianMiddle F hF ℓ hne X a
  let := abelianMiddle F hF ℓ hne U (j ≫ a)
  obtain ⟨_, I, hI, _, _, l, r, _⟩ := openIntermediate F hF ℓ hne X U a j
  have := l.isRightAdjoint
  have := r.isLeftAdjoint
  exact iso_of_restriction hI hK hL e

end FiniteType

section Pullback

variable [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace U]
    (p : U ⟶ X) (hp : PreservesHeart ℓ p)

local instance restrictAdditive : (restrictHeart ℓ p hp).Additive where
  map_add := by
    intro K L f g
    apply ObjectProperty.hom_ext
    exact (pull ℓ p).map_add (f := f.hom) (g := g.hom)

set_option maxHeartbeats 1000000 in
theorem shortExact_restrictHeart (hX : HasMiddleCut ℓ X 0) (hU : HasMiddleCut ℓ U 0)
    (S : ShortComplex (Heart ℓ X)) (hs : S.ShortExact) :
    (S.map (restrictHeart ℓ p hp)).ShortExact := by
  let t := middleTStructure ℓ X hX
  let s := middleTStructure ℓ U hU
  let _ : t.Heart (Heart ℓ X) := t.hasHeartFullSubcategory
  let _ : s.Heart (Heart ℓ U) := s.hasHeartFullSubcategory
  obtain ⟨δ, hd⟩ := (t.shortExact_iff_exists_distTriang (H := Heart ℓ X) S).mp hs
  apply (s.shortExact_iff_exists_distTriang (H := Heart ℓ U) _).mpr
  have hd' := (pull ℓ p).map_distinguished _ hd
  exact ⟨(pull ℓ p).map δ ≫ ((pull ℓ p).commShiftIso (1 : ℤ)).hom.app S.X₁.obj, hd'⟩

set_option maxHeartbeats 1000000 in
theorem mono_epi_restrictHeart (hX : HasMiddleCut ℓ X 0) (hU : HasMiddleCut ℓ U 0) :
    (restrictHeart ℓ p hp).PreservesMonomorphisms ∧
    (restrictHeart ℓ p hp).PreservesEpimorphisms := by
  let : Abelian (Heart ℓ X) := (middleTStructure ℓ X hX).abelianHeartFullSubcategory
  have he := shortExact_restrictHeart p hp hX hU
  constructor <;> constructor
  · intro A B f hf
    exact (he _ { exact := ShortComplex.exact_cokernel f }).mono_f
  · intro A B f hf
    exact (he _ { exact := ShortComplex.exact_kernel f }).epi_g

omit [TopologicalSpace.NoetherianSpace X] in
theorem isZero_restrictHeart_iff (K : Heart ℓ X) :
    IsZero ((restrictHeart ℓ p hp).obj K) ↔
    ∀ (y : U) (q : ℤ), IsZero ((stalk ℓ X (p y) q).obj K.obj) := by
  rw [isZero_heart_iff, isZero_iff_stalks]
  exact forall_congr' fun y => forall_congr' fun q => (stalkZero_pull_iff ℓ p K.obj y q).symm

end Pullback

section Cover

variable {ι : Type v} {Y V : ι → Scheme.{u}}
    (j : U ⟶ X) (h : PreservesHeart ℓ j)
    (p : ∀ i, Y i ⟶ X) (hp : ∀ i, PreservesHeart ℓ (p i))
    (r : ∀ i, V i ⟶ Y i) (hr : ∀ i, PreservesHeart ℓ (r i))
    (cover : ∀ x : X, ∃ i, x ∈ Set.range (p i).base)
    (hmaps : ∀ i (v : V i), p i (r i v) ∈ Set.range j.base)
    {K L : Heart ℓ X}

include cover hmaps

set_option maxHeartbeats 1500000 in
/-- Vanishing on the open can be tested after pullback to smaller opens
in a jointly surjective family. No cartesian square is required. -/
theorem noBoundarySubquotients_of_cover
    [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace U]
    [∀ i, TopologicalSpace.NoetherianSpace (Y i)]
    [∀ i, TopologicalSpace.NoetherianSpace (V i)]
    (hX : HasMiddleCut ℓ X 0) (hY : ∀ i, HasMiddleCut ℓ (Y i) 0)
    (hK : ∀ i, NoBoundarySubquotients (restrictHeart ℓ (r i) (hr i))
      ((restrictHeart ℓ (p i) (hp i)).obj K)) :
    NoBoundarySubquotients (restrictHeart ℓ j h) K := by
  have : ∀ i, (restrictHeart ℓ (p i) (hp i)).PreservesMonomorphisms :=
    fun i => (mono_epi_restrictHeart (p i) (hp i) hX (hY i)).1
  have : ∀ i, (restrictHeart ℓ (p i) (hp i)).PreservesEpimorphisms :=
    fun i => (mono_epi_restrictHeart (p i) (hp i) hX (hY i)).2
  refine NoBoundarySubquotients.descend (fun i => restrictHeart ℓ (p i) (hp i))
    (fun i => restrictHeart ℓ (r i) (hr i)) ?_ ?_ hK
  · intro B hz
    rw [isZero_heart_iff, isZero_iff_stalks]
    intro x q
    obtain ⟨i, y, rfl⟩ := cover x
    exact (isZero_restrictHeart_iff (p i) (hp i) B).mp (hz i) y q
  · intro B hz i
    apply (isZero_restrictHeart_iff (r i) (hr i) _).mpr
    intro v q
    apply (stalkZero_pull_iff ℓ (p i) B.obj (r i v) q).mp
    obtain ⟨u, hu⟩ := hmaps i v
    change j u = p i (r i v) at hu
    rw [← hu]
    exact (isZero_restrictHeart_iff j h B).mp hz u q

variable [IsOpenImmersion j] [∀ i, IsOpenImmersion (r i)]
    [∀ i, Nonempty (V i)]
    (F E : Type u) [Field F] [Field E] (hF : IsFiniteOrGeometric F)
    (hE : IsFiniteOrGeometric E) (hne : ringChar F ≠ ℓ) (hne' : ringChar E ≠ ℓ)
    (a : X ⟶ Spec (.of F)) [LocallyOfFiniteType a] [QuasiCompact a]
    (b : ∀ i, Y i ⟶ Spec (.of E)) [∀ i, LocallyOfFiniteType (b i)] [∀ i, QuasiCompact (b i)]
    (len : ∀ i, LengthInduction (Heart ℓ (Y i)))

include hF hE hne hne' a b len

set_option maxHeartbeats 2000000 in
theorem noBoundarySubquotients_of_full_support_cover
    (hK : ∀ i, FullSupportFactors ((restrictHeart ℓ (p i) (hp i)).obj K)) :
    NoBoundarySubquotients (restrictHeart ℓ j h) K := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian a
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace a
  have : IsNoetherian X := ⟨⟩
  have : TopologicalSpace.NoetherianSpace U := j.isOpenEmbedding.isInducing.noetherianSpace
  have : ∀ i, IsNoetherian (Y i) := by
    intro i
    have : IsLocallyNoetherian (Y i) := LocallyOfFiniteType.isLocallyNoetherian (b i)
    have : CompactSpace (Y i) := QuasiCompact.compactSpace_of_compactSpace (b i)
    exact ⟨⟩
  have : ∀ i, TopologicalSpace.NoetherianSpace (V i) :=
    fun i => (r i).isOpenEmbedding.isInducing.noetherianSpace
  have hr : ∀ i, PreservesHeart ℓ (r i) := by
    intro i
    obtain ⟨hi, _⟩ := openIntermediate E hE ℓ hne' (Y i) (V i) (b i) (r i)
    exact hi
  apply noBoundarySubquotients_of_cover j h p hp r hr cover hmaps
    (hasMiddleCut F hF ℓ hne X a 0) (fun i => hasMiddleCut E hE ℓ hne' (Y i) (b i) 0)
  intro i
  exact (hK i).noBoundarySubquotients E hE hne' (b i) (r i) (hr i) (len i)

/-- Apply full support on the covering spaces. An isomorphism on `U` then suffices
on `X` itself, even if the cover is defined over a different field. -/
theorem iso_on_good_open_of_cover
    (hK : ∀ i, FullSupportFactors ((restrictHeart ℓ (p i) (hp i)).obj K))
    (hL : ∀ i, FullSupportFactors ((restrictHeart ℓ (p i) (hp i)).obj L))
    (e : (restrictHeart ℓ j h).obj K ≅ (restrictHeart ℓ j h).obj L) :
    Nonempty (K ≅ L) :=
  iso_on_good_open F hF hne a j h
    (noBoundarySubquotients_of_full_support_cover j h p hp r cover hmaps F E hF hE hne hne' a b len hK)
    (noBoundarySubquotients_of_full_support_cover j h p hp r cover hmaps F E hF hE hne hne' a b len hL) e

end Cover

end Langlands.Ngo.Nonstandard
