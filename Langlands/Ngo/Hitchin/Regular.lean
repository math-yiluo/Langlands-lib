import Langlands.Ngo.Hitchin.Higgs
import Langlands.Ngo.Hitchin.Cameral
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! # The open of everywhere regular Higgs fields

The openness construction of Ngô, Proposition 4.3.3, for an invariant open
of the coefficient scheme. The test is made on the whole curve fibre.
-/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme

namespace Langlands.Ngo.Hitchin
namespace HiggsPair

variable {Y Y' : Scheme.{u}} (G : GroupScheme Y) {V : Over Y} [ModObj G.X V]
  (U : V.left.Opens)

/-- The action and second projection have the same inverse image of `U`. -/
def StableOpen : Prop :=
  γ[G.X, V].left ⁻¹ᵁ U = (snd G.X V).left ⁻¹ᵁ U

variable {G} {P Q : HiggsPair G V}

theorem StableOpen.on_points (h : StableOpen G U) {Z : Over Y}
    (g : Z ⟶ G.X) (x : Z ⟶ V) (z : Z.left) :
    (g • x).left z ∈ U ↔ x.left z ∈ U := by
  change (lift g x).left z ∈ γ[G.X, V].left ⁻¹ᵁ U ↔ _
  rw [show γ[G.X, V].left ⁻¹ᵁ U = _ from h]
  change (lift g x ≫ snd G.X V).left z ∈ U ↔ _
  rw [lift_snd]

open CategoryTheory.Limits in
theorem StableOpen.pullback (h : StableOpen G U) (b : Y' ⟶ Y) :
    StableOpen ((baseChange b).obj G) (V := (Over.pullback b).obj V)
      (pullback.fst V.hom b ⁻¹ᵁ U) := by
  let F := Over.pullback b
  let comparison := Functor.LaxMonoidal.μ F G.X V
  change (comparison ≫ F.map γ[G.X, V]).left ⁻¹ᵁ pullback.fst V.hom b ⁻¹ᵁ U =
    (snd (F.obj G.X) (F.obj V)).left ⁻¹ᵁ pullback.fst V.hom b ⁻¹ᵁ U
  have eq : (F.map γ[G.X, V]).left ≫ pullback.fst V.hom b =
      pullback.fst (G.X ⊗ V).hom b ≫ γ[G.X, V].left := by simp [F]
  rw [Over.comp_left, ← Scheme.Hom.comp_preimage, Category.assoc, eq, Scheme.Hom.comp_preimage,
    Scheme.Hom.comp_preimage, show γ[G.X, V].left ⁻¹ᵁ U = _ from h,
    ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage,
    Category.assoc]
  exact congrArg (fun f => f ⁻¹ᵁ U) (Over.μ_pullback_left_fst_snd G.X V)

/-- Image of the good locus on the bundle under its fppf projection. -/
def fieldOpen (P : HiggsPair G V) : Y.Opens :=
  ⟨P.bundle.X.hom '' (P.fieldMap.hom.left ⁻¹ᵁ U : Set P.bundle.X.left),
    P.bundle.X.hom.isOpenMap _ (P.fieldMap.hom.left ⁻¹ᵁ U).isOpen⟩

theorem fieldOpen_le (e : P ⟶ Q) : P.fieldOpen U ≤ Q.fieldOpen U := by
  rintro _ ⟨p, hp, rfl⟩
  refine ⟨e.bundleMap.iso.hom.left p, ?_, ?_⟩
  · change (e.bundleMap.iso.hom ≫ Q.fieldMap.hom).left p ∈ U
    rw [e.comm]
    exact hp
  · rw [← Scheme.Hom.comp_apply, Over.w]

theorem fieldOpen_eq (e : P ⟶ Q) : P.fieldOpen U = Q.fieldOpen U :=
  le_antisymm (fieldOpen_le U e) (fieldOpen_le U (inv e))

/-- Stability makes the preimage saturated, including for points with
nontrivial residue field extensions. -/
theorem mem_fieldOpen_iff (h : StableOpen G U) (P : HiggsPair G V) (p : P.bundle.X.left) :
    P.bundle.X.hom p ∈ P.fieldOpen U ↔ P.fieldMap.hom.left p ∈ U := by
  refine ⟨?_, fun hp => ⟨p, hp, rfl⟩⟩
  rintro ⟨q, hq, he⟩
  obtain ⟨z, hz, hz'⟩ := Scheme.exists_preimage_of_isPullback
    (IsPullback.of_hasPullback P.bundle.X.hom P.bundle.X.hom) q p he
  obtain ⟨g, hg, _⟩ := P.bundle.simplyTransitive (fst P.bundle.X P.bundle.X)
    (snd P.bundle.X P.bundle.X)
  have eq := h.on_points U g (fst P.bundle.X P.bundle.X ≫ P.fieldMap.hom) z
  rw [← P.fieldMap.equivariant, hg] at eq
  change P.fieldMap.hom.left (Limits.pullback.snd P.bundle.X.hom P.bundle.X.hom z) ∈ U ↔
    P.fieldMap.hom.left (Limits.pullback.fst P.bundle.X.hom P.bundle.X.hom z) ∈ U at eq
  rw [hz, hz'] at eq
  exact eq.mpr hq

open CategoryTheory.Limits in
theorem fieldOpen_pullback (P : HiggsPair G V) (b : Y' ⟶ Y) :
    (P.pullback b).fieldOpen (pullback.fst V.hom b ⁻¹ᵁ U) = b ⁻¹ᵁ P.fieldOpen U := by
  have eq : ((Over.pullback b).map P.fieldMap.hom).left ≫ pullback.fst V.hom b =
      pullback.fst P.bundle.X.hom b ≫ P.fieldMap.hom.left := by simp
  apply TopologicalSpace.Opens.ext
  change pullback.snd P.bundle.X.hom b ''
    (((Over.pullback b).map P.fieldMap.hom).left ⁻¹ᵁ pullback.fst V.hom b ⁻¹ᵁ U :
      Set ((Over.pullback b).obj P.bundle.X).left) = _
  rw [← Scheme.Hom.comp_preimage, eq]
  exact Scheme.image_preimage_eq_of_isPullback (IsPullback.of_hasPullback P.bundle.X.hom b)
    (P.fieldMap.hom.left ⁻¹ᵁ U)

/-- All points of the base lie in the descended open exactly when the field
factors through the specified open subscheme. -/
theorem fieldOpen_all_iff (h : StableOpen G U) (P : HiggsPair G V) :
    (∀ y : Y, y ∈ P.fieldOpen U) ↔
      ∃ ψ : P.bundle.X.left ⟶ U.toScheme, ψ ≫ U.ι = P.fieldMap.hom.left := by
  constructor
  · intro hall
    have hr : Set.range P.fieldMap.hom.left ⊆ Set.range U.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨p, rfl⟩
      exact (mem_fieldOpen_iff U h P p).mp (hall _)
    exact ⟨IsOpenImmersion.lift U.ι _ hr, IsOpenImmersion.lift_fac _ _ _⟩
  · rintro ⟨ψ, hψ⟩ y
    obtain ⟨p, rfl⟩ := P.bundle.X.hom.surjective y
    rw [mem_fieldOpen_iff U h, ← hψ, Scheme.Hom.comp_apply]
    exact (ψ p).property

end HiggsPair

open scoped HiggsPair
open CategoryTheory.Limits

variable {B : Scheme.{u}} (X : Over B) [IsProper X.hom] {S S' : Over B}

/-- Parameters whose whole curve fibre lies in `W`. -/
def everywhereOpen (W : (family X S).left.Opens) : S.left.Opens :=
  ⟨(projection X S '' (W : Set (family X S).left)ᶜ)ᶜ,
    ((projection X S).isClosedMap _ W.isOpen.isClosed_compl).isOpen_compl⟩

theorem mem_everywhereOpen (W : (family X S).left.Opens) (s : S.left) :
    s ∈ everywhereOpen X W ↔
      ∀ y : (family X S).left, projection X S y = s → y ∈ W := by
  change (¬ ∃ y, y ∉ W ∧ projection X S y = s) ↔ _
  exact ⟨fun h y hy => by_contra fun hn => h ⟨y, hn, hy⟩,
    fun h ⟨y, hn, hy⟩ => hn (h y hy)⟩

theorem everywhereOpen_pullback (W : (family X S).left.Opens) (f : S' ⟶ S) :
    everywhereOpen X (((Over.pullback X.hom).map f).left ⁻¹ᵁ W) =
      f.left ⁻¹ᵁ everywhereOpen X W := by
  apply TopologicalSpace.Opens.ext
  exact congrArg (fun A : Set S'.left => Aᶜ)
    (Scheme.image_preimage_eq_of_isPullback (family_isPullback X f) (W : Set (family X S).left)ᶜ)

variable {G : GroupScheme X.left} {V : Over X.left} [ModObj G.X V] (U : V.left.Opens)

/-- The inverse image in a test scheme of the open of everywhere regular pairs,
when `U` is the regular open in the twisted Lie bundle. -/
def regularLocus (P : Higgs X G V S) : S.left.Opens :=
  everywhereOpen X (P.fieldOpen (pullback.fst V.hom (family X S).hom ⁻¹ᵁ U))

theorem regularLocus_eq {P Q : Higgs X G V S} (e : P ⟶ Q) :
    regularLocus X U P = regularLocus X U Q := by
  unfold regularLocus
  rw [HiggsPair.fieldOpen_eq _ e]

theorem mem_regularLocus (h : HiggsPair.StableOpen G U) (P : Higgs X G V S) (s : S.left) :
    s ∈ regularLocus X U P ↔ ∀ p : P.bundle.X.left,
      projection X S (P.bundle.X.hom p) = s →
        pullback.fst V.hom (family X S).hom (P.fieldMap.hom.left p) ∈ U := by
  unfold regularLocus
  rw [mem_everywhereOpen]
  have he := HiggsPair.mem_fieldOpen_iff _ (h.pullback U (family X S).hom) P
  constructor
  · exact fun hs p hp => (he p).mp (hs _ hp)
  · intro hs y hy
    obtain ⟨p, rfl⟩ := P.bundle.X.hom.surjective y
    exact (he p).mpr (hs p hy)

/-- Compute the test after any change of parameters directly on the pulled-back pair. -/
theorem regularLocus_pullback (P : Higgs X G V S) (f : S' ⟶ S) :
    let b := ((Over.pullback X.hom).map f).left
    let W := (Over.pullback (family X S).hom).obj V
    let U' := pullback.fst V.hom (family X S).hom ⁻¹ᵁ U
    everywhereOpen X ((P.pullback b).fieldOpen (pullback.fst W.hom b ⁻¹ᵁ U')) =
      f.left ⁻¹ᵁ regularLocus X U P := by
  dsimp only
  rw [HiggsPair.fieldOpen_pullback, everywhereOpen_pullback]
  rfl

/-- A map of parameter schemes factors through the open if and only if
the pulled-back field factors through the corresponding open in its target. -/
theorem factors_regularLocus_iff (h : HiggsPair.StableOpen G U) (P : Higgs X G V S)
    (f : S' ⟶ S) :
    let b := ((Over.pullback X.hom).map f).left
    let W := (Over.pullback (family X S).hom).obj V
    let U' := pullback.fst W.hom b ⁻¹ᵁ pullback.fst V.hom (family X S).hom ⁻¹ᵁ U
    (∃ g : S'.left ⟶ (regularLocus X U P).toScheme, g ≫ (regularLocus X U P).ι = f.left) ↔
      ∃ ψ : (P.pullback b).bundle.X.left ⟶ U'.toScheme, ψ ≫ U'.ι = (P.pullback b).fieldMap.hom.left := by
  intro b W U'
  have stable := (h.pullback U (family X S).hom).pullback _ b
  refine Iff.trans ?_ (HiggsPair.fieldOpen_all_iff U' stable (P.pullback b))
  have he : everywhereOpen X ((P.pullback b).fieldOpen U') = f.left ⁻¹ᵁ regularLocus X U P :=
    regularLocus_pullback X U P f
  constructor
  · rintro ⟨g, hg⟩ y
    have hy : projection X S' y ∈ everywhereOpen X ((P.pullback b).fieldOpen U') := by
      rw [he, ← hg]
      exact (g (projection X S' y)).property
    exact (mem_everywhereOpen X _ _).mp hy y rfl
  · intro hall
    have hr : Set.range f.left ⊆ Set.range (regularLocus X U P).ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨s, rfl⟩
      change s ∈ f.left ⁻¹ᵁ regularLocus X U P
      rw [← he, mem_everywhereOpen]
      exact fun y _ => hall y
    exact ⟨IsOpenImmersion.lift _ f.left hr, IsOpenImmersion.lift_fac _ _ _⟩

end Langlands.Ngo.Hitchin
