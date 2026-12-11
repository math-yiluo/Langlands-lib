import Langlands.Geometry.EtaleFirstLegFrobeniusContraction
import Langlands.Geometry.ModelFrobeniusStalkContraction
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Square
import WeilConjectures.TraceFormula.FrobeniusSupportedRestriction

/-! # The fixed locus of a Frobenius twist with étale first leg -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits IsLocalRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private def stalkMaximalIdealImage {T S : Scheme.{u}} (f : T ⟶ S) (x : T) :
    Ideal (T.presheaf.stalk x) :=
  (maximalIdeal (S.presheaf.stalk (f x))).map (f.stalkMap x).hom

private theorem stalkMaximalIdealImage_comp {T S R : Scheme.{u}} (f : T ⟶ S) (g : S ⟶ R)
    (x : T) :
    stalkMaximalIdealImage (f ≫ g) x =
      (stalkMaximalIdealImage g (f x)).map (f.stalkMap x).hom := by
  unfold stalkMaximalIdealImage
  rw [Scheme.Hom.stalkMap_comp, Ideal.map_map]
  rfl

private theorem rationalPoint_isOpenImmersion_of_isField
    {k : Type u} [Field k] {Y : Over (Spec (.of k))} [LocallyOfFiniteType Y.hom]
    [IsSeparated Y.hom] (y : RationalPoint Y)
    (hy : IsField (Y.left.presheaf.stalk (y.left (closedPoint k)))) :
    IsOpenImmersion y.left := by
  let a := closedPoint k
  let x := y.left a
  have hw : y.left ≫ Y.hom = 𝟙 (Spec (.of k)) := Over.w y
  let : IsClosedImmersion (y.left ≫ Y.hom) := by
    rw [hw]
    exact inferInstanceAs (IsClosedImmersion (𝟙 (Spec (.of k))))
  let : IsClosedImmersion y.left := IsClosedImmersion.of_comp y.left Y.hom
  let : Subsingleton (point k).left := inferInstanceAs (Subsingleton (Spec (.of k)))
  have hiso (b : (point k).left) : IsIso (y.left.stalkMap b) := by
    obtain rfl : b = a := Subsingleton.elim _ _
    have hinj : Function.Injective (y.left.stalkMap a).hom := by
      let := hy.toField
      exact RingHom.injective _
    exact (ConcreteCategory.isIso_iff_bijective (y.left.stalkMap a)).mpr
      ⟨hinj, y.left.stalkMap_surjective a⟩
  let : IsIso (y.left.stalkMap a) := hiso a
  let : IsIso (Y.hom.stalkMap x) := by
    apply (isIso_comp_right_iff (Y.hom.stalkMap x) (y.left.stalkMap a)).mp
    dsimp only [x]
    rw [← Scheme.Hom.stalkMap_comp]
    let stalkIso (f : Spec (.of k) ⟶ Spec (.of k)) := IsIso (f.stalkMap a)
    change stalkIso (y.left ≫ Y.hom)
    rw [hw]
    dsimp only [stalkIso]
    rw [Scheme.Hom.stalkMap_id]
    exact (Iso.refl ((Spec (.of k)).presheaf.stalk a)).isIso_hom
  have hqf : Y.hom.QuasiFiniteAt x :=
    RingHom.QuasiFinite.of_finite (asIso (Y.hom.stalkMap x)).commRingCatIsoToRingEquiv.finite
  have huniv : Y.hom ⁻¹' {Y.hom x} = Set.univ := by
    ext t
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    exact Subsingleton.elim _ _
  have hopen : IsOpenMap (Y.hom.fiberι (Y.hom x)) :=
    (IsOpen.isOpenMap_subtype_val (huniv ▸ isOpen_univ)).comp (Y.hom.fiberHomeo (Y.hom x)).isOpenMap
  have hx : IsOpen ({x} : Set Y.left) := by
    simpa only [Set.image_singleton, Scheme.Hom.fiberι_asFiber] using
      hopen _ (Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mp hqf)
  apply IsOpenImmersion.iff_isIso_stalkMap.mpr
  exact ⟨⟨y.left.isClosedEmbedding.isEmbedding, by
    rw [range_rationalPoint_left_base]
    have hda : (default : Spec (.of k)) = a := Subsingleton.elim _ _
    change IsOpen ({y.left (default : Spec (.of k))} : Set Y.left)
    rw [hda]
    exact hx⟩, hiso⟩

section FixedLocus

variable {k₀ k : Type u} [Field k₀] [Finite k₀] [Field k] [Algebra k₀ k] [IsAlgClosed k]
  {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
  {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  {X₀ : Scheme.{u}} {f₀ : X₀ ⟶ Spec (.of k₀)} {p : X.left ⟶ X₀} {Φ : X ⟶ X}
  {K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧}
  {c : Correspondence ℓ K} [Etale c.c₁.left] {d : c.C ⟶ X} {m : ℕ}

/-- In the fixed locus, étaleness of the first leg and the Frobenius square containment force
each local ring to be a field. -/
theorem Correspondence.FixedLocus.isField_stalk_of_etale_frobenius
    (hΦ : IsModelFrobenius Φ f₀ p) (hm : 1 ≤ m) (h₂ : c.c₂ = d ≫ frobeniusIterate Φ m)
    (F : c.FixedLocus) (x : F.F.left) : IsField (F.F.left.presheaf.stalk x) := by
  let i := F.ι.left
  have hlegs : i ≫ c.c₁.left = i ≫ c.c₂.left :=
    congrArg (fun f : F.F ⟶ X ↦ f.left) F.w
  have h₁ : stalkMaximalIdealImage c.c₁.left (i x) =
      maximalIdeal (c.C.left.presheaf.stalk (i x)) :=
    FormallyUnramified.map_maximalIdeal_stalkMap c.c₁.left (i x)
  have hi : stalkMaximalIdealImage i x = maximalIdeal (F.F.left.presheaf.stalk x) :=
    FormallyUnramified.map_maximalIdeal_stalkMap i x
  have hle : stalkMaximalIdealImage c.c₂.left (i x) ≤
      stalkMaximalIdealImage c.c₁.left (i x) ^ 2 := by
    rw [show c.c₂.left = d.left ≫ (frobeniusIterate Φ m).left from
      congrArg (fun f : c.C ⟶ X ↦ f.left) h₂]
    exact map_maximalIdeal_stalkMap_etale_frobenius hΦ c.c₁.left d.left hm (i x)
  have hsq : maximalIdeal (F.F.left.presheaf.stalk x) ≤
      maximalIdeal (F.F.left.presheaf.stalk x) ^ 2 := calc
    _ = (stalkMaximalIdealImage c.c₁.left (i x)).map (i.stalkMap x).hom := by rw [h₁, ← hi]; rfl
    _ = (stalkMaximalIdealImage c.c₂.left (i x)).map (i.stalkMap x).hom := by
      rw [← stalkMaximalIdealImage_comp, ← stalkMaximalIdealImage_comp, hlegs]
    _ ≤ ((stalkMaximalIdealImage c.c₁.left (i x)).map (i.stalkMap x).hom) ^ 2 := by
      rw [← Ideal.map_pow]
      exact Ideal.map_mono hle
    _ = _ := by rw [h₁, ← hi]; rfl
  let : IsLocallyNoetherian F.F.left := LocallyOfFiniteType.isLocallyNoetherian F.F.hom
  by_contra hn
  exact (not_lt_of_ge hsq) ((maximalIdeal_sq_lt_maximalIdeal _).mpr hn)

/-- A fixed rational point is an open subscheme of the fixed locus. -/
theorem Correspondence.FixedLocus.isOpenImmersion_liftPoint_of_etale_frobenius
    (hΦ : IsModelFrobenius Φ f₀ p) (hm : 1 ≤ m) (h₂ : c.c₂ = d ≫ frobeniusIterate Φ m)
    (F : c.FixedLocus) (y : c.FixedRationalPoints) : IsOpenImmersion (F.liftPoint y.1 y.2).left :=
  rationalPoint_isOpenImmersion_of_isField _ (F.isField_stalk_of_etale_frobenius hΦ hm h₂ _)

omit [IsAlgClosed k] [Algebra k₀ k] [Finite k₀] [Field k₀] [Etale c.c₁.left] in
private theorem finite_fixedRationalPoints_of_isOpenImmersion [IsAlgClosed k] (F : c.FixedLocus)
    (hopen : ∀ y : c.FixedRationalPoints, IsOpenImmersion (F.liftPoint y.1 y.2).left) :
    Finite c.FixedRationalPoints := by
  classical
  let b := fun y : c.FixedRationalPoints ↦ (F.liftPoint y.1 y.2).left (closedPoint k)
  have hr (y : c.FixedRationalPoints) :
      Set.range (F.liftPoint y.1 y.2).left.base = {b y} := by
    have he : (default : Spec (.of k)) = closedPoint k := Subsingleton.elim _ _
    simp only [range_rationalPoint_left_base, he, b]
  have hsingle (y : c.FixedRationalPoints) : IsOpen ({b y} : Set F.F.left) := by
    rw [← hr y]
    exact (hopen y).1.isOpen_range
  have hclosed : closedPoints F.F.left ⊆ Set.range b := by
    intro t ht
    let z : RationalPoint F.F := Over.homMk (pointOfClosedPoint F.F.hom t ht)
      (pointOfClosedPoint_comp F.F.hom t ht)
    let y : c.FixedRationalPoints := ⟨z ≫ F.ι, by simp only [Category.assoc, F.w]⟩
    have hz : F.liftPoint y.1 y.2 = z := Fork.IsLimit.hom_ext F.isLimit (by
      change F.liftPoint y.1 y.2 ≫ F.ι = z ≫ F.ι
      rw [Correspondence.FixedLocus.liftPoint_ι])
    refine ⟨y, ?_⟩
    change (F.liftPoint y.1 y.2).left (closedPoint k) = t
    rw [hz]
    exact pointOfClosedPoint_apply F.F.hom t ht _
  have hU : IsOpen (Set.range b) := by
    rw [← Set.iUnion_singleton_eq_range]
    exact isOpen_iUnion hsingle
  let : JacobsonSpace F.F.left := LocallyOfFiniteType.jacobsonSpace F.F.hom
  have hsurj : Function.Surjective b := by
    intro t
    by_contra ht
    obtain ⟨z, hz, hz'⟩ := nonempty_inter_closedPoints (Z := (Set.range b)ᶜ)
      ⟨t, ht⟩ hU.isClosed_compl.isLocallyClosed
    exact hz (hclosed hz')
  let : DiscreteTopology F.F.left := discreteTopology_iff_isOpen_singleton.mpr fun t ↦ by
    obtain ⟨y, rfl⟩ := hsurj t
    exact hsingle y
  let : CompactSpace F.F.left := QuasiCompact.compactSpace_of_compactSpace F.F.hom
  let : Finite F.F.left := finite_of_compact_of_discrete
  refine Finite.of_injective b fun y z hyz ↦ ?_
  apply Subtype.ext
  have he : F.liftPoint y.1 y.2 = F.liftPoint z.1 z.2 := rationalPoint_ext hyz
  simpa only [Correspondence.FixedLocus.liftPoint_ι] using congrArg (· ≫ F.ι) he

/-- The fixed rational points are finite for a correspondence with étale first leg and a
positive Frobenius twist in the second leg. -/
theorem Correspondence.FixedLocus.finite_fixedRationalPoints_of_etale_frobenius
    (hΦ : IsModelFrobenius Φ f₀ p) (hm : 1 ≤ m) (h₂ : c.c₂ = d ≫ frobeniusIterate Φ m)
    (F : c.FixedLocus) : Finite c.FixedRationalPoints :=
  finite_fixedRationalPoints_of_isOpenImmersion F (F.isOpenImmersion_liftPoint_of_etale_frobenius hΦ hm h₂)

end FixedLocus

/-- A fixed locus of a positive model Frobenius twist with étale first leg has field stalks,
open rational points, and finitely many fixed rational points. -/
def EtaleFirstLegFrobeniusFixedLocusStatement : Prop :=
  ∀ {k₀ k : Type u} [Field k₀] [Finite k₀] [Field k] [Algebra k₀ k] [IsAlgClosed k]
    {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
    {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    {X₀ : Scheme.{u}} {f₀ : X₀ ⟶ Spec (.of k₀)} {p : X.left ⟶ X₀} {Φ : X ⟶ X},
    IsModelFrobenius Φ f₀ p →
    ∀ {K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧}
      {c : Correspondence ℓ K} [Etale c.c₁.left] {d : c.C ⟶ X} {m : ℕ},
      1 ≤ m → c.c₂ = d ≫ frobeniusIterate Φ m →
      ∀ F : c.FixedLocus,
        (∀ x : F.F.left, IsField (F.F.left.presheaf.stalk x)) ∧
        (∀ y : c.FixedRationalPoints, IsOpenImmersion (F.liftPoint y.1 y.2).left) ∧
        Finite c.FixedRationalPoints

/-- Collect the field stalk, open immersion, and finiteness conclusions for a fixed locus. -/
theorem etaleFirstLegFrobeniusFixedLocus : EtaleFirstLegFrobeniusFixedLocusStatement.{u} := by
  intro k₀ k _ _ _ _ _ ℓ _ _ _ X _ _ _ X₀ f₀ p Φ hΦ K c _ d m hm h₂ F
  exact ⟨F.isField_stalk_of_etale_frobenius hΦ hm h₂,
    F.isOpenImmersion_liftPoint_of_etale_frobenius hΦ hm h₂,
    F.finite_fixedRationalPoints_of_etale_frobenius hΦ hm h₂⟩

end AlgebraicGeometry.ProEtale.CondensedRing
