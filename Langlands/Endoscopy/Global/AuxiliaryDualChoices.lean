import Langlands.Endoscopy.Global.ZDualKernel
import Langlands.GroupScheme.SimplyConnected.CoverComparison
import Langlands.GroupScheme.SimplyConnected.FactorialBoundaryChart
import Langlands.GroupScheme.Rational.TorusGeneratedEnvelopeDensity
import Langlands.GroupScheme.Torus.FiniteGaloisSplittingProof
import Langlands.AlgebraicGeometry.PointTopology.RationalDensityExt
import Langlands.AlgebraicGeometry.SmoothReducedProof

/-! # Independent presentations of a fixed maximal torus -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open Langlands.Stabilization.Elliptic Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Langlands.Endoscopy.Global.AuxiliaryDualFibre

section Translate

open SplitFactorial

variable {S : Scheme} (D : GroupScheme S)

private def translation (g : 𝟙_ (Over S) ⟶ D.X) : D.X ≅ D.X :=
  asIso (leftTranslation (G := D) g)

private def translated (g : 𝟙_ (Over S) ⟶ D.X) : GroupScheme S :=
  @Grp.mk _ _ _ D.X (GrpObj.ofIso (translation D g))

private def translatedIso (g : 𝟙_ (Over S) ⟶ D.X) : translated D g ≅ D := by
  refine (Grp.mkIso (G := D) (H := translated D g) (translation D g) rfl ?_).symm
  change μ[D.X] ≫ (translation D g).hom =
    ((translation D g).hom ⊗ₘ (translation D g).hom) ≫
      ((translation D g).inv ⊗ₘ (translation D g).inv) ≫ μ[D.X] ≫ (translation D g).hom
  rw [← Category.assoc, tensorHom_comp_tensorHom, Iso.hom_inv_id,
    id_tensorHom_id, Category.id_comp]

private def marked (A : GroupScheme S) : Σ X : Over S, 𝟙_ (Over S) ⟶ X :=
  ⟨A.X, η[A.X]⟩

private theorem marked_translated (g : 𝟙_ (Over S) ⟶ D.X) :
    marked (translated D g) = ⟨D.X, g⟩ := by
  change Sigma.mk D.X (η[D.X] ≫ leftTranslation (G := D) g) = _
  rw [comp_leftTranslation, toUnit_unit, Category.id_comp]
  have h : η[D.X] = (1 : 𝟙_ (Over S) ⟶ D.X) := by
    change _ = toUnit _ ≫ η[D.X]
    rw [toUnit_unit, Category.id_comp]
  rw [h, mul_one]

private theorem translated_injective : Function.Injective (translated D) := by
  intro g g' h
  have e := congrArg marked h
  rw [marked_translated, marked_translated] at e
  exact eq_of_heq (Sigma.mk.inj e).2

end Translate

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {L : MatrixLGroup (Field.absoluteGaloisGroup F)}
local notation "K" => AlgebraicClosure F
local notation "C" => CommGroupScheme.baseChange (algebraBaseMap F K)

/-- Change just the presentation of the simply connected cover. -/
def withCover (a : Choice F G) {D : GroupScheme (Spec (CommRingCat.of F))}
    (e : D ≅ a.cover) : Choice F G :=
  { a with
    cover := D
    covering := e.hom ≫ a.covering
    isCover := ⟨a.isCover.isConnectedReductive, a.isCover.isDerivedSubgroup,
      a.isCover.isSimplyConnectedCover.iso_comp e⟩ }

variable [NumberField F]

private theorem finite_exponent (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (h : IsTorus T.toGrp) [Finite (rationalPoints T.toGrp)] :
    (Nat.card (rationalPoints T.toGrp) : ℤ) • 𝟙 T = 0 := by
  have : Smooth T.X.hom := h.smooth
  have : IsReduced T.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field F _ T.X.hom
  have : IsSeparated T.X.hom := fieldSeparated F T.toGrp
  apply Additive.toMul.injective
  apply Grp.hom_ext
  apply Langlands.AlgebraicGeometry.PointTopology.hom_ext_of_denseRationalPoints
    (h.hasDenseRationalPoints_of_finiteGaloisSplitting torusFiniteGaloisSplitting)
  intro x
  change x ≫ (CommGroupScheme.groupHom ((Nat.card (rationalPoints T.toGrp) : ℤ) • 𝟙 T)).hom.hom =
    x ≫ (CommGroupScheme.groupHom (0 : T ⟶ T)).hom.hom
  rw [comp_groupHom_zsmul, comp_groupHom_zero, zpow_natCast]
  change (x ≫ 𝟙 T.X) ^ Nat.card (rationalPoints T.toGrp) = 1
  rw [Category.comp_id]
  exact pow_card_eq_one' (G := rationalPoints T.toGrp)

private theorem sc_zero (a : Choice F G) [Finite (rationalPoints a.cover)]
    (ν : a.scLattice K) : ν = 0 := by
  have : IsClosedImmersion a.scInclusion.hom.hom.left :=
    isClosedSubgroup_subgroupIntersectionFst _ a.isMaximal.2.1
  have : Mono a.scInclusion.hom.hom := Over.mono_of_mono_left _
  have : Finite (rationalPoints a.scTorus.toGrp) :=
    Finite.of_injective (rationalPoints.map a.scInclusion) (fun _ _ h =>
      (cancel_mono a.scInclusion.hom.hom).mp h)
  let n : ℤ := Nat.card (rationalPoints a.scTorus.toGrp)
  have hn : n ≠ 0 := Int.ofNat_ne_zero.mpr Nat.card_pos.ne'
  have hm : n • 𝟙 ((C).obj a.scTorus) = 0 := by
    have he := congrArg ((C).map) (finite_exponent a.scTorus a.scPreimage_isTorus)
    rw [Functor.map_zsmul, (C).map_id, Functor.map_zero] at he
    exact he
  have hv : n • ν = 0 := by
    have he := congrArg (fun f => ν ≫ f) hm
    simpa only [Preadditive.comp_zsmul, Category.comp_id, Limits.comp_zero] using he
  have hsplit := isSplitTorus_baseChange_of_isSepClosure (E := K) a.scTorus a.scPreimage_isTorus
  have := hsplit.free_finite_cocharacterLattice.1
  exact (smul_eq_zero.mp hv).resolve_left hn

private theorem commutative_of_finite (M : DualModel F G L) (a : Choice F G)
    [Finite (rationalPoints a.cover)] : ∀ x y : L.dual, x * y = y * x := by
  have hc (z : TorusDualPoints a) : M.embed a z ∈ Data.center L := by
    apply (dualModelCentre M a.isCover.isConnectedReductive a z).mpr
    refine MonoidHom.ext fun ν => ?_
    rw [show ν = 1 from congrArg Multiplicative.ofAdd (sc_zero a ν.toAdd), map_one, map_one]
  intro x y
  have hx : x.val ∈ (M.embed a).range := by
    rw [← (M.isDual a).2.2.2.1]
    refine ⟨x.property, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact ((hc z).2 _ x.property).symm
  obtain ⟨z, hz⟩ := hx
  apply Subtype.ext
  change x.val * y.val = y.val * x.val
  rw [← hz]
  exact ((hc z).2 _ y.property).symm

/-- When the dual group is noncommutative, the cover presentation can be
chosen outside any finite collection, leaving the torus and inclusion unchanged. -/
theorem fresh (M : DualModel F G L) (hn : ¬ ∀ x y : L.dual, x * y = y * x)
    (a : Choice F G) (s : Set (Choice F G)) (hs : s.Finite) :
    ∃ (D : GroupScheme (Spec (CommRingCat.of F))) (e : D ≅ a.cover), withCover a e ∉ s := by
  have : Infinite (rationalPoints a.cover) := by
    by_contra! hf
    exact hn (commutative_of_finite M a)
  let f : rationalPoints a.cover → Choice F G := fun g => withCover a (translatedIso a.cover g)
  have hf : Function.Injective f := fun _ _ h => translated_injective a.cover (congrArg Choice.cover h)
  obtain ⟨g, hg⟩ := (hs.preimage hf.injOn).exists_notMem
  exact ⟨_, translatedIso a.cover g, hg⟩

omit [NumberField F] in
private theorem align (M : DualModel F G L) (a : Choice F G) (u : L.dual)
    {D : GroupScheme (Spec (CommRingCat.of F))} (e : D ≅ a.cover) :
    ∃ w : L.dual, ∀ x : TorusDualPoints a,
      w.val * M.embed (withCover a e) x * w.val⁻¹ = u.val * M.embed a x * u.val⁻¹ := by
  have h : (withCover a e).IsConjugationComparison K a 1 (Iso.refl _) :=
    Choice.isConjugationComparison_refl K a
  obtain ⟨v, hv, hv'⟩ := (M.compare _ _ _).mp ⟨1, h⟩
  refine ⟨u * (⟨v, hv⟩ : L.dual)⁻¹, fun x => ?_⟩
  have he : dualPullback (withCover a e) a (𝟙 _) x = x := by
    refine MonoidHom.ext fun ν => ?_
    change x (Multiplicative.ofAdd (ν.toAdd ≫ 𝟙 _)) = _
    rw [Category.comp_id]
    rfl
  have hx := hv' x
  change _ = M.embed (withCover a e) (dualPullback (withCover a e) a (𝟙 _) x) at hx
  rw [he] at hx
  change u.val * v⁻¹ * _ * (u.val * v⁻¹)⁻¹ = _
  rw [← hx]
  group

private theorem prescribe_noncomm (M : DualModel F G L)
    (hn : ¬ ∀ x y : L.dual, x * y = y * x) (l : List (Choice F G × L.dual))
    (s : Set (Choice F G)) (hs : s.Finite) :
    ∃ c : Choice F G → L.dual, ∀ a u, (a, u) ∈ l →
      ∃ (D : GroupScheme (Spec (CommRingCat.of F))) (e : D ≅ a.cover),
        withCover a e ∉ s ∧ ∀ x : TorusDualPoints a,
          (c (withCover a e)).val * M.embed (withCover a e) x * (c (withCover a e)).val⁻¹ =
            u.val * M.embed a x * u.val⁻¹ := by
  classical
  induction l generalizing s with
  | nil => exact ⟨fun _ => 1, fun _ _ h => False.elim (List.not_mem_nil h)⟩
  | cons p l ih =>
    obtain ⟨a, u⟩ := p
    obtain ⟨D, e, he⟩ := fresh M hn a s hs
    obtain ⟨w, hw⟩ := align M a u e
    obtain ⟨c, hc⟩ := ih _ (hs.insert (withCover a e))
    refine ⟨Function.update c (withCover a e) w, fun b v h => ?_⟩
    rcases List.mem_cons.mp h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      refine ⟨D, e, he, ?_⟩
      rw [Function.update_self]
      exact hw
    obtain ⟨D', e', he', hx⟩ := hc b v h
    rw [Set.mem_insert_iff, not_or] at he'
    refine ⟨D', e', he'.2, ?_⟩
    rw [Function.update_of_ne he'.1]
    exact hx

/-- A single family of conjugators can realize any finite list of prescribed
torus embeddings, allowing isomorphic presentations of the covering group. -/
theorem prescribe (M : DualModel F G L) (l : List (Choice F G × L.dual)) :
    ∃ c : Choice F G → L.dual, ∀ a u, (a, u) ∈ l →
      ∃ (D : GroupScheme (Spec (CommRingCat.of F))) (e : D ≅ a.cover),
        ∀ x : TorusDualPoints a,
          (c (withCover a e)).val * M.embed (withCover a e) x * (c (withCover a e)).val⁻¹ =
            u.val * M.embed a x * u.val⁻¹ := by
  by_cases h : ∀ x y : L.dual, x * y = y * x
  · refine ⟨fun _ => 1, fun a u _ => ⟨_, Iso.refl _, fun x => ?_⟩⟩
    obtain ⟨w, hw⟩ := align M a u (Iso.refl _)
    rw [← hw]
    let b := withCover a (Iso.refl _)
    have hy : w.val * M.embed b x = M.embed b x * w.val :=
      congrArg Subtype.val (h w ⟨M.embed b x, (M.isDual b).2.1 ⟨x, rfl⟩⟩)
    change (1 : L.dual).val * M.embed b x * (1 : L.dual).val⁻¹ = w.val * M.embed b x * w.val⁻¹
    rw [hy, mul_inv_cancel_right, Subgroup.coe_one, one_mul, inv_one, mul_one]
  obtain ⟨c, hc⟩ := prescribe_noncomm M h l ∅ Set.finite_empty
  refine ⟨c, fun a u ha => ?_⟩
  obtain ⟨D, e, _, h'⟩ := hc a u ha
  exact ⟨D, e, h'⟩

end Langlands.Endoscopy.Global.AuxiliaryDualFibre
