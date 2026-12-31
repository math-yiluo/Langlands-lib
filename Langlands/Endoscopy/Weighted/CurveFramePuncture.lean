import Langlands.Endoscopy.Weighted.CurveFrameExtension
import WeilConjectures.Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono

/-! # Puncture maps into the geometric function field -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped Classical
open Langlands.GroupScheme Langlands.Ngo Langlands.Ngo.Hitchin Langlands.Ngo.FamilyDisc
open Langlands.Ngo.Hitchin.DiscProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6000

namespace Langlands.Endoscopy.Weighted.CurveFrame

/-- A test mapping set-theoretically to a point factors through its local scheme. -/
def stalkLift {Y : Scheme.{u}} [NoetherianSpace Y] (T : Over Y) (y : Y)
    (h : ∀ t, T.hom t = y) : T ⟶ Over.mk (Y.fromSpecStalk y) := by
  let f := Y.fromSpecStalk y
  have : QuasiCompact f := quasiCompact_of_compactSpace _
  have : Flat f := Scheme.flat_fromSpecStalk Y y
  have : Mono f := inferInstanceAs (Mono (Y.fromSpecStalk y))
  have : Surjective (pullback.fst T.hom f) := by
    constructor
    intro t
    obtain ⟨z,hz,-⟩ := Scheme.Pullback.exists_preimage_pullback (f := T.hom) (g := f)
      t (IsLocalRing.closedPoint (Y.presheaf.stalk y))
      ((h t).trans Scheme.fromSpecStalk_closedPoint.symm)
    exact ⟨z,hz⟩
  have := Flat.isIso_of_surjective_of_mono (pullback.fst T.hom f)
  exact Over.homMk (inv (pullback.fst T.hom f) ≫ pullback.snd T.hom f) (by
    change (_ ≫ _) ≫ f = T.hom
    rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc])

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
  (δ : ∀ x : Places X, Coordinate X x.val)

/-- Every point on the family disc projects to a generalization of its centre. -/
theorem disc_specializes (x : Places X) (y : (disc X δ x).left) :
    (family X (FamilyDisc.test (coeffs k))).hom ((disc X δ x).hom y) ⤳ x.val := by
  let := scalars X x.val
  let K := X.left.residueField x.val
  have hc : (δ x).disc.toCurve (IsLocalRing.closedPoint (PowerSeries K)) = x.val := by
    have : IsLocalHom (CommRingCat.ofHom (PowerSeries.constantCoeff (R := K))).hom :=
      IsLocalHom.of_surjective _ fun c => ⟨PowerSeries.C c, PowerSeries.constantCoeff_C c⟩
    rw [← Spec_closedPoint (f := CommRingCat.ofHom (PowerSeries.constantCoeff (R := K)))]
    change (δ x).disc.point (IsLocalRing.closedPoint K) = x.val
    rw [(δ x).centre]
    exact Scheme.fromSpecResidueField_apply x.val _
  rw [← Scheme.Hom.comp_apply]
  have he : (disc X δ x).hom ≫ (family X (FamilyDisc.test (coeffs k))).hom =
      (Loop.discSpec (atPoint X x.val (coeffs k))).hom ≫ (δ x).disc.toCurve :=
    toFamily_snd (K := K) (coeffs k) (δ x).disc
  rw [he, Scheme.Hom.comp_apply]
  have h := (IsLocalRing.specializes_closedPoint
    ((Loop.discSpec (atPoint X x.val (coeffs k))).hom y)).map (δ x).disc.toCurve.continuous
  exact h.trans (specializes_of_eq hc)

/-- Unmarked discs belong to the open complement. -/
theorem disc_away (s : Finset X.left) (hs : ∀ t : s, IsClosed ({t.val} : Set X.left))
    (x : Places X) (hx : x.val ∉ s) :
    Set.range (disc X δ x).hom ⊆ Set.range (away X (coeffs k) s hs).hom := by
  change _ ⊆ Set.range ((family X (FamilyDisc.test (coeffs k))).hom ⁻¹ᵁ (marks X s hs).compl).ι
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨y,rfl⟩
  exact (disc_specializes X δ x y).mem_open (marks X s hs).compl.isOpen hx

variable [PerfectField k] [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]

theorem punct_away (s : Finset X.left) (hs : ∀ t : s, IsClosed ({t.val} : Set X.left))
    (x : Places X) : Set.range (punct X δ x).hom ⊆ Set.range (away X (coeffs k) s hs).hom := by
  by_cases hx : x.val ∈ s
  · let d : ∀ t : s, Coordinate X t.val := fun t => δ ⟨t.val,hs t⟩
    let t : s := ⟨x.val,hx⟩
    let a : punct X δ x ⟶ away X (coeffs k) s hs :=
      punctureι X (coeffs k) s d t ≫ intoAway X s hs d (coeffs k) cartierDiagramStatement
    rintro _ ⟨y,rfl⟩
    exact ⟨a.left y, by rw [← Scheme.Hom.comp_apply, Over.w]⟩
  · rintro _ ⟨y,rfl⟩
    apply disc_away X δ s hs x hx
    exact ⟨(incl X δ x).left y,rfl⟩

variable [IsIntegral (geom X)] [NoetherianSpace (geom X)]

/-- Every point on the puncture lies over the geometric generic point. -/
theorem punct_generic (x : Places X) (t : (punct X δ x).left) :
    (punct X δ x).hom t = genericPoint (geom X) := by
  refine (Specializes.antisymm ?_ (genericPoint_specializes _)).eq
  rw [specializes_iff_forall_open]
  intro U hU hη
  let V : (geom X).Opens := ⟨U,hU⟩
  let p : generic X ⟶ Over.mk V.ι := Over.homMk (V.fromSpecStalkOfMem _ hη)
    (Scheme.Opens.fromSpecStalkOfMem_ι _ _ _)
  have : LocallyOfFiniteType (Over.mk V.ι).hom := inferInstanceAs (LocallyOfFiniteType V.ι)
  obtain ⟨s,hs,he⟩ := spread_places X p
  have hm := he (punct_away X δ s hs x (Set.mem_range_self t))
  let z : (spreadFrame p).domain := ⟨_,hm⟩
  have hz : (spreadFrame p).hom ≫ V.ι = (spreadFrame p).domain.ι := spreadFrame_over p
  have hf : (punct X δ x).hom t ∈ Set.range V.ι :=
    ⟨(spreadFrame p).hom z, congrArg (fun f : (spreadFrame p).domain.toScheme ⟶ geom X => f z) hz⟩
  rw [Scheme.Opens.range_ι] at hf
  exact hf

/-- The canonical field leg of the transition diagram. -/
def branch (x : Places X) : punct X δ x ⟶ generic X :=
  stalkLift _ _ (punct_generic X δ x)

variable (s : Finset X.left) (hs : ∀ t : s, IsClosed ({t.val} : Set X.left))

include hs in
omit [PerfectField k] [IsSeparated X.hom] [NoetherianSpace (geom X)] in
theorem generic_not_marked :
    (family X (FamilyDisc.test (coeffs k))).hom (genericPoint (geom X)) ∉ s := by
  let f := (family X (FamilyDisc.test (coeffs k))).hom
  have : Surjective (FamilyDisc.test (coeffs k)).hom := by
    change Surjective (Spec.algebraMap k (AlgebraicClosure k))
    infer_instance
  have : Surjective f := inferInstanceAs
    (Surjective (pullback.snd (FamilyDisc.test (coeffs k)).hom X.hom))
  let x := f (genericPoint (geom X))
  intro hx
  have hcl : IsClosed ({x} : Set X.left) := hs ⟨x,hx⟩
  have h (y : X.left) : y = x := by
    obtain ⟨z,rfl⟩ := f.surjective y
    exact ((genericPoint_specializes z).map f.continuous).mem_closed hcl (Set.mem_singleton x)
  have : Subsingleton X.left := ⟨fun y z => (h y).trans (h z).symm⟩
  have : Nonempty X.left := ⟨x⟩
  have hd := topologicalKrullDim_zero_of_discreteTopology X.left
  rw [topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field 1 X.hom] at hd
  norm_num at hd

/-- Restriction to the function field from the complement of finitely many fibres. -/
def genericOpen : generic X ⟶ away X (coeffs k) s hs :=
  let V := (family X (FamilyDisc.test (coeffs k))).hom ⁻¹ᵁ (marks X s hs).compl
  Over.homMk (V.fromSpecStalkOfMem (genericPoint (geom X)) (generic_not_marked X s hs))
    (Scheme.Opens.fromSpecStalkOfMem_ι _ _ _)

/-- An entire unmarked disc maps into the same open. -/
def discOpen (x : Places X) (hx : x.val ∉ s) : disc X δ x ⟶ away X (coeffs k) s hs := by
  let U := away X (coeffs k) s hs
  have : IsOpenImmersion U.hom := by unfold U away; change IsOpenImmersion (Scheme.Opens.ι _); infer_instance
  exact Over.homMk (IsOpenImmersion.lift U.hom _ (disc_away X δ s hs x hx))
    (IsOpenImmersion.lift_fac _ _ _)

end Langlands.Endoscopy.Weighted.CurveFrame
