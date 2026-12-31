import Langlands.Endoscopy.Weighted.CurveDiscSections
import Langlands.Endoscopy.Weighted.AdelicPicardClass

/-! # Adelic presentation of geometric Picard points -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Filter
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor Langlands.GroupScheme.GaloisPoint
open Langlands.Ngo Langlands.Ngo.Hitchin Langlands.Ngo.FamilyDisc Langlands.Ngo.Hitchin.DiscProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option maxRecDepth 6000

namespace Langlands.Endoscopy.Weighted.CurveFrame
open FrameDiagram

variable {k : Type u} [Field k] [PerfectField k] (X : Over (Spec (.of k)))
  [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  [IsIntegral (geom X)] [NoetherianSpace (geom X)]
  (δ : ∀ x : Places X, Coordinate X x.val)

/-- Every generic section extends over almost every entire disc. -/
theorem cofinite_extension {Z : Over (geom X)} [LocallyOfFiniteType Z.hom]
    (p : generic X ⟶ Z) : ∀ᶠ x in cofinite,
      ∃ q : disc X δ x ⟶ Z, incl X δ x ≫ q = branch X δ x ≫ p := by
  obtain ⟨s,hs,h⟩ := spread_places X p
  apply eventually_cofinite.mpr
  have hv : Function.Injective (Subtype.val : Places X → X.left) := Subtype.val_injective
  refine (s.finite_toSet.preimage hv.injOn).subset ?_
  intro x hx
  by_contra hn
  have hd := (disc_away X δ s hs x hn).trans h
  exact hx ⟨spreadAt p hd,spread_compat p hd (incl X δ x) (branch X δ x)⟩

variable (H : GroupScheme (geom X))

/-- Integral elements in the restricted product. -/
def integralAdeles : (∀ x, disc X δ x ⟶ H.X) →* (frames X δ).adelic H :=
  ((frames X δ).integral H).codRestrict _ fun d => by
    change ∀ᶠ x in cofinite, ∃ q : disc X δ x ⟶ H.X, incl X δ x ≫ q = incl X δ x ≫ d x
    exact Eventually.of_forall fun x => ⟨d x,rfl⟩

/-- Principal elements in the restricted product. -/
def rationalAdeles [LocallyOfFiniteType H.X.hom] :
    (generic X ⟶ H.X) →* (frames X δ).adelic H :=
  ((frames X δ).diagonal H).codRestrict _ fun p => cofinite_extension X δ p

variable {H}

/-- All choices of generic and disc frames give restricted transitions. -/
theorem restricted (F : FppfTorsor H) (p : generic X ⟶ F.X) (q : ∀ x, disc X δ x ⟶ F.X) :
    (frames X δ).transition F p q ∈ (frames X δ).adelic H := by
  have := F.lfp
  change ∀ᶠ x in cofinite, ∃ d : disc X δ x ⟶ H.X,
    incl X δ x ≫ d = F.difference (incl X δ x ≫ q x) (branch X δ x ≫ p)
  filter_upwards [cofinite_extension X δ p] with x hx
  obtain ⟨w,hw⟩ := hx
  exact ⟨F.difference (q x) w, by rw [F.comp_difference,hw]⟩

/-- The generic torus and smooth integral model supply frames everywhere. -/
theorem framed [Smooth H.X.hom] [IsAffineHom H.X.hom]
    (ht : IsTorus ((baseChange (generic X).hom).obj H)) (F : FppfTorsor H) :
    ∃ a : (frames X δ).adelic H, Realizes a.val F := by
  let p : generic X ⟶ F.X := genericFrame (k := AlgebraicClosure k) (X := geom X) (H := H)
    (pullback.fst (FamilyDisc.test (coeffs k)).hom X.hom) ht F
  let q := fun x => (disc_section X x δ F).some
  exact ⟨⟨_,restricted X δ F p q⟩,realizes_transition (L := frames X δ) (F := F) p q⟩

variable {J : CommGroupScheme X.left} (P : UnframedPicardRepresentation X J)
  [Smooth (familyGroup X J.toGrp (GeometricPicard.test k)).X.hom]
  [IsAffineHom (familyGroup X J.toGrp (GeometricPicard.test k)).X.hom]

local notation "H₀" => familyGroup X J.toGrp (GeometricPicard.test k)
local notation "A₀" => FrameDiagram.adelic (frames X δ) H₀

/-- Map restricted transitions to the geometric Picard group by gluing. -/
def classMap : A₀ →* geometricPoints k P.group :=
  GeometricPicard.project P (L := frames X δ) (extend X δ (branch X δ) (H := H₀))
    (A₀).subtype (fun a => glue X δ (H := H₀) a.val a.property)

theorem classMap_eq {a : A₀} {F : FppfTorsor H₀} (h : Realizes a.val F) :
    classMap X δ P a = P.point F :=
  GeometricPicard.project_eq P (L := frames X δ) _ (A₀).subtype _ (a := a) h

theorem classMap_surjective (ht : IsTorus ((baseChange (generic X).hom).obj H₀)) :
    Function.Surjective (classMap X δ P) :=
  GeometricPicard.project_surjective P (L := frames X δ) _ (A₀).subtype _ (framed X δ (H := H₀) ht)

/-- The kernel consists precisely of products of rational and integral elements. -/
theorem classMap_ker : (classMap X δ P).ker =
    (rationalAdeles X δ H₀).range ⊔ (integralAdeles X δ H₀).range := by
  unfold classMap
  rw [GeometricPicard.project_ker]
  ext a
  rw [Subgroup.mem_comap, Subgroup.mem_sup, Subgroup.mem_sup]
  constructor
  · rintro ⟨_,⟨p,rfl⟩,_,⟨q,rfl⟩,e⟩
    exact ⟨_,⟨p,rfl⟩,_,⟨q,rfl⟩,Subtype.ext e⟩
  · rintro ⟨_,⟨p,rfl⟩,_,⟨q,rfl⟩,rfl⟩
    exact ⟨_,⟨p,rfl⟩,_,⟨q,rfl⟩,rfl⟩

end Langlands.Endoscopy.Weighted.CurveFrame
