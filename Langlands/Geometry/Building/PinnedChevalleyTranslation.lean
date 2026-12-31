import Langlands.Geometry.Building.PinnedChevalleyApartment
import Langlands.Geometry.Building.KPSplitRootLie
import Langlands.Geometry.Building.SplitRootLineValue
import Langlands.GroupScheme.Reductive.PinnedRigidityReduction
import Langlands.GroupScheme.Torus.MaximalTransport
import Langlands.LocalField.AlgebraicExtensionValuation

/-! # Root values in a translated pinned Chevalley apartment -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence
open Langlands.GroupScheme.SplitExistence.ChevalleyData Langlands.LocalField

namespace Langlands.Geometry.Building.ParahoricBuildingData

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 100000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (P : ParahoricBuildingData G) (p : SplitPinning G)

local notation "ν" => algebraicExtensionAddValuation F F

private theorem fieldValue_range (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : 3 ≤ (Set.range (algebraicExtensionAddValuation F F)).encard := by
  have hπ := algebraicExtensionAddValuation_base_of_ord_eq F F (ord_uniformizer F)
  have hsub : ({⊤, ((0 : ℝ) : WithTop ℝ), ((1 : ℝ) : WithTop ℝ)} : Set (WithTop ℝ)) ⊆
      Set.range (algebraicExtensionAddValuation F F) := by
    rintro y (rfl | rfl | rfl)
    · exact ⟨0, AddValuation.map_zero _⟩
    · exact ⟨1, AddValuation.map_one _⟩
    · exact ⟨_, by simpa only [Int.cast_one] using hπ⟩
  refine le_trans ?_ (Set.encard_le_encard hsub)
  rw [Set.encard_insert_of_notMem (by simp), Set.encard_insert_of_notMem (by norm_num),
    Set.encard_singleton]
  norm_num

variable {C : ChevalleyData p.rootDatum p.base} (M : C.ChevGroup F)
  (g : rationalPoints G) (e : p.torus ≅ P.S)
  (he : p.inclusion ≫ (G.innerIso g).hom = CommGroupScheme.groupHom e.hom ≫ P.i)

include he

/-- A single point in the specified apartment realizes the translated field
values of all the conjugated pinned root parametrizations. -/
theorem exists_pinned_root_values (v : characterLattice p.torus →+ ℝ) :
    ∃ x : P.Apartment, ∀ (a : p.rootIndex) (s : F),
      x.val (characterLattice.congr e (p.rootDatum.root a))
          (rationalPoints.map (G.innerIso g).hom
            (p.chevalleyRootCoordEquiv M a (Multiplicative.ofAdd s))) =
        ν s + (v (p.rootDatum.root a) : WithTop ℝ) := by
  have : Mono p.inclusion.hom.hom.left :=
    mono_of_isMaximalSplitTorus (p.isMaximalTorus.isMaximalSplitTorus p.isSplitTorus)
  have horder (t : Fˣ) : ν (t : F) = (localFieldOrder F t : WithTop ℝ) :=
    algebraicExtensionAddValuation_base_unit F F t
  have hadd (t u : Fˣ) : localFieldOrder F (t * u) = localFieldOrder F t + localFieldOrder F u := by
    simp only [localFieldOrder, map_mul, toAdd_mul, Int.cast_add]
  have hi : IsMaximalTorus P.i := by
    apply (IsMaximalTorus.iso_comp_iff (CommGroupScheme.groupIso e) P.i).mp
    change IsMaximalTorus (CommGroupScheme.groupHom e.hom ≫ P.i)
    rw [← he]
    exact p.isMaximalTorus.comp_iso (G.innerIso g)
  let A := p.chevalleyApartment M ν (localFieldOrder F) horder (fieldValue_range F)
  let o := p.chevalleyApartmentOrigin M ν (localFieldOrder F) horder (fieldValue_range F)
  have hA : P.apartment = A.transport e (G.innerIso g) he :=
    KPApartmentData.eq_of_isMaximalTorus_of_isSplitTorus P.isConnectedReductive
      P.isMaximalSplitTorus.isSplitSubtorus.1 hi hadd _ _
  obtain ⟨w, hw⟩ := Langlands.BruhatTits.Cartan.exists_eval_eq p.isSplitTorus v
  let q : A.Apartment := ⟨w +ᵥ o.val, A.vadd_mem o.mem w⟩
  let y := A.apartmentTransportEquiv e (G.innerIso g) he q
  refine ⟨⟨y.val, by rw [hA]; exact y.mem⟩, fun a s => ?_⟩
  change y.val _ _ = _
  rw [KPApartmentData.apartmentTransportEquiv_value]
  change (w +ᵥ o.val) _ _ = _
  rw [RootFunctionFamily.vadd_apply, hw, SplitPinning.chevalleyApartmentOrigin_value]

/-- Reducedness and the pinned root coordinates, transported to the torus
of the given apartment. -/
theorem exists_pinned_root_coordinates (v : characterLattice p.torus →+ ℝ) :
    (∀ α : relativeRoots P.i, 2 • α.1 ∉ relativeRoots P.i) ∧
    ∃ (x : P.Apartment) (idx : p.rootIndex ↪ relativeRoots P.i),
      ∀ a, P.IsRootCoordinateAt x (idx a)
        ((p.chevalleyRootParametrization M a).hom ≫ (G.innerIso g).hom)
        (v (p.rootDatum.root a)) := by
  have him := relativeRoots_image_of_transport e (G.innerIso g) he
  have hr : Set.range p.rootDatum.root = relativeRoots p.inclusion := p.isRootDatum.2.1
  let E := characterLattice.congr e
  constructor
  · rintro ⟨α, hα⟩ hd
    change 2 • α ∈ relativeRoots P.i at hd
    rw [← him] at hα hd
    obtain ⟨β, hβ, rfl⟩ := hα
    obtain ⟨other, hother, heq⟩ := hd
    rw [← hr] at hβ
    obtain ⟨a, rfl⟩ := hβ
    apply p.hasNoHigherRoots a 2 le_rfl
    have hdbl : other = 2 • p.rootDatum.root a := by
      apply E.injective
      rw [map_nsmul]
      exact heq
    exact hdbl ▸ hother
  obtain ⟨x, hx⟩ := P.exists_pinned_root_values p M g e he v
  have hmem (a : p.rootIndex) : E (p.rootDatum.root a) ∈ relativeRoots P.i := by
    rw [← him, ← hr]
    exact ⟨_, ⟨a, rfl⟩, rfl⟩
  refine ⟨x, ⟨fun a => ⟨_, hmem a⟩, ?_⟩, ?_⟩
  · intro a b hab
    exact p.rootDatum.root.injective (E.injective (congrArg Subtype.val hab))
  intro a
  let f := G.innerIso g
  have hsq := RelativeRoot.inverse_transport_square e f he
  refine ⟨?_, ?_, fun w => ?_⟩
  · exact VectorGroup.IsTorusEquivariant.transport e.symm f.symm hsq
      (a := p.rootDatum.root a) (x := (p.chevalleyRootParametrization M a).hom)
      (p.chevalleyRootParametrization M a).torus_equivariant
  · have ht := RelativeRoot.subgroup_comap_of_transport e.symm f.symm hsq
      (E (p.rootDatum.root a))
    have hc : characterLattice.congr e.symm (E (p.rootDatum.root a)) = p.rootDatum.root a :=
      E.symm_apply_apply _
    rw [hc, Iso.symm_hom] at ht
    change (RelativeRoot.subgroup P.i (E (p.rootDatum.root a))).IsRepresentedBy
      ((p.chevalleyRootParametrization M a).hom ≫ f.hom)
    rw [← ht]
    exact (p.chevalleyRootParametrization M a).represents.comp_iso f
  · refine Eq.trans ?_ (hx a w)
    change x.val (E (p.rootDatum.root a))
        (gaRationalEquiv F (Multiplicative.ofAdd w) ≫
          ((p.chevalleyRootParametrization M a).hom ≫ f.hom).hom.hom) =
      x.val (E (p.rootDatum.root a))
        ((gaRationalEquiv F (Multiplicative.ofAdd w) ≫
          (p.chevalleyRootParametrization M a).hom.hom.hom) ≫ f.hom.hom.hom)
    rw [Grp.comp_hom_hom, Category.assoc]

end Langlands.Geometry.Building.ParahoricBuildingData
