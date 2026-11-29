import Langlands.AlgebraicGeometry.SmoothDvrCodimensionOneOpen
import Langlands.AlgebraicGeometry.LocalDomainIntegralComponents
import Langlands.AlgebraicGeometry.SmoothPointedGeometricConnectedness
import Langlands.AlgebraicGeometry.SmoothReducedProof
import Langlands.AlgebraicGeometry.LangWeil.UniformLangWeilOfFamilyProof
import Mathlib.AlgebraicGeometry.Geometrically.Integral

/-! # Geometrically integral fibre components through a section over a DVR -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AlgebraicGeometry

/-- A smooth morphism with a section and connected fibres has geometrically integral fibres. -/
theorem geometricallyIntegral_of_smooth_connectedFibres_section
    {X S : Scheme.{u}} (f : X ⟶ S) [Smooth f] (a : S ⟶ X) (ha : a ≫ f = 𝟙 S)
    (hc : ∀ s : S, ConnectedSpace (f.fiber s)) : GeometricallyIntegral f := by
  apply (GeometricallyIntegral.iff_geometricallyIntegral_fiber f).mpr
  intro s
  let p := f.fiberToSpecResidueField s
  let b := S.fromSpecResidueField s
  have : Smooth p := MorphismProperty.pullback_snd f b inferInstance
  have : ConnectedSpace (f.fiber s) := hc s
  let aₛ : Spec (S.residueField s) ⟶ f.fiber s :=
    pullback.lift (b ≫ a) (𝟙 _) (by rw [Category.assoc, ha, Category.comp_id, Category.id_comp])
  have hgc : GeometricallyConnected p :=
    geometricallyConnected_of_smooth_connected_section p aₛ (pullback.lift_snd ..)
  have : GeometricallyIrreducible p :=
    LangWeil.geometricallyIrreducible_of_smooth_of_geometricallyConnected p inferInstance hgc
  have : GeometricallyReduced p := SmoothReducedProof.geometricallyReduced_of_smooth p
  exact GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible p

/-- A section of a smooth finite-type scheme over a DVR factors through an integral
open with geometrically integral fibres. -/
theorem exists_integralOpen_geometricallyIntegral_with_section
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] [QuasiCompact f]
    (a : Spec (CommRingCat.of R) ⟶ X) (ha : a ≫ f = 𝟙 _) :
    ∃ V : X.Opens, IsIntegral V.toScheme ∧ NoetherianSpace V.toScheme ∧
      Set.range a ⊆ V ∧ GeometricallyIntegral (V.ι ≫ f) := by
  let S := Spec (CommRingCat.of R)
  let t : S := IsLocalRing.closedPoint R
  have ha' (s : S) : f (a s) = s :=
    congrArg (fun g : S ⟶ S ↦ g s) ha
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := {}
  let C : irreducibleComponents X :=
    ⟨irreducibleComponent (a t), irreducibleComponent_mem_irreducibleComponents _⟩
  let d (x : X) := SmoothDvrCodimensionOneOpen.isDomain_stalk R f x
  let V := integralComponentOpen X d C
  have : IsIntegral V.toScheme := isIntegral_integralComponentOpen X d C
  have htV : a t ∈ V := mem_irreducibleComponent
  have hVc : IsClopen (V : Set X) := ⟨isClosed_of_mem_irreducibleComponents _ C.property, V.isOpen⟩
  let Y := f.fiber t
  let q : Y ⟶ X := f.fiberι t
  let p := f.fiberToSpecResidueField t
  have : Smooth p := MorphismProperty.pullback_snd f (S.fromSpecResidueField t) inferInstance
  have : NoetherianSpace Y := q.isEmbedding.isInducing.noetherianSpace
  have : IsClosedImmersion q := IsClosedImmersion.of_isPreimmersion q (by
    change IsClosed (Set.range (f.fiberι t))
    rw [f.range_fiberι]
    exact (IsLocalRing.isClosed_singleton_closedPoint R).preimage f.continuous)
  let y₀ : Y := (f.fiberHomeo t).symm ⟨a t, ha' t⟩
  have hy₀ : q y₀ = a t := f.fiberι_fiberHomeo_symm t _
  let D : irreducibleComponents Y := ⟨irreducibleComponent y₀, irreducibleComponent_mem_irreducibleComponents _⟩
  have hDopen : IsOpen D.val :=
    isOpen_irreducibleComponent_of_stalk_isDomain
      (smoothDomainStalks (S.residueField t) Y p inferInstance) D
  have hyV : y₀ ∈ q ⁻¹' (V : Set X) := by
    change q y₀ ∈ V
    rwa [hy₀]
  have hDV : D.val ⊆ q ⁻¹' (V : Set X) := D.property.1.isConnected.2.subset_isClopen
    ⟨hVc.isClosed.preimage q.continuous, hVc.isOpen.preimage q.continuous⟩
    ⟨y₀, mem_irreducibleComponent, hyV⟩
  let B := q '' D.valᶜ
  have hB : IsClosed B := q.isClosedMap _ hDopen.isClosed_compl
  let H : X.Opens := V ⊓ ⟨Bᶜ, hB.isOpen_compl⟩
  have hqH (y : Y) : q y ∈ H ↔ y ∈ D.val := by
    constructor
    · intro hy
      by_contra h
      exact hy.2 ⟨y, h, rfl⟩
    · intro hy
      refine ⟨hDV hy, ?_⟩
      rintro ⟨z, hz, hzq⟩
      exact hz (q.isEmbedding.injective hzq ▸ hy)
  have hat : a t ∈ H := hy₀ ▸ (hqH y₀).mpr mem_irreducibleComponent
  have haH : Set.range a ⊆ H := by
    rintro _ ⟨s, rfl⟩
    exact ((IsLocalRing.specializes_closedPoint (R := R) s).map a.continuous).mem_open H.isOpen hat
  have : Nonempty H.toScheme := ⟨⟨a t, hat⟩⟩
  have hH : IsIntegral H.toScheme :=
    isIntegral_of_isOpenImmersion (X.homOfLE (inf_le_left : H ≤ V))
  let h := H.ι ≫ f
  let a' := IsOpenImmersion.lift H.ι a (by rwa [Scheme.Opens.range_ι])
  have ha'f : a' ≫ h = 𝟙 S := by
    rw [← Category.assoc, IsOpenImmersion.lift_fac, ha]
  have hclosed : ConnectedSpace (h.fiber t) := by
    let T : Set H.toScheme := h ⁻¹' {t}
    let g : D.val → T := fun y ↦ ⟨⟨q y, (hqH y).mpr y.2⟩, (f.fiberHomeo t y).2⟩
    have hg : Continuous g := ((q.continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _
    have hgs : Function.Surjective g := by
      intro z
      let y := (f.fiberHomeo t).symm ⟨H.ι z.1, z.2⟩
      have hy : q y = H.ι z.1 := f.fiberι_fiberHomeo_symm t _
      have hyD : y ∈ D.val := (hqH y).mp (hy.symm ▸ z.1.2)
      exact ⟨⟨y, hyD⟩, Subtype.ext (Subtype.ext hy)⟩
    have : ConnectedSpace D.val := isConnected_iff_connectedSpace.mp D.property.1.isConnected
    exact (h.fiberHomeo t).connectedSpace_iff.mpr (hgs.connectedSpace hg)
  have hconn (s : S) : ConnectedSpace (h.fiber s) := by
    by_cases hs : s = t
    · exact hs ▸ hclosed
    have hsη : s = (⊥ : PrimeSpectrum R) :=
      (SmoothDvrAffineOpenGeometry.point_eq_generic_or_closed R s).resolve_right hs
    have hset : {s} = (SmoothDvrCodimensionOneOpen.genericOpen R : Set S) := by
      ext w
      change w = s ↔ w ≠ t
      constructor
      · rintro rfl
        exact hs
      · intro hw
        exact ((SmoothDvrAffineOpenGeometry.point_eq_generic_or_closed R w).resolve_right hw).trans hsη.symm
    have hO : IsOpen (h ⁻¹' {s}) := hset ▸ (SmoothDvrCodimensionOneOpen.genericOpen R).isOpen.preimage h.continuous
    have hs' : h (a' s) = s := congrArg (fun g : S ⟶ S ↦ g s) ha'f
    have hirr : IsIrreducible (h ⁻¹' {s}) :=
      ⟨⟨a' s, hs'⟩, (IrreducibleSpace.isIrreducible_univ _).2.open_subset hO (Set.subset_univ _)⟩
    exact (h.fiberHomeo s).connectedSpace_iff.mpr (isConnected_iff_connectedSpace.mp hirr.isConnected)
  have : Smooth h := inferInstanceAs (Smooth (H.ι ≫ f))
  exact ⟨H, hH, H.ι.isEmbedding.isInducing.noetherianSpace, haH,
    geometricallyIntegral_of_smooth_connectedFibres_section h a' ha'f hconn⟩

/-- A section of a smooth finite-type scheme over a DVR lies in an integral
Noetherian open whose fibres are geometrically integral. -/
def SmoothDvrPointedIntegralFibreOpenStatement : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] [QuasiCompact f]
    (a : Spec (CommRingCat.of R) ⟶ X), a ≫ f = 𝟙 _ →
    ∃ V : X.Opens, IsIntegral V.toScheme ∧ NoetherianSpace V.toScheme ∧
      Set.range a ⊆ V ∧ GeometricallyIntegral (V.ι ≫ f)

theorem smoothDvrPointedIntegralFibreOpen : SmoothDvrPointedIntegralFibreOpenStatement.{u} := by
  intro R _ _ _ X f _ _ a
  exact exists_integralOpen_geometricallyIntegral_with_section R f a

end Langlands.AlgebraicGeometry
