import Langlands.MathlibBase
import WeilConjectures.EtaleCohomology.Purity.RealSheaves.BoundaryStalkInvariantsUnconditional

noncomputable section

universe u

open CategoryTheory Limits PreGaloisCategory AlgebraicGeometry

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.WeilGroup AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.FiniteEtale
  AlgebraicGeometry.ProEtale AlgebraicGeometry.WeilSheaf

section Connected

variable {K : Type u} [Field K] [Finite K] {C U : Scheme.{u}} [C.Over (Spec (.of K))]
  [U.Over (Spec (.of K))] [IsCurve (C ↘ Spec (.of K))] [GeometricallyConnected (C ↘ Spec (.of K))]
  [ConnectedSpace C] [IsIntegral C] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))]
  [Smooth (C ↘ Spec (.of K))]
  [IsCurve (U ↘ Spec (.of K))] [GeometricallyConnected (U ↘ Spec (.of K))] [ConnectedSpace U]
  (j : U ⟶ C) [IsOpenImmersion j] [QuasiCompact j] [Nonempty U] [j.IsOver (Spec (.of K))]
  {l : ℕ} [Fact l.Prime] [Fact (ringChar K ≠ l)]
  (sU : Spec (.of (AlgebraicClosure K)) ⟶ U)
  (GU : Type u) [Group GU] [TopologicalSpace GU] [IsTopologicalGroup GU] [CompactSpace GU]
  [∀ P, MulAction GU ((fiber sU).obj P)] [IsFundamentalGroup (fiber sU) GU]
  {sC : Spec (.of (AlgebraicClosure K)) ⟶ C} (τ : fiber (sU ≫ j) ≅ fiber sC)
  (GC : Type u) [Group GC] [TopologicalSpace GC] [IsTopologicalGroup GC] [CompactSpace GC]
  [∀ P, MulAction GC ((fiber sC).obj P)] [IsFundamentalGroup (fiber sC) GC]

local notation "Ω" => SeparableClosure (Scheme.functionField C)

section Rep

variable [IsLocallyNoetherian (U ↘ Spec (.of K)).geometricFiber]
  [CompactSpace (U ↘ Spec (.of K)).geometricFiber] [IsRegular (U ↘ Spec (.of K)).geometricFiber]
  [ConnectedSpace (U ↘ Spec (.of K)).geometricFiber]

include τ GC in
/-- The boundary stalk `(j_* F)_x̄` is isomorphic to the inertia invariants of the representation
attached to `F` by an equivalence `e` compatible with the fundamental representation at the base
point `ofLift B₀ ξ`. -/
theorem nonempty_equiv_stalk_directImage_boundaryStalk_of_fundamentalRep
    (B₀ : BasePointData (ofFundamentalGroup (U ↘ Spec (.of K)) sU GU))
    (ξ : Spec (.of Ω) ⟶ UniversalCover.cover B₀.t)
    (hξ : ξ ≫ UniversalCover.proj B₀.t = genericGeomPoint (U ↘ Spec (.of K)) j)
    (e : ObjectProperty.FullSubcategory (fun F : WeilSheaf K l U ↦ F.IsLisse) ≌
          ObjectProperty.FullSubcategory ((ofFundamentalGroup (U ↘ Spec (.of K)) sU GU).isLisseRep l))
    (hf : ∀ F : ObjectProperty.FullSubcategory (fun F : WeilSheaf K l U ↦ F.IsLisse),
      ∃ f : (e.functor.obj F).obj.V ≃ₗ[PadicAlgCl l]
          LisseMonodromy.StalkSpace (BasePointData.ofLift j sU GU B₀ ξ hξ).t
            (F.obj.toLisse F.property),
        ∀ g v, f ((e.functor.obj F).obj.ρ g v) =
          fundamentalRep (universalLisseMonodromy l (U ↘ Spec (.of K)).geometricFiber K)
            (BasePointData.ofLift j sU GU B₀ ξ hξ).weilMonodromyData F.obj F.property g (f v))
    (F : WeilSheaf K l U) (hF : F.IsLisse)
    (z : ↥((Set.range j.base)ᶜ)) (x : C.finitePoints) (hx : x.1 = z.1) :
    Nonempty ((((directImage j).obj F).stalk x).carrier ≃ₗ[PadicAlgCl l]
        (boundaryDatum (p := C ↘ Spec (.of K)) j sU GU (comp_over j _) τ GC).boundaryStalk l
          (e.functor.obj ⟨F, hF⟩).obj.ρ z) := by
  rw [show (directImage j : WeilSheaf K l U ⥤ WeilSheaf K l C) = lowerStar j from rfl]
  obtain ⟨f, hf⟩ := hf ⟨F, hF⟩
  obtain ⟨γ, n, hγ, ⟨N⟩⟩ := exists_boundaryNeighbourhood_conj j sU GU τ GC z x hx
  obtain ⟨L, hL, hLr, hLf⟩ := exists_linearMap_stalk_directImage_fundamentalRep_conj j sU GU
    τ GC B₀ ξ hξ F hF z x hx hγ N
  obtain ⟨e', -⟩ := Representation.exists_linearEquiv_invariants_of_conj
    (e.functor.obj ⟨F, hF⟩).obj.ρ _ f hf
    (boundaryInertia (p := C ↘ Spec (.of K)) (pU := U ↘ Spec (.of K)) j sU GU z)
    (⟨_, hγ⟩ : weilGroup (U ↘ Spec (.of K)) sU GU)
    (boundaryResidueFrobenius j sU GU (comp_over j _) τ GC z) L hL hLr _ hLf
  exact ⟨e'⟩

omit [GeometricallyConnected (U ↘ Spec (.of K))] [ConnectedSpace U] [IsIntegral C] [QuasiCompact j] in
/-- A lisse Weil sheaf on `U` whose monodromy at `t` is trivial on the loops that become trivial
in `U ∪ {z}` extends to a lisse Weil sheaf on `U ∪ {z}`. -/
theorem exists_isLisse_upperStar_iso_boundaryOpen_of_rep_eq_self (z : C)
    {F : WeilSheaf K l U} (hF : F.IsLisse)
    (t : Spec (.of (AlgebraicClosure K)) ⟶ (U ↘ Spec (.of K)).geometricFiber)
    (hFt : ∀ σ : Aut (fiber t), pullbackPathIso (Scheme.Hom.geometricFiberMap
        (toBoundaryOpen (p := C ↘ Spec (.of K)) j z)
        (g := (boundaryOpen (p := C ↘ Spec (.of K)) j z).ι ≫ C ↘ Spec (.of K))
        (toBoundaryOpen_comp_over j z)) σ.asIso = Iso.refl _ →
      ∀ v, (universalLisseMonodromy l (U ↘ Spec (.of K)).geometricFiber K).rep t
        ⟨F.obj.carrier, hF⟩ σ v = v) :
    letI : (boundaryOpen (p := C ↘ Spec (.of K)) j z).toScheme.Over (Spec (.of K)) :=
      ⟨(boundaryOpen (p := C ↘ Spec (.of K)) j z).ι ≫ C ↘ Spec (.of K)⟩
    haveI : (toBoundaryOpen (p := C ↘ Spec (.of K)) j z).IsOver (Spec (.of K)) :=
      ⟨toBoundaryOpen_comp_over j z⟩
    haveI : LocallyOfFiniteType
        ((boundaryOpen (p := C ↘ Spec (.of K)) j z).toScheme ↘ Spec (.of K)) :=
      inferInstanceAs (LocallyOfFiniteType
        ((boundaryOpen (p := C ↘ Spec (.of K)) j z).ι ≫ C ↘ Spec (.of K)))
    ∃ G : WeilSheaf K l (boundaryOpen (p := C ↘ Spec (.of K)) j z), G.IsLisse ∧
      Nonempty ((upperStar (toBoundaryOpen (p := C ↘ Spec (.of K)) j z)).obj G ≅ F) := by
  classical
  set_option linter.style.haveILetI false in
  letI : (boundaryOpen (p := C ↘ Spec (.of K)) j z).toScheme.Over (Spec (.of K)) :=
    ⟨(boundaryOpen (p := C ↘ Spec (.of K)) j z).ι ≫ C ↘ Spec (.of K)⟩
  have hkV : toBoundaryOpen (p := C ↘ Spec (.of K)) j z ≫
      (boundaryOpen (p := C ↘ Spec (.of K)) j z).toScheme ↘ Spec (.of K) =
        U ↘ Spec (.of K) := toBoundaryOpen_comp_over j z
  have : (toBoundaryOpen (p := C ↘ Spec (.of K)) j z).IsOver (Spec (.of K)) := ⟨hkV⟩
  have : IsOpenImmersion (toBoundaryOpen (p := C ↘ Spec (.of K)) j z) :=
    inferInstanceAs (IsOpenImmersion (toComplOpens _ _ _ _ _))
  have : SmoothOfRelativeDimension 1
      ((boundaryOpen (p := C ↘ Spec (.of K)) j z).toScheme ↘ Spec (.of K)) :=
    (zero_add 1) ▸ (inferInstance : SmoothOfRelativeDimension (0 + 1)
      ((boundaryOpen (p := C ↘ Spec (.of K)) j z).ι ≫ C ↘ Spec (.of K)))
  have : Smooth ((boundaryOpen (p := C ↘ Spec (.of K)) j z).toScheme ↘ Spec (.of K)) :=
    SmoothOfRelativeDimension.smooth 1 _
  have : LocallyOfFiniteType
      ((boundaryOpen (p := C ↘ Spec (.of K)) j z).toScheme ↘ Spec (.of K)) :=
    inferInstanceAs (LocallyOfFiniteType
      ((boundaryOpen (p := C ↘ Spec (.of K)) j z).ι ≫ C ↘ Spec (.of K)))
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian (C ↘ Spec (.of K))
  have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace (C ↘ Spec (.of K))
  have : CompactSpace (boundaryOpen (p := C ↘ Spec (.of K)) j z).toScheme :=
    ProEtale.compactSpace_of_isOpenImmersion (boundaryOpen (p := C ↘ Spec (.of K)) j z).ι
  have : QuasiCompact ((boundaryOpen (p := C ↘ Spec (.of K)) j z).toScheme ↘ Spec (.of K)) :=
    inferInstanceAs (QuasiCompact
      ((boundaryOpen (p := C ↘ Spec (.of K)) j z).ι ≫ C ↘ Spec (.of K)))
  have : Nonempty (boundaryOpen (p := C ↘ Spec (.of K)) j z).toScheme :=
    ⟨(toBoundaryOpen (p := C ↘ Spec (.of K)) j z).base (Nonempty.some inferInstance)⟩
  have : GeometricallyConnected
      ((boundaryOpen (p := C ↘ Spec (.of K)) j z).toScheme ↘ Spec (.of K)) := by
    have := GeometricallyIrreducible.of_smooth_of_geometricallyConnected (C ↘ Spec (.of K))
    have := GeometricallyIrreducible.comp_of_isOpenImmersion
      (boundaryOpen (p := C ↘ Spec (.of K)) j z).ι (C ↘ Spec (.of K))
    exact inferInstanceAs (GeometricallyConnected
      ((boundaryOpen (p := C ↘ Spec (.of K)) j z).ι ≫ C ↘ Spec (.of K)))
  have : QuasiCompact (toBoundaryOpen (p := C ↘ Spec (.of K)) j z) := by
    have : QuasiCompact (toBoundaryOpen (p := C ↘ Spec (.of K)) j z ≫
        (boundaryOpen (p := C ↘ Spec (.of K)) j z).toScheme ↘ Spec (.of K)) := by
      rw [hkV]; infer_instance
    exact QuasiCompact.of_comp _
      ((boundaryOpen (p := C ↘ Spec (.of K)) j z).toScheme ↘ Spec (.of K))
  have : IrreducibleSpace C := irreducibleSpace_of_smooth (p := C ↘ Spec (.of K))
  have : IrreducibleSpace (boundaryOpen (p := C ↘ Spec (.of K)) j z).toScheme := by
    obtain ⟨c⟩ := (inferInstance : Nonempty (boundaryOpen (p := C ↘ Spec (.of K)) j z).toScheme)
    have hirr : IsIrreducible ((boundaryOpen (p := C ↘ Spec (.of K)) j z) : Set C) :=
      ⟨⟨_, c.2⟩, (IrreducibleSpace.isIrreducible_univ C).isPreirreducible.open_subset
        (boundaryOpen (p := C ↘ Spec (.of K)) j z).isOpen (Set.subset_univ _)⟩
    exact Subtype.irreducibleSpace hirr
  have hkd : Dense (Set.range (toBoundaryOpen (p := C ↘ Spec (.of K)) j z).base) :=
    (toBoundaryOpen (p := C ↘ Spec (.of K)) j z).isOpenEmbedding.isOpen_range.dense
      (Set.range_nonempty _)
  have : Smooth (U ↘ Spec (.of K)) := by rw [← comp_over j (Spec (.of K))]; infer_instance
  exact exists_isLisse_upperStar_iso_of_rep_eq_self _ hkd hF t
    fun σ hσ v ↦ hFt σ (congrArg Aut.asIso (MonoidHom.mem_ker.1 hσ)) v

omit [QuasiCompact j] in
include τ GC in
/-- If the inertia invariants at a boundary point `z` of the representation attached to `F` are
everything, then `F` extends to a lisse Weil sheaf on `U ∪ {z}`. -/
theorem exists_isLisse_upperStar_iso_of_boundaryStalk_eq_top
    (B₀ : BasePointData (ofFundamentalGroup (U ↘ Spec (.of K)) sU GU))
    (ξ : Spec (.of Ω) ⟶ UniversalCover.cover B₀.t)
    (hξ : ξ ≫ UniversalCover.proj B₀.t = genericGeomPoint (U ↘ Spec (.of K)) j)
    (e : ObjectProperty.FullSubcategory (fun F : WeilSheaf K l U ↦ F.IsLisse) ≌
          ObjectProperty.FullSubcategory ((ofFundamentalGroup (U ↘ Spec (.of K)) sU GU).isLisseRep l))
    (hf : ∀ F : ObjectProperty.FullSubcategory (fun F : WeilSheaf K l U ↦ F.IsLisse),
      ∃ f : (e.functor.obj F).obj.V ≃ₗ[PadicAlgCl l]
          LisseMonodromy.StalkSpace (BasePointData.ofLift j sU GU B₀ ξ hξ).t
            (F.obj.toLisse F.property),
        ∀ g v, f ((e.functor.obj F).obj.ρ g v) =
          fundamentalRep (universalLisseMonodromy l (U ↘ Spec (.of K)).geometricFiber K)
            (BasePointData.ofLift j sU GU B₀ ξ hξ).weilMonodromyData F.obj F.property g (f v))
    (F : WeilSheaf K l U) (hF : F.IsLisse) (z : C) (hzU : z ∉ Set.range j.base)
    (hz : (boundaryDatum (p := C ↘ Spec (.of K)) j sU GU (comp_over j _) τ GC).boundaryStalk l
      (e.functor.obj ⟨F, hF⟩).obj.ρ ⟨z, hzU⟩ = ⊤) :
    letI : (boundaryOpen (p := C ↘ Spec (.of K)) j z).toScheme.Over (Spec (.of K)) :=
      ⟨(boundaryOpen (p := C ↘ Spec (.of K)) j z).ι ≫ C ↘ Spec (.of K)⟩
    haveI : (toBoundaryOpen (p := C ↘ Spec (.of K)) j z).IsOver (Spec (.of K)) :=
      ⟨toBoundaryOpen_comp_over j z⟩
    haveI : LocallyOfFiniteType
        ((boundaryOpen (p := C ↘ Spec (.of K)) j z).toScheme ↘ Spec (.of K)) :=
      inferInstanceAs (LocallyOfFiniteType
        ((boundaryOpen (p := C ↘ Spec (.of K)) j z).ι ≫ C ↘ Spec (.of K)))
    ∃ G : WeilSheaf K l (boundaryOpen (p := C ↘ Spec (.of K)) j z), G.IsLisse ∧
      Nonempty ((upperStar (toBoundaryOpen (p := C ↘ Spec (.of K)) j z)).obj G ≅ F) := by
  have hjU : j ≫ C ↘ Spec (.of K) = U ↘ Spec (.of K) := comp_over j _
  obtain ⟨f, hfF⟩ := hf ⟨F, hF⟩
  -- inertia acts trivially
  have hI : ∀ g ∈ boundaryInertia (p := C ↘ Spec (.of K)) (pU := U ↘ Spec (.of K)) j sU GU ⟨z, hzU⟩,
      ∀ v, (e.functor.obj ⟨F, hF⟩).obj.ρ g v = v := fun g hg v ↦ by
    have hv : v ∈ (boundaryDatum (p := C ↘ Spec (.of K)) j sU GU hjU τ GC).boundaryStalk l
        (e.functor.obj ⟨F, hF⟩).obj.ρ ⟨z, hzU⟩ := hz ▸ Submodule.mem_top
    exact (Representation.mem_invariants _ v).1 hv ⟨g, hg⟩
  refine exists_isLisse_upperStar_iso_boundaryOpen_of_rep_eq_self j z hF
    (BasePointData.ofLift j sU GU B₀ ξ hξ).t fun σ hσ v ↦ ?_
  -- the loop `σ` lies in the local kernel at `z`
  have hmem : ((BasePointData.ofLift j sU GU B₀ ξ hξ).geomEquiv σ :
      (ofFundamentalGroup (U ↘ Spec (.of K)) sU GU).carrier) ∈
      weilLocalKernel (p := C ↘ Spec (.of K)) (pU := U ↘ Spec (.of K)) j sU GU z := by
    refine ⟨?_, ((BasePointData.ofLift j sU GU B₀ ξ hξ).geomEquiv σ).2⟩
    have h : (BasePointData.ofLift j sU GU B₀ ξ hξ).geomAut σ ∈
        fixingSubgroup sU (toBoundaryOpen (p := C ↘ Spec (.of K)) j z) GU :=
      BasePointData.geomAut_mem_fixingSubgroup sU GU _ _ (toBoundaryOpen_comp_over j z) hσ
    have hg := (BasePointData.ofLift j sU GU B₀ ξ hξ).weilGroupEquiv_geomHom σ
    refine Subgroup.mem_comap.2 ?_
    have h' : ((MonoidHom.fst _ _).comp (weilGroup (U ↘ Spec (.of K)) sU GU).subtype)
        ((BasePointData.ofLift j sU GU B₀ ξ hξ).geomEquiv σ :
          (ofFundamentalGroup (U ↘ Spec (.of K)) sU GU).carrier) =
          (BasePointData.ofLift j sU GU B₀ ξ hξ).geomAut σ := congrArg Prod.fst hg
    rw [h']
    exact h
  have := (e.functor.obj ⟨F, hF⟩).property.1
  have hρ := apply_eq_self_of_mem_weilLocalKernel j hjU sU GU τ GC l
    (e.functor.obj ⟨F, hF⟩).property.2 ⟨z, hzU⟩ hI hmem
  have key := hfF ((BasePointData.ofLift j sU GU B₀ ξ hξ).geomEquiv σ) (f.symm v)
  erw [hρ (f.symm v)] at key
  rw [LinearEquiv.apply_symm_apply, fundamentalRep_geometric] at key
  erw [ContinuousMulEquiv.symm_apply_apply] at key
  exact key.symm

end Rep

set_option backward.isDefEq.respectTransparency false in
include τ GC in
/-- Boundary stalks as inertia invariants and extension over a boundary point with trivial
inertia, for one lisse sheaf–representation equivalence. -/
theorem exists_equivalence_isLisse_boundaryStalk_extension :
    ∃ e : ObjectProperty.FullSubcategory (fun F : WeilSheaf K l U ↦ F.IsLisse) ≌
        ObjectProperty.FullSubcategory ((ofFundamentalGroup (U ↘ Spec (.of K)) sU GU).isLisseRep l),
      (∀ (F : WeilSheaf K l U) (hF : F.IsLisse) (x : U.finitePoints),
        Nonempty ((F.stalk x).carrier ≃ₗ[PadicAlgCl l] (e.functor.obj ⟨F, hF⟩).obj.V)) ∧
      (∀ (F : WeilSheaf K l U) (hF : F.IsLisse) (z : ↥((Set.range j.base)ᶜ))
        (x : C.finitePoints), x.1 = z.1 →
        Nonempty ((((directImage j).obj F).stalk x).carrier ≃ₗ[PadicAlgCl l]
            (boundaryDatum (p := C ↘ Spec (.of K)) j sU GU (comp_over j _) τ GC).boundaryStalk l
              (e.functor.obj ⟨F, hF⟩).obj.ρ z)) ∧
      ∀ (F : WeilSheaf K l U) (hF : F.IsLisse) (z : C) (hzU : z ∉ Set.range j.base),
        (boundaryDatum (p := C ↘ Spec (.of K)) j sU GU (comp_over j _) τ GC).boundaryStalk l
            (e.functor.obj ⟨F, hF⟩).obj.ρ ⟨z, hzU⟩ = ⊤ →
        letI : (boundaryOpen (p := C ↘ Spec (.of K)) j z).toScheme.Over (Spec (.of K)) :=
          ⟨(boundaryOpen (p := C ↘ Spec (.of K)) j z).ι ≫ C ↘ Spec (.of K)⟩
        haveI : (toBoundaryOpen (p := C ↘ Spec (.of K)) j z).IsOver (Spec (.of K)) :=
          ⟨toBoundaryOpen_comp_over j z⟩
        haveI : LocallyOfFiniteType
            ((boundaryOpen (p := C ↘ Spec (.of K)) j z).toScheme ↘ Spec (.of K)) :=
          inferInstanceAs (LocallyOfFiniteType
            ((boundaryOpen (p := C ↘ Spec (.of K)) j z).ι ≫ C ↘ Spec (.of K)))
        ∃ G : WeilSheaf K l (boundaryOpen (p := C ↘ Spec (.of K)) j z), G.IsLisse ∧
          Nonempty ((upperStar (toBoundaryOpen (p := C ↘ Spec (.of K)) j z)).obj G ≅ F) := by
  have hjU : j ≫ C ↘ Spec (.of K) = U ↘ Spec (.of K) := comp_over j _
  have : SmoothOfRelativeDimension 1 (U ↘ Spec (.of K)) :=
    hjU ▸ (zero_add 1) ▸ (inferInstance : SmoothOfRelativeDimension (0 + 1) (j ≫ C ↘ Spec (.of K)))
  have : Smooth (U ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 1 _
  have : ConnectedSpace (U ↘ Spec (.of K)).geometricFiber :=
    GeometricallyConnected.geometrically_connectedSpace (f := U ↘ Spec (.of K))
      (Scheme.specAlgebraicClosure K).hom (U ↘ Spec (.of K)).geometricFiberProj
      (U ↘ Spec (.of K)).geometricFiberToAlgebraicClosure (IsPullback.of_hasPullback _ _)
  have : Smooth (U ↘ Spec (.of K)).geometricFiberToAlgebraicClosure :=
    inferInstanceAs (Smooth (Limits.pullback.snd _ _))
  have := IsRegular.of_smooth (U ↘ Spec (.of K)).geometricFiberToAlgebraicClosure
  obtain ⟨B₀⟩ := nonempty_basePointData (ofFundamentalGroup (U ↘ Spec (.of K)) sU GU)
  obtain ⟨ξ, hξ⟩ := exists_comp_eq_of_weaklyEtale_of_surjective (UniversalCover.proj B₀.t)
    (UniversalCover.surjective_proj B₀.t) (genericGeomPoint (U ↘ Spec (.of K)) j)
  obtain ⟨e, h₁, -, -, -, hf⟩ := exists_equivalence_isLisse_of_lisseMonodromy
    (ofFundamentalGroup (U ↘ Spec (.of K)) sU GU) l
    (universalLisseMonodromy l (U ↘ Spec (.of K)).geometricFiber K)
    (BasePointData.ofLift j sU GU B₀ ξ hξ)
    (universalLisseMonodromy_isEquivalenceAt l _ K (BasePointData.ofLift j sU GU B₀ ξ hξ).t)
  exact ⟨e, fun F hF x ↦ ⟨(h₁ ⟨F, hF⟩ x).choose⟩,
    nonempty_equiv_stalk_directImage_boundaryStalk_of_fundamentalRep j sU GU τ GC B₀ ξ hξ e hf,
    exists_isLisse_upperStar_iso_of_boundaryStalk_eq_top j sU GU τ GC B₀ ξ hξ e hf⟩

end Connected

section Rank

variable {K : Type u} [Field K] [Finite K] {C U : Scheme.{u}} [C.Over (Spec (.of K))]
  [U.Over (Spec (.of K))] [IsCurve (C ↘ Spec (.of K))] [GeometricallyConnected (C ↘ Spec (.of K))]
  [IsIntegral C] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))] [Smooth (C ↘ Spec (.of K))]
  (j : U ⟶ C) [IsOpenImmersion j] [QuasiCompact j] [Nonempty U] [j.IsOver (Spec (.of K))]
  {l : ℕ} [Fact l.Prime] [Fact (ringChar K ≠ l)]

set_option backward.isDefEq.respectTransparency false in
/-- Let `j : U ⟶ C` be a nonempty open of a smooth geometrically connected curve over a finite
field and `F` a lisse Weil sheaf on `U`. At a closed point `x` of `C` outside `U`, the geometric
stalk of `j_* F` has dimension at most that of the geometric stalk of `F` at any closed point `y`
of `U`; if the two dimensions agree, then `F` extends to a lisse Weil sheaf on `U ∪ {x}`. -/
theorem finrank_stalk_directImage_le_of_isLisse {F : WeilSheaf K l U} (hF : F.IsLisse)
    (y : U.finitePoints) (x : C.finitePoints) (hx : x.1 ∉ Set.range j.base) :
    Module.finrank (PadicAlgCl l) (((directImage j).obj F).stalk x).carrier ≤
        Module.finrank (PadicAlgCl l) (F.stalk y).carrier ∧
      (Module.finrank (PadicAlgCl l) (((directImage j).obj F).stalk x).carrier =
          Module.finrank (PadicAlgCl l) (F.stalk y).carrier →
        letI : (boundaryOpen (p := C ↘ Spec (.of K)) j x.1).toScheme.Over (Spec (.of K)) :=
          ⟨(boundaryOpen (p := C ↘ Spec (.of K)) j x.1).ι ≫ C ↘ Spec (.of K)⟩
        haveI : (toBoundaryOpen (p := C ↘ Spec (.of K)) j x.1).IsOver (Spec (.of K)) :=
          ⟨toBoundaryOpen_comp_over j x.1⟩
        haveI : LocallyOfFiniteType
            ((boundaryOpen (p := C ↘ Spec (.of K)) j x.1).toScheme ↘ Spec (.of K)) :=
          inferInstanceAs (LocallyOfFiniteType
            ((boundaryOpen (p := C ↘ Spec (.of K)) j x.1).ι ≫ C ↘ Spec (.of K)))
        ∃ G : WeilSheaf K l (boundaryOpen (p := C ↘ Spec (.of K)) j x.1), G.IsLisse ∧
          Nonempty ((upperStar (toBoundaryOpen (p := C ↘ Spec (.of K)) j x.1)).obj G ≅ F)) := by
  classical
  have hjU : j ≫ C ↘ Spec (.of K) = U ↘ Spec (.of K) := comp_over j _
  have : ConnectedSpace U := connectedSpace_of_isOpenImmersion j
  have : SmoothOfRelativeDimension 1 (U ↘ Spec (.of K)) :=
    hjU ▸ (zero_add 1) ▸ (inferInstance : SmoothOfRelativeDimension (0 + 1) (j ≫ C ↘ Spec (.of K)))
  have : IsSeparated (U ↘ Spec (.of K)) := hjU ▸ inferInstance
  have : QuasiCompact (U ↘ Spec (.of K)) := hjU ▸ inferInstance
  have : IsCurve (U ↘ Spec (.of K)) :=
    { toLocallyOfFiniteType := have := SmoothOfRelativeDimension.smooth 1 (U ↘ Spec (.of K))
        inferInstance
      krullDim_le_one := by
        exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension (U ↘ Spec (.of K)) 1 }
  have : GeometricallyConnected (U ↘ Spec (.of K)) := by
    have := GeometricallyIrreducible.of_smooth_of_geometricallyConnected (C ↘ Spec (.of K))
    have := GeometricallyIrreducible.comp_of_isOpenImmersion j (C ↘ Spec (.of K))
    rw [← hjU]
    infer_instance
  obtain ⟨GU, _, _⟩ := exists_isFundamentalGroup
    ((U ↘ Spec (.of K)).geometricFiberPointOfFinitePoint y ≫ (U ↘ Spec (.of K)).geometricFiberProj)
  obtain ⟨GC, _, _⟩ := exists_isFundamentalGroup
    (((U ↘ Spec (.of K)).geometricFiberPointOfFinitePoint y ≫
      (U ↘ Spec (.of K)).geometricFiberProj) ≫ j)
  obtain ⟨e, h₁, h₂, h₃⟩ := exists_equivalence_isLisse_boundaryStalk_extension (l := l) j
    ((U ↘ Spec (.of K)).geometricFiberPointOfFinitePoint y ≫ (U ↘ Spec (.of K)).geometricFiberProj)
    GU (Iso.refl _) GC
  have := (e.functor.obj ⟨F, hF⟩).property.1
  obtain ⟨f₁⟩ := h₁ F hF y
  obtain ⟨f₂⟩ := h₂ F hF ⟨x.1, hx⟩ x rfl
  rw [f₁.finrank_eq, f₂.finrank_eq]
  exact ⟨Submodule.finrank_le _, fun h ↦ h₃ F hF x.1 hx (Submodule.eq_top_of_finrank_eq h)⟩

end Rank


end Langlands.Henniart.Laumon
