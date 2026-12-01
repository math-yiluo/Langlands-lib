import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.PunctualFreeDirectImage
import Langlands.Correspondence.Laumon.CurvePerverseLissityInputs
import Langlands.Correspondence.Laumon.LisseStalkDimension
import Langlands.Correspondence.Laumon.CohomologySheafConstructible
import WeilConjectures.Mathlib.Topology.KrullDimension
import WeilConjectures.SixFunctors.ProEtale.Adic.LisseInternalHom
import WeilConjectures.SixFunctors.ProEtale.Adic.LisseNilInvariance
import WeilConjectures.WeilSheaf.CondensedModelDescent

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

section Realization

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  {C : Scheme.{u}} [C.Over (Spec (.of k))]
  {H : WeilSheaf k ℓ C} {F : AdicSheaf ℓ C}

/-- If the underlying pro-étale sheaf of a Weil sheaf `H` on `C` is the pullback `p^* F` of an
`ℓ`-adic sheaf `F` along the geometric fibre projection `p : C_k̄ ⟶ C`, then for a morphism
`φ : Y ⟶ C` over `k` the underlying sheaf of `φ^* H` is the pullback of `φ^* F` along the
geometric fibre projection of `Y`: the square formed by `φ`, its base change `φ_k̄` and the two
projections commutes. -/
def upperStarCarrierIsoOfIso
    (e : H.obj ≅ (ProEtaleWeilSheaf.geometricFiberPullback k ℓ C).obj F)
    {Y : Scheme.{u}} [Y.Over (Spec (.of k))] (φ : Y ⟶ C) [φ.IsOver (Spec (.of k))] :
    ((WeilSheaf.upperStar φ).obj H).obj.carrier ≅
      ((Y ↘ Spec (.of k)).geometricFiberProj)^*ᵃ[ℓ].obj ((φ)^*ᵃ[ℓ].obj F) :=
  (Scheme.Hom.geometricFiberMap φ (comp_over φ _))^*ᵃ[ℓ].mapIso
      ((Endofunctor.IsoAlgebra.forget (WeilSheaf.frobeniusPullback k ℓ C)).mapIso e) ≪≫
    (adicUpperStarComp ℓ _ _).symm.app F ≪≫
    (adicUpperStarCongr ℓ (Scheme.Hom.geometricFiberMap_comp_geometricFiberProj φ
      (comp_over φ _))).app F ≪≫
    (adicUpperStarComp ℓ _ _).app F

/-- With `H` as in `upperStarCarrierIsoOfIso`, if `φ^* F` is lisse then the Weil sheaf `φ^* H`
is lisse: its underlying sheaf is a pullback of `φ^* F`. -/
theorem isLisse_upperStar_of_isAdicLisseSheaf
    (e : H.obj ≅ (ProEtaleWeilSheaf.geometricFiberPullback k ℓ C).obj F)
    {Y : Scheme.{u}} [Y.Over (Spec (.of k))] (φ : Y ⟶ C) [φ.IsOver (Spec (.of k))]
    (h : IsAdicLisseSheaf ((φ)^*ᵃ[ℓ].obj F)) : ((WeilSheaf.upperStar φ).obj H).IsLisse :=
  IsAdicLisseSheaf.of_iso (upperStarCarrierIsoOfIso e φ).symm (h.upperStar _)

/-- With `H` as in `upperStarCarrierIsoOfIso`, if the Weil sheaf `φ^* H` is lisse then `φ^* F` is
lisse: its pullback along the geometric fibre projection `Y_k̄ ⟶ Y`, a weakly étale, surjective
and quasi-compact morphism, hence a pro-étale cover, is the underlying sheaf of `φ^* H`, and
lissity descends along pro-étale covers (`AlgebraicGeometry.ProEtale.IsAdicLisseSheaf.of_cover`). -/
theorem isAdicLisseSheaf_upperStar_of_isLisse
    (e : H.obj ≅ (ProEtaleWeilSheaf.geometricFiberPullback k ℓ C).obj F)
    {Y : Scheme.{u}} [Y.Over (Spec (.of k))] (φ : Y ⟶ C) [φ.IsOver (Spec (.of k))]
    (h : ((WeilSheaf.upperStar φ).obj H).IsLisse) : IsAdicLisseSheaf ((φ)^*ᵃ[ℓ].obj F) := by
  have h' : IsAdicLisseSheaf
      (((Y ↘ Spec (.of k)).geometricFiberProj)^*ᵃ[ℓ].obj ((φ)^*ᵃ[ℓ].obj F)) :=
    IsAdicLisseSheaf.of_iso (upperStarCarrierIsoOfIso e φ) h
  refine IsAdicLisseSheaf.of_cover (fun _ : PUnit.{u + 1} ↦ (Y ↘ Spec (.of k)).geometricFiberProj)
    ?_ fun _ ↦ h'
  rw [Presieve.ofArrows_pUnit]
  exact Scheme.Hom.singleton_mem_propQCPrecoverage (P := @WeaklyEtale) inferInstance

/-- With `H` as in `upperStarCarrierIsoOfIso`, the geometric stalk of `H` at a closed point `x`
of `C` has the dimension of the geometric stalk of `F` at the geometric point of `C` over `x`
used to define it. -/
theorem finrank_stalk_eq_finrank_geometricStalkFunctor_of_iso
    (e : H.obj ≅ (ProEtaleWeilSheaf.geometricFiberPullback k ℓ C).obj F) (x : C.finitePoints) :
    Module.finrank (PadicAlgCl ℓ) (H.stalk x).carrier = Module.finrank (PadicAlgCl ℓ)
      ((WeilCoefficients.toModuleCat ℓ).obj ((geometricStalkFunctor ℓ
        ((C ↘ Spec (.of k)).geometricFiberPointOfFinitePoint x ≫
          (C ↘ Spec (.of k)).geometricFiberProj)).obj F)) := by
  rw [finrank_geometricStalkFunctor_comp]
  have e' := (Endofunctor.IsoAlgebra.forget (WeilSheaf.frobeniusPullback k ℓ C)).mapIso e
  exact ((geometricStalkFunctor ℓ ((C ↘ Spec (.of k)).geometricFiberPointOfFinitePoint x) ⋙
    WeilCoefficients.toModuleCat ℓ).mapIso e').toLinearEquiv.finrank_eq

end Realization

/-- An `ℓ`-adic sheaf whose pullback along an open immersion `ι` is lisse restricts to a lisse
sheaf on the open image of `ι`. -/
theorem isAdicLisseSheaf_opensRange_ι {ℓ : ℕ} [Fact ℓ.Prime] {W Z : Scheme.{u}} (ι : W ⟶ Z)
    [IsOpenImmersion ι] {F : AdicSheaf ℓ Z} (h : IsAdicLisseSheaf ((ι)^*ᵃ[ℓ].obj F)) :
    IsAdicLisseSheaf ((ι.opensRange.ι)^*ᵃ[ℓ].obj F) :=
  IsAdicLisseSheaf.of_iso (((adicUpperStarComp ℓ _ _).app F).symm ≪≫
    (adicUpperStarCongr ℓ (Scheme.Hom.isoOpensRange_inv_comp ι)).app F) (h.upperStar _)

section Curve

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  {C : Scheme.{u}} [hC : C.Over (Spec (.of k))] [IsIntegral C]
  [hS : SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
  [hT : LocallyOfFiniteType (C ↘ Spec (.of k))]
  {H : WeilSheaf k ℓ C} {F : AdicSheaf ℓ C}

/-- **Specialization for a realization, given a lisse open.** Let `C` be a smooth integral curve
over `k`, `F` an `ℓ`-adic sheaf on `C` and `H` a Weil sheaf on `C` whose underlying sheaf is
`p^* F`, all of whose subsheaves with finite support vanish. Let `j : U ⟶ C` be a nonempty
quasi-compact open missing finitely many closed points on which `F` is lisse. Then at every
closed point `z` the geometric stalk of `H` has dimension at most the generic rank of `F`, and
`F` is lisse on an open neighbourhood of `z` if the two agree. -/
theorem finrank_stalk_le_genericStalk_of_isAdicLisseSheaf
    (e : H.obj ≅ (ProEtaleWeilSheaf.geometricFiberPullback k ℓ C).obj F)
    (hH : ∀ (G : WeilSheaf k ℓ C) (ι : G ⟶ H), Mono ι → G.support.Finite → IsZero G)
    {U : Scheme.{u}} [U.Over (Spec (.of k))] (j : U ⟶ C) [IsOpenImmersion j] [QuasiCompact j]
    [Nonempty U] [j.IsOver (Spec (.of k))] (hj : IsAdicLisseSheaf ((j)^*ᵃ[ℓ].obj F))
    (hfin : {y : C.finitePoints | y.1 ∉ Set.range j.base}.Finite) (z : C.finitePoints) :
    Module.finrank (PadicAlgCl ℓ) (H.stalk z).carrier ≤
        Module.finrank (PadicAlgCl ℓ) (genericStalk ℓ C F) ∧
      (Module.finrank (PadicAlgCl ℓ) (H.stalk z).carrier =
          Module.finrank (PadicAlgCl ℓ) (genericStalk ℓ C F) →
        ∃ W : C.Opens, z.1 ∈ W ∧ IsAdicLisseSheaf ((W.ι)^*ᵃ[ℓ].obj F)) := by
  have hL : ((WeilSheaf.upperStar j).obj H).IsLisse := isLisse_upperStar_of_isAdicLisseSheaf e j hj
  obtain ⟨η, hη⟩ := exists_mono_directImage_upperStar j hH hfin
  obtain ⟨y, hle, hW⟩ := exists_finrank_stalk_le_of_mono_directImage j η hL z
  have hr : Module.finrank (PadicAlgCl ℓ) (((WeilSheaf.upperStar j).obj H).stalk y).carrier =
      Module.finrank (PadicAlgCl ℓ) (genericStalk ℓ C F) := by
    let c : C.finitePoints := ⟨j.base y.1, (j.mem_finitePoints_iff_of_isIso y.1).2 y.2⟩
    have hjr := isAdicLisseSheaf_opensRange_ι j hj
    have : Nonempty j.opensRange := ⟨⟨j.base y.1, ⟨y.1, rfl⟩⟩⟩
    rw [finrank_stalk_upperStar j H y c rfl, finrank_stalk_eq_finrank_geometricStalkFunctor_of_iso e c,
      genericStalk_finrank_eq]
    refine finrank_geometricStalkFunctor_eq_of_isAdicLisseSheaf j.opensRange hjr _ ?_ _ ?_
    · rw [(C ↘ Spec (.of k)).geometricFiberPointOfFinitePoint_comp_geometricFiberProj_base c]
      exact ⟨y.1, rfl⟩
    · rw [genericGeometricPoint_base]
      exact (genericPoint_spec C).mem_open_set_iff j.opensRange.isOpen |>.mpr
        ⟨j.base y.1, trivial, ⟨y.1, rfl⟩⟩
  refine ⟨hle.trans hr.le, fun heq ↦ ?_⟩
  obtain ⟨W, _, ι, _, _, hzW, hLW⟩ := hW (heq.trans hr.symm)
  exact ⟨ι.opensRange, hzW,
    isAdicLisseSheaf_opensRange_ι ι (isAdicLisseSheaf_upperStar_of_isLisse e ι hLW)⟩

/-- **Specialization for a realization of a constructible sheaf.** Let `C` be a smooth integral
curve of finite type over `k`, `F` a constructible `ℓ`-adic sheaf on `C` and `H` a Weil sheaf on
`C` whose underlying sheaf is `p^* F`, all of whose subsheaves with finite support vanish. Then at
every closed point `z` the geometric stalk of `H` has dimension at most the generic rank of `F`,
and `F` is lisse on an open neighbourhood of `z` if the two agree.

`F` is lisse on an open neighbourhood `V` of the generic point
(`AlgebraicGeometry.ProEtale.IsAdicConstructibleSheaf.exists_opens_isAdicLisseSheaf'`), whose
complement is finite, `C` being a Noetherian space of dimension one; then
`Langlands.Henniart.Laumon.finrank_stalk_le_genericStalk_of_isAdicLisseSheaf` applies. -/
theorem finrank_stalk_le_genericStalk_of_isAdicConstructibleSheaf
    [hQ : QuasiCompact (C ↘ Spec (.of k))]
    (e : H.obj ≅ (ProEtaleWeilSheaf.geometricFiberPullback k ℓ C).obj F)
    (hF : IsAdicConstructibleSheaf F)
    (hH : ∀ (G : WeilSheaf k ℓ C) (ι : G ⟶ H), Mono ι → G.support.Finite → IsZero G)
    (z : C.finitePoints) :
    Module.finrank (PadicAlgCl ℓ) (H.stalk z).carrier ≤
        Module.finrank (PadicAlgCl ℓ) (genericStalk ℓ C F) ∧
      (Module.finrank (PadicAlgCl ℓ) (H.stalk z).carrier =
          Module.finrank (PadicAlgCl ℓ) (genericStalk ℓ C F) →
        ∃ W : C.Opens, z.1 ∈ W ∧ IsAdicLisseSheaf ((W.ι)^*ᵃ[ℓ].obj F)) := by
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian (C ↘ Spec (.of k))
  have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace (C ↘ Spec (.of k))
  have : IsNoetherian C := {}
  have hξ : genericPoint C ∈ genericPoints C := by
    rw [genericPoints, Set.mem_ofPred_eq, (genericPoint_spec C).def,
      irreducibleComponents_eq_singleton]
    rfl
  obtain ⟨V, hξV, hV⟩ := hF.exists_opens_isAdicLisseSheaf' hξ
  let : (V : Scheme.{u}).Over (Spec (.of k)) := ⟨V.ι ≫ C ↘ Spec (.of k)⟩
  have : V.ι.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : Nonempty V := ⟨⟨_, hξV⟩⟩
  have hdim : topologicalKrullDim C ≤ 1 := by
    exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension (C ↘ Spec (.of k)) 1
  have hcompl := IsOpen.finite_compl_of_topologicalKrullDim_le_one hdim V.isOpen
    ⟨_, hξV⟩
  have hfin : {y : C.finitePoints | y.1 ∉ Set.range V.ι.base}.Finite :=
    (hcompl.preimage Subtype.val_injective.injOn).subset fun y hy ↦ by
      simpa [Scheme.Opens.range_ι] using hy
  exact finrank_stalk_le_genericStalk_of_isAdicLisseSheaf e hH V.ι hV hfin z

end Curve

/-- **Specialization of a cohomology sheaf without punctual subsheaves** (Laumon 1987,
Lemme (2.2.1.1), p. 155, whose proof takes the absence of punctually supported sections of `𝓗⁻¹`
of a perverse sheaf from [B-B-D] §4.0, pp. 101–102; here that absence is the hypothesis).
`PunctualFreeSpecializationStatement` holds: the Weil
realization's cohomology sheaf `𝓗ⁱ` has underlying sheaf the pullback of `𝓗ⁱK` to the geometric
fibre (`Langlands.Henniart.Laumon.weilRealizationHomologySheafIso`), and `𝓗ⁱK` is constructible
(`Langlands.Henniart.Laumon.isAdicConstructibleSheaf_curveCohomologySheaf`), so
`Langlands.Henniart.Laumon.finrank_stalk_le_genericStalk_of_isAdicConstructibleSheaf` applies. -/
theorem punctualFreeSpecialization : PunctualFreeSpecializationStatement.{u} := by
  intro k _ _ ℓ _ _ X hS hT _ hQ _ K i hH z
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : IsNoetherian X.left := {}
  exact finrank_stalk_le_genericStalk_of_isAdicConstructibleSheaf (hC := ⟨X.hom⟩)
    (hS := hS) (hT := hT) (hQ := hQ)
    (weilRealizationHomologySheafIso k ℓ X K i)
    (isAdicConstructibleSheaf_curveCohomologySheaf ℓ X.left K i) hH z

end Langlands.Henniart.Laumon
