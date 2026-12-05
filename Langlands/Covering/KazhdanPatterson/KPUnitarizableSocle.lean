import Langlands.Covering.KazhdanPatterson.KPProfileMaximalStrictSpectra
import Langlands.Covering.KazhdanPatterson.RefinedCoverLeviFunctorIsos
import Langlands.Covering.KazhdanPatterson.KPCasselmanUnitarity
import Langlands.Covering.KazhdanPatterson.KPCasselmanSufficiency
import Langlands.Covering.KazhdanPatterson.KPLeviAdmissibility
import Langlands.Covering.KazhdanPatterson.CoverCuspidalTheoryProof
import Langlands.Covering.KazhdanPatterson.CoverParabolicCentralCharacter
import Langlands.Representation.Compact.CocompactCentralSquareIntegrableProof
import Langlands.Representation.Aubert.General.SupportCategoryInductionJacquetReduction

/-! # Unitarizable genuine representations from strict profile norms -/

noncomputable section

open CategoryTheory

namespace Langlands.KazhdanPatterson
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection)
open MeasureTheory (Measure)

attribute [local instance] trivialCoefficientAction

universe u

section Transport

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- A smooth representation of the whole covered standard Levi on which the coefficients act
through `ε`, read as a genuine representation of the cover along the projection
`kpWholeLeviEquiv`. -/
def kpWholeLeviGenuineRep
    (V : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ Finset.univ))
    (hV : letI := D.topology; ∀ (b : rootsOfUnity n F) (v : V),
      V.representation ((kpWholeLeviEquiv σ D).symm (inl σ b)) v = (ε.val b : ℂ) • v) :
    KPGenuineSmoothRep.{u, u} σ D.topology ε :=
  letI := D.topology
  ⟨SmoothRep.pullback (kpWholeLeviEquiv σ D).symm V, fun b v => hV b v⟩

/-- Pulling `kpWholeLeviGenuineRep σ D ε V hV` back to the whole covered standard Levi recovers
`V`. -/
def kpWholeLeviGenuineRepIso
    (V : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ Finset.univ))
    (hV : letI := D.topology; ∀ (b : rootsOfUnity n F) (v : V),
      V.representation ((kpWholeLeviEquiv σ D).symm (inl σ b)) v = (ε.val b : ℂ) • v) :
    letI := D.topology
    SmoothRep.pullback (kpWholeLeviEquiv σ D) (kpWholeLeviGenuineRep σ D ε V hV).obj ≅ V := by
  letI := D.topology
  exact SmoothRep.pullbackSymmIso (kpWholeLeviEquiv σ D).symm V

end Transport

/-- The inverse of an isomorphism undoes its forward map on vectors. -/
private theorem hom_inv_apply {G : Type u} [Group G] [TopologicalSpace G]
    {X Y : SmoothRep.{0, u, u} ℂ G} (e : X ≅ Y) (y : Y) :
    SmoothRep.hom e.hom (SmoothRep.hom e.inv y) = y := by
  change SmoothRep.hom (e.inv ≫ e.hom) y = y
  rw [e.inv_hom_id]
  rfl

section Socle

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m d n : ℕ} (hd : 0 < d)
  (σ : CentralTwoCocycle (GeneralLinear (m * d) F) (rootsOfUnity n F))
  (κ : ∀ i : Fin (BlockShape.uniform m d hd).length,
    CentralTwoCocycle (GeneralLinear ((BlockShape.uniform m d hd).size i) F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (mB : NormalizedTwoCocycle.MapData (blockLeviCocycle (BlockShape.uniform m d hd) κ H c) σ
    (MonoidHom.id _) ((BlockShape.uniform m d hd).leviEmbedding F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

local notation "B" => BlockShape.uniform m d hd
local notation "I" => BlockShape.leviRootSubsetEquiv (m * d) B
local notation "ϖ" => LocalFieldData.uniformizerUnit (LocalFieldData.ofInstances F)

/-- A Jacquet profile is unchanged under an isomorphism of the represented module. -/
theorem HasKPUniformProfile.of_iso
    {A : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I)}
    {X Y : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ Finset.univ)}
    (h : letI := D.topology; X ≅ Y) {e : Equiv.Perm (Fin m)}
    (hX : HasKPUniformProfile hd σ D hn A X e) : HasKPUniformProfile hd σ D hn A Y e := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  obtain ⟨f, hf⟩ := hX
  refine ⟨(kpLeviJacquet.{u, u} σ D hn (Finset.subset_univ I)).map h.inv ≫ f, ?_⟩
  intro h0
  apply hf
  have hf' : f = (kpLeviJacquet.{u, u} σ D hn (Finset.subset_univ I)).map h.hom ≫
      ((kpLeviJacquet.{u, u} σ D hn (Finset.subset_univ I)).map h.inv ≫ f) := by
    rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, h.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  rw [hf', h0, Limits.comp_zero]

variable {hd σ D hn}

local notation "Ind" => Functor.obj (kpLeviInduction σ D hn (Finset.subset_univ I))

variable (hd σ D hn)

set_option maxHeartbeats 800000 in
/-- **Unitarizable genuine representations from strict profile norms.** Let `τ` be an
irreducible quasicuspidal genuine representation of the uniform covered Levi with `m > 0` blocks
of size `d`. Suppose the `n`-th power of the lifted uniformizer in block `i` acts on `τ` by the
scalar `zf i`, the transport `A` of `τ` to the covered standard Levi has the regular central
character `χ`, and the centre of the cover acts on `τ` through a unitary character `ω`. Let `V`
be an irreducible smooth representation of the whole covered standard Levi with an injective
intertwiner into the induction of `A`. Suppose that for every `0 < j < m` and every Jacquet
profile `e` of `V`, the product of the norms `‖zf (e p)‖` over the first `j` blocks `p` is
below one. Then `V` is the pullback of an irreducible, admissible and unitarizable genuine
representation `π` of the cover. -/
theorem exists_isUnitarizable_of_profileNorms (hm : 0 < m)
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B)
    (hτq : letI := D.topology; IsKPLeviQuasicuspidal σ D hn B τ.obj.representation)
    (hτirr : letI := D.topology; τ.obj.IsIrreducible)
    (zf : Fin m → ℂ)
    (hzτ : letI := D.topology; ∀ (i : Fin m) (v : τ.obj),
      τ.obj.representation (coveredLeviBlockScalarPower B σ κ H c mB n i (ϖ)) v = zf i • v)
    (χ : Subgroup.center (kpStandardLevi σ I) →* ℂˣ)
    (hχ : letI := D.topology; ∀ (w : Subgroup.center (kpStandardLevi σ I))
      (v : SmoothRep.pullback (kpShapeLeviEquiv σ D I (kpRootShape_leviRootSubsetEquiv _ B))
        τ.obj),
      (SmoothRep.pullback (kpShapeLeviEquiv σ D I (kpRootShape_leviRootSubsetEquiv _ B))
        τ.obj).representation (w : kpStandardLevi σ I) v = (χ w : ℂ) • v)
    (hreg : IsKPUniformRegularCharacter hd σ χ)
    (ω : Subgroup.center σ.Extension →* ℂˣ)
    (hωnorm : ∀ z, ‖(ω z : ℂ)‖ = 1)
    (hω : letI := D.topology; ∀ (z : Subgroup.center σ.Extension) (v : τ.obj),
      τ.obj.representation
        (⟨(z : σ.Extension), center_le_leviPreimage B σ z.property⟩ : leviPreimage B σ) v =
          (ω z : ℂ) • v)
    (V : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ Finset.univ))
    (hV : letI := D.topology; V.IsIrreducible)
    (ι : letI := D.topology;
      V ⟶ Ind (SmoothRep.pullback (kpShapeLeviEquiv σ D I (kpRootShape_leviRootSubsetEquiv _ B))
        τ.obj))
    (hι : letI := D.topology; Function.Injective (SmoothRep.hom ι))
    (hnorm : letI := D.topology; ∀ j : ℕ, 0 < j → j < m → ∀ e : Equiv.Perm (Fin m),
      HasKPUniformProfile hd σ D hn
        (SmoothRep.pullback (kpShapeLeviEquiv σ D I (kpRootShape_leviRootSubsetEquiv _ B))
          τ.obj) V e →
      ∏ p ∈ Finset.univ.filter (fun p : Fin m => p.val < j), ‖zf (e p)‖ < 1) :
    ∃ π : KPGenuineSmoothRep.{u, u} σ D.topology ε,
      (letI := D.topology; π.obj.IsIrreducible) ∧ (letI := D.topology; π.obj.IsAdmissible) ∧
        (letI := D.topology; IsUnitarizable π.obj.representation) ∧
        Nonempty (letI := D.topology; SmoothRep.pullback (kpWholeLeviEquiv σ D) π.obj ≅ V) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear (m * d) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F (m * d)
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  have hU := kpRootShape_leviRootSubsetEquiv (m * d) B
  let E1 := kpShapeLeviEquiv σ D I hU
  let A := SmoothRep.pullback E1 τ.obj
  let P := (kpNormalizedInduction σ D hn ε B).obj τ
  let wh := kpWholeLeviEquiv σ D
  let hPV : SmoothRep.pullback wh P.obj ≅ Ind A :=
    kpNormalizedInductionShapeIso σ D hn ε I hU τ
  -- the induction of `A` is genuine and has central character `ω`
  have hP_act : ∀ (g : σ.Extension) (w : Ind A),
      (Ind A).representation (wh.symm g) w =
        SmoothRep.hom hPV.hom (P.obj.representation g (SmoothRep.hom hPV.inv w)) := by
    intro g w
    conv_lhs => rw [← hom_inv_apply hPV w]
    rw [← Representation.IntertwiningMap.isIntertwining _ _ (SmoothRep.hom hPV.hom)]
    change SmoothRep.hom hPV.hom (P.obj.representation (wh (wh.symm g)) _) = _
    rw [ContinuousMulEquiv.apply_symm_apply]
  have hP_central : P.obj.HasCentralCharacter ω :=
    kpNormalizedInduction_hasCentralCharacter σ D hn ε B ω τ hω
  have hV_scalar : ∀ (g : σ.Extension) (a : ℂ),
      (∀ w : P.obj, P.obj.representation g w = a • w) →
      ∀ v : V, V.representation (wh.symm g) v = a • v := by
    intro g a hg v
    apply hι
    rw [Representation.IntertwiningMap.isIntertwining _ _ (SmoothRep.hom ι), hP_act]
    refine (congrArg (SmoothRep.hom hPV.hom) (hg _)).trans ?_
    rw [map_smul]
    exact (map_smul (SmoothRep.hom hPV.hom) a _).trans (congrArg (a • ·) (hom_inv_apply hPV _))
  have hgen : ∀ (b : rootsOfUnity n F) (v : V),
      V.representation (wh.symm (inl σ b)) v = (ε.val b : ℂ) • v :=
    fun b => hV_scalar _ _ (fun w => P.property b w)
  let π := kpWholeLeviGenuineRep σ D ε V hgen
  let hπV : SmoothRep.pullback wh π.obj ≅ V := kpWholeLeviGenuineRepIso σ D ε V hgen
  have hπirr : π.obj.IsIrreducible := (smoothPullback_isIrreducible_iff wh.symm V).mpr hV
  have hπadm : π.obj.IsAdmissible :=
    isAdmissible_comp_continuousMulEquiv V.representation wh.symm
      (kpStandardLevi_isAdmissible_of_isIrreducible σ D hn kpLeviCuspidalTheory Finset.univ V hV)
  have hπc : Nonempty (UnitaryCentralCharacter π.obj.representation) :=
    Renard.CompactRepresentation.nonempty_unitaryCentralCharacter π.obj.isSmooth ω hωnorm
      (fun z v => hV_scalar (z : σ.Extension) (ω z : ℂ) (hP_central z) v)
  -- `π` is a subrepresentation of the induction of `τ`
  have hπP : SmoothRep.IsSubquotient π.obj P.obj := by
    refine SmoothRep.IsSubrepresentation.isSubquotient
      ⟨(SmoothRep.pullbackFunctor wh.symm).map (ι ≫ hPV.inv) ≫
        (SmoothRep.pullbackSymmIso wh P.obj).hom, ?_⟩
    intro x y hxy
    apply hι
    apply Langlands.Aubert.General.hom_hom_injective_of_iso hPV.symm
    exact Langlands.Aubert.General.hom_hom_injective_of_iso (SmoothRep.pullbackSymmIso wh P.obj) hxy
  let ι' : SmoothRep.pullback wh π.obj ⟶ Ind A := hπV.hom ≫ ι
  have hι' : Function.Injective (SmoothRep.hom ι') := by
    intro x y hxy
    exact Langlands.Aubert.General.hom_hom_injective_of_iso hπV (hι hxy)
  have hstrict : HasStrictKPMaximalJacquetSpectra σ D hn ε π :=
    hasStrictKPMaximalJacquetSpectra_of_profileNorms hd σ κ H c mB D hn ε τ hτq hτirr zf hzτ χ hχ
      hreg π hπP ι' hι' (fun j hj hjm e he => hnorm j hj hjm e (he.of_iso hd σ D hn hπV))
  let Q := σ.Extension ⧸ Subgroup.center σ.Extension
  let : MeasurableSpace Q := borel Q
  have : BorelSpace Q := ⟨rfl⟩
  have hunit : IsUnitarizable π.obj.representation :=
    kpIsUnitarizable_of_strictMaximalJacquetSpectra σ D hn ε kpCasselmanSufficiency
      (Nat.mul_pos hm hd) π (Measure.haar : Measure Q) hπirr hπadm hπc hstrict
  exact ⟨π, hπirr, hπadm, hunit, ⟨hπV⟩⟩

end Socle

end Langlands.KazhdanPatterson
