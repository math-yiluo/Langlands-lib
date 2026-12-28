import Langlands.Stabilization.Geometric.OrbitalWeilTransport

/-! # Recovering the Haar measures of the local centralizers -/

noncomputable section

open Langlands.Global Langlands.TraceFormula Langlands.QuotientIntegration MeasureTheory Topology
open scoped Classical ENNReal

namespace Langlands.Stabilization.Geometric.OrbitalLift

variable {I : Type*} [Fintype I] {G : I → Type*}
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
    [∀ i, LocallyCompactSpace (G i)] [∀ i, SecondCountableTopology (G i)]
    [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
    (C : Subgroup (∀ i, G i)) (L : ∀ i, Subgroup (G i))
    (hC : ∀ a, a ∈ C ↔ ∀ i, a i ∈ L i) (hL : ∀ i, IsClosed (L i : Set (G i)))
    (μ : ∀ i, Measure (G i)) [∀ i, SigmaFinite (μ i)]
    (η : Measure C) [η.IsHaarMeasure] [η.IsMulRightInvariant]
    (he : η.map Subtype.val = Measure.pi μ)

include hC hL he in
/-- If a product of measures is the image of bi-invariant Haar on a
product subgroup, each factor is a bi-invariant Haar image. -/
theorem local_haar_image (i : I) :
    ∃ (ν : Measure (L i)) (_ : ν.IsHaarMeasure) (_ : ν.IsMulRightInvariant),
      ν.map Subtype.val = μ i := by
  have hc := isClosed_of_forall_mem_iff L C hC hL
  have ec := hc.isClosedEmbedding_subtypeVal
  have el := (hL i).isClosedEmbedding_subtypeVal
  choose T hT hn using fun j => exists_compact_mem_nhds (1 : G j)
  let box (s : Set (G i)) : Set C :=
    {x | x.val i ∈ s ∧ ∀ j, j ≠ i → x.val j ∈ T j}
  let b := ∏ j ∈ Finset.univ.erase i, μ j (T j)
  have mass (s : Set (G i)) : η (box s) = μ i s * b := by
    have hb : box s = Subtype.val ⁻¹' (Set.univ.pi (Function.update T i s)) := by
      rw [Set.univ_pi_update i T s (fun _ t => t)]
      rfl
    rw [hb]
    refine (ec.measurableEmbedding.map_apply η (Set.univ.pi (Function.update T i s))).symm.trans ?_
    refine (congrArg (fun m : Measure (∀ j, G j) => m (Set.univ.pi (Function.update T i s)))
      he).trans ?_
    rw [Measure.pi_pi,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have whole : box (T i) = Subtype.val ⁻¹' (Set.univ.pi T) := by
    ext x
    constructor
    · rintro ⟨hi,ho⟩ j _
      by_cases h : j = i
      · subst j; exact hi
      exact ho j h
    · intro hx
      exact ⟨hx i trivial,fun j _ => hx j trivial⟩
  have hpos : μ i (T i) * b ≠ 0 := by
    rw [← mass,whole]
    exact (Measure.measure_pos_of_mem_nhds η (continuous_subtype_val.continuousAt
      (set_pi_mem_nhds (Set.finite_univ) (fun j _ => hn j)) :
        Subtype.val ⁻¹' Set.univ.pi T ∈ 𝓝 (1 : C))).ne'
  have hfin : μ i (T i) * b ≠ ∞ := by
    rw [← mass,whole]
    exact (ec.isCompact_preimage (isCompact_univ_pi hT)).measure_lt_top.ne
  have hμ : μ i (T i) ≠ 0 := left_ne_zero_of_mul hpos
  have hb : b ≠ 0 := right_ne_zero_of_mul hpos
  have hb' : b ≠ ∞ := fun h => hfin (by rw [h,ENNReal.mul_top hμ])
  have hi (x : C) : x.val i ∈ L i := (hC _).mp x.property i
  have supp : ∀ᵐ a ∂μ i, a ∈ Set.range (Subtype.val : L i → G i) := by
    rw [ae_iff]
    apply (ENNReal.mul_left_inj hb hb').mp
    rw [← mass,zero_mul]
    have h : box {a | a ∉ Set.range (Subtype.val : L i → G i)} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x hx => hx.1 ⟨⟨_,hi x⟩,rfl⟩
    rw [h,measure_empty]
  let ν := (μ i).comap (Subtype.val : L i → G i)
  have hν : ν.map Subtype.val = μ i :=
    (el.measurableEmbedding.map_comap _).trans (Measure.restrict_eq_self_of_ae_mem supp)
  let proj (x : C) : L i := ⟨_,hi x⟩
  let cut (s : Set (L i)) : Set C :=
    {x | proj x ∈ s ∧ ∀ j, j ≠ i → x.val j ∈ T j}
  have slice (s : Set (L i)) : ν s * b = η (cut s) := by
    rw [show ν s = μ i (Subtype.val '' s) from el.measurableEmbedding.comap_apply _ _,← mass]
    congr 1
    ext x
    change ((proj x).val ∈ Subtype.val '' s ∧ _) ↔ (proj x ∈ s ∧ _)
    rw [Subtype.val_injective.mem_set_image]
  let lift (g : L i) : C := ⟨Pi.mulSingle i g.val, (hC _).mpr fun j => by
    by_cases e : j = i
    · subst j; simp
    rw [Pi.mulSingle_eq_of_ne e]
    exact (L j).one_mem⟩
  have self (g : L i) : proj (lift g) = g := Subtype.ext (Pi.mulSingle_eq_same i _)
  have other (g : L i) (j) (h : j ≠ i) : (lift g).val j = 1 := Pi.mulSingle_eq_of_ne h _
  have left : ν.IsMulLeftInvariant := by
    apply (forall_measure_preimage_mul_iff _).mp
    intro g s _
    apply (ENNReal.mul_left_inj hb hb').mp
    rw [slice,slice,← measure_preimage_mul η (lift g) (cut s)]
    congr 1
    ext x
    have hp : proj (lift g * x) = g * proj x := congrArg (· * proj x) (self g)
    simp only [cut,Set.mem_preimage,Set.mem_ofPred_eq,hp,Subgroup.coe_mul,Pi.mul_apply]
    refine and_congr Iff.rfl (forall_congr' fun j => imp_congr_right fun hj => ?_)
    rw [other g j hj,one_mul]
  have right : ν.IsMulRightInvariant := by
    apply (forall_measure_preimage_mul_right_iff _).mp
    intro g s _
    apply (ENNReal.mul_left_inj hb hb').mp
    rw [slice,slice,← measure_preimage_mul_right η (lift g) (cut s)]
    congr 1
    ext x
    have hp : proj (x * lift g) = proj x * g := congrArg (proj x * ·) (self g)
    simp only [cut,Set.mem_preimage,Set.mem_ofPred_eq,hp,Subgroup.coe_mul,Pi.mul_apply]
    refine and_congr Iff.rfl (forall_congr' fun j => imp_congr_right fun hj => ?_)
    rw [other g j hj,mul_one]
  refine ⟨ν,?_,right,hν⟩
  have hm : ν (Subtype.val ⁻¹' T i) = μ i (T i) :=
    (el.measurableEmbedding.map_apply _ _).symm.trans (congrArg (fun m => m (T i)) hν)
  apply Measure.isHaarMeasure_of_isCompact_nonempty_interior ν _
    (el.isCompact_preimage (hT i))
  · exact ⟨1,mem_interior_iff_mem_nhds.mpr (continuous_subtype_val.continuousAt (hn i))⟩
  · exact hm.trans_ne hμ
  · exact hm.trans_ne (fun h => hfin (by rw [h,ENNReal.top_mul hb]))

end Langlands.Stabilization.Geometric.OrbitalLift

universe u w
namespace Langlands.Stabilization.Geometric.HaarFamily
open OrbitalLift GeometricTests Ordinary.RationalTest LeviMeasuredPlaces
open scoped CategoryTheory.MonObj
attribute [local instance] Component.pointTopology component_group component_hausdorff
  component_locallyCompact component_secondCountable place_secondCountable place_locallyCompact
  partTopology pointSigma pointSigma_borel orbitMeasurableSpace orbitBorelSpace

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {V : Finset (Place F)} (P : HaarFamily W V)

theorem exists_local {j : M.Indices V} {x : W.domain V j} {m : QuotientMeasure x}
    (hm : P.At m) (i : V) : ∃ n : QuotientMeasure (x.val i), P.LocalAt i (j i) n := by
  obtain ⟨vol,hvol,hr,he,_⟩ := hm
  let C := twistedCentralizer (MonoidHom.id _) x.val
  let L := fun k : V => twistedCentralizer (MonoidHom.id _) (x.val k)
  let σ := fun k : V => P.image k (j k) (x.val k)
  have hσ : ∀ k, SigmaFinite (σ k) := fun k => P.finite _ _ _
  have hc : ∀ k, IsClosed (L k : Set ((M.localGroup k.val).component (j k)).points) :=
    fun k => isClosed_centralizer_id _
  obtain ⟨v,hv,hvr,hi⟩ := local_haar_image C L (mem_twistedCentralizer_pi x.val) hc σ vol he i
  let : LocallyCompactSpace (L i) := (hc i).locallyCompactSpace
  let : SecondCountableTopology (L i) := IsEmbedding.subtypeVal.secondCountableTopology
  have hvreg : v.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  have ha := P.haar i (j i)
  have har := P.right i (j i)
  have hareg : (P.ambient i (j i)).Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  obtain ⟨ν,hν⟩ := compatibleMeasureExists (L i) (hc i) (P.ambient i (j i)) v
  exact ⟨⟨ν,hν.nonzero,hν.regular,hν.right_invariant⟩,v,hv,hvr,hi,hν⟩

variable {ζ : W.Character} {T : GeometricTests ζ V} {B : DistributionBasis ζ V T}
    {δ : ζ.RegularStableClass V} {K : ArchCompact W V} (D : LeviMeasuredPlaces.{u,w} ζ K)
    (N : B.RegularNormalization)

/-- One reference per local argument, independent of which regular class
requires it. Outside the range of the Weil test keep the given measure. -/
def reference (i : V) (q : (D.places.tests i).Index) : QuotientMeasure (D.argument i q).y :=
  if h : ∃ n : QuotientMeasure (D.argument i q).y, P.LocalAt i (D.argument i q).j n then
    h.choose
  else (D.argument i q).m

theorem reference_compatible (h : P.OnLifts N) (A : D.FactorChoice δ) :
    A.WeilCompatible N (P.reference D) := by
  apply P.compatible N h
  intro p i
  have he : ∃ n : QuotientMeasure (D.argument i (A.indices p.val i)).y,
      P.LocalAt i (D.argument i (A.indices p.val i)).j n :=
    P.exists_local (P.on_transported N h A p) i
  rw [reference,dite_eq_left he]
  exact he.choose_spec

theorem factors (h : D.CoversRegular) (hw : P.OnLifts N) :
    ∃ a : ζ.RegularStableClass V → ℂˣ, ∀ δ (p : FactorChoice.Allowed δ),
      (localChoices h δ).ratio N p = a δ *
        ∏ i, localRatios h (D.shifted (P.reference D)).weight δ i (p.val i) :=
  weil_factors N _ h (fun _ => P.reference_compatible D N hw _)

end Langlands.Stabilization.Geometric.HaarFamily
