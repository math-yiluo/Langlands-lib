import Langlands.Endoscopy.LieTrace.OrdinaryDualPoint
import Langlands.Endoscopy.LieTrace.OrdinaryToralChart
import Langlands.Endoscopy.LieTrace.OrdinaryAbsolute
import Langlands.Endoscopy.LieKernel.RelativeFactorChoice
import Langlands.Endoscopy.LocalDuality.NormalizerCocycleRealizationReductionProof
import Langlands.Endoscopy.LocalDuality.MaximalTorusQuotientProof
import Langlands.Endoscopy.TransferFactor.ConjugatingIsoRootsProof

/-! # The adjusted dual point on an ordinary image torus -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace.OrdinaryContext

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Multiplicative Weighted Weighted.RationalLie
open LocalDuality Data Parameter Generic TransferFactor LieKernel GroupScheme.StarActionIndependence
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 12000

variable {F K : Type} [Field F] [Field K] [Algebra F K] [IsAlgClosed K]
  {G S H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
  {C : OrdinaryContext K G S H} {y : Space H} {z : Space S} {x : Space G}
  {kpt : PinnedDualTorus C.pinS}

local notation "BC" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "CBC" => CommGroupScheme.baseChange (algebraBaseMap F K)
local notation "PH" => C.pinH.toSplitPinning

/-- Coordinates on the target dual torus in every endoscopic diagonalization. -/
def ImageAt.RealizesDual (D : C.ImageAt y z) (kpt : PinnedDualTorus C.pinS)
    (r : fixedDual (torusAction F K D.Z.T)) : Prop :=
  ∀ (g : affinePoints H (CommAlgCat.of F K)) (e : (PH).torus ≅ (CBC).obj D.Y.T),
    IsConjugatingIso C.pinH D.Y.i g e →
    ∀ ν : cocharacterLattice (PH).torus,
      r.val (ofAdd (cocharacterTransport C.pinH e D.a.hom ν)) = kpt (ofAdd (C.ell ν))

omit [IsAlgClosed K] in
private theorem IsAdjustedPoint.endoscopic_eq (hk : C.IsAdjustedPoint kpt) (hr : C.CarriesRoots)
    {a b : cocharacterLattice (PH).torus} (hm : a - b ∈ (PH).rootDatum.corootSpan ℤ) :
    kpt (ofAdd (C.ell a)) = kpt (ofAdd (C.ell b)) := by
  rw [← div_eq_one, ← map_div, ← ofAdd_sub, ← map_sub]
  generalize a - b = m at hm ⊢
  induction hm using Submodule.span_induction with
  | mem m h =>
    obtain ⟨i, rfl⟩ := h
    obtain ⟨j, hj, -⟩ := hr i
    rw [hj]
    exact (hk.subsystem hr j).mpr ⟨i, hj⟩
  | zero => simp
  | add m n _ _ hm hn => rw [map_add, ofAdd_add, map_mul, hm, hn, one_mul]
  | smul r m _ hm => rw [map_zsmul, ofAdd_zsmul, map_zpow, hm, one_zpow]

private theorem IsAdjustedPoint.transported_fixed (hk : C.IsAdjustedPoint kpt) (hr : C.CarriesRoots)
    {D : C.ImageAt y z} {g : affinePoints H (CommAlgCat.of F K)}
    {e : (PH).torus ≅ (CBC).obj D.Y.T} (he : IsConjugatingIso C.pinH D.Y.i g e)
    (σ : K ≃ₐ[F] K) (ν : cocharacterLattice (PH).torus) :
    kpt (ofAdd (C.ell (torusAction F K D.Y.T σ (ν ≫ e.hom) ≫ e.inv))) =
      kpt (ofAdd (C.ell ν)) := by
  have hg : IsConjugatingPoint (C := (CBC).obj C.pinH.torus) (C' := (CBC).obj D.Y.T)
      ((BC).map C.pinH.inclusion) ((BC).map D.Y.i) (GeometricLie.sectionOver K g) e :=
    he.hom_eq.symm
  have hσ := hg.baseChange_descent (algebraBaseMap F K) (galoisBaseMap F K σ)
    (galoisBaseMap_over F K σ) C.pinH.inclusion D.Y.i
  have hm := AlgebraicFundamentalGroup.IsNormalizingPoint.sub_mem_corootSpan
    (PH).isConnectedReductive (PH).isSplitTorus (PH).isMaximalTorus (PH).isRootDatum
    (isNormalizingPoint_of_isConjugatingPoint C.pinH (hσ.mul hg.inv))
    (torusAction F K C.pinH.torus σ ν)
  have hf := DFunLike.congr_fun (hk.2 σ⁻¹) (ofAdd ν)
  change kpt (ofAdd (C.ell (torusAction F K C.pinH.torus (σ⁻¹)⁻¹ ν))) = kpt (ofAdd (C.ell ν)) at hf
  rw [inv_inv] at hf
  refine Eq.trans (hk.endoscopic_eq hr ?_) hf
  rw [torusAction, NormalizerCocycleRealizationReductionProof.galoisRepresentation_comp_hom,
    Category.assoc]
  exact hm

omit [IsAlgClosed K] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
private theorem ImageAt.transport_surjective (D : C.ImageAt y z)
    (e : (PH).torus ≅ (CBC).obj D.Y.T) :
    Function.Surjective (cocharacterTransport C.pinH e D.a.hom) := by
  let a := (CBC).mapIso D.a
  intro ν
  refine ⟨ν ≫ a.inv ≫ e.inv, ?_⟩
  change (ν ≫ a.inv ≫ e.inv) ≫ e.hom ≫ a.hom = ν
  simp

/-- An adjusted dual parameter determines a unique fixed point on the target torus. -/
theorem IsAdjustedPoint.existsUnique_realizesDual [IsSepClosure F K]
    (hk : C.IsAdjustedPoint kpt) (hr : C.CarriesRoots)
    (D : C.ImageAt y z) : ∃! r, D.RealizesDual kpt r := by
  obtain ⟨-, -, g, e, -, he, -⟩ := D.admissible
  let a := (CBC).mapIso D.a
  let t := (dualCongr C.ell).symm kpt
  let r := t.comp (Preadditive.rightComp _ (a.inv ≫ e.inv)).toMultiplicative
  have hv (ν : cocharacterLattice (PH).torus) :
      r (ofAdd (cocharacterTransport C.pinH e D.a.hom ν)) = kpt (ofAdd (C.ell ν)) := by
    change kpt (ofAdd (C.ell ((ν ≫ e.hom ≫ a.hom) ≫ a.inv ≫ e.inv))) = _
    simp
  have hf : r ∈ fixedDual (torusAction F K D.Z.T) := by
    intro σ b
    obtain ⟨ν, rfl⟩ := D.transport_surjective e b
    rw [hv]
    change kpt (ofAdd (C.ell (torusAction F K D.Z.T σ
      (ν ≫ e.hom ≫ (CBC).map D.a.hom) ≫ a.inv ≫ e.inv))) = _
    rw [← Category.assoc ν, torusAction, cocharacterLattice.galoisRepresentation_postcompose]
    change kpt (ofAdd (C.ell ((torusAction F K D.Y.T σ (ν ≫ e.hom) ≫ a.hom) ≫ a.inv ≫ e.inv))) = _
    rw [Category.assoc, a.hom_inv_id_assoc]
    exact hk.transported_fixed hr (D := D) he σ ν
  refine ⟨⟨r, hf⟩, ?_, ?_⟩
  · intro g' e' he' ν
    change r (ofAdd (cocharacterTransport C.pinH e' D.a.hom ν)) = _
    rw [← cocharacterTransport_trans C.pinH e e' D.a.hom ν, hv]
    exact hk.endoscopic_eq hr (sub_mem_corootSpan_of_isConjugatingIso C.pinH he he' ν)
  · intro r' h'
    apply Subtype.ext
    refine MonoidHom.ext fun b => ?_
    change r'.val (ofAdd b.toAdd) = r (ofAdd b.toAdd)
    obtain ⟨ν, hν⟩ := D.transport_surjective e b.toAdd
    rw [← hν, hv, h' g e he]

variable [IsSepClosure F K] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {d : C.Diagram y x} {r : fixedDual (torusAction F K d.target.Z.T)}

omit [IsAlgClosed K] in
/-- Central adjustment leaves the restriction of the factor parameter to the
    simply connected cover unchanged. -/
theorem FactorChoice.restriction_eq (c : FactorChoice d) (hk : C.IsAdjustedPoint kpt)
    (hr : d.target.RealizesDual kpt r) :
    scRestriction F K d.choice r.val = scRestriction F K d.choice c.sT := by
  obtain ⟨g, e, gH, eH, he, heH, ha⟩ := d.target.admissible
  obtain ⟨_, _, hj⟩ := C.dualH
  have ht := hj.1.injective ((c.transport_eq heH).trans C.dualEmbedding_dualPoint.symm)
  have hh (ν : cocharacterLattice C.pinS.toSplitPinning.torus) :
      r.val (ofAdd (ν ≫ e.hom)) = kpt (ofAdd ν) ∧
      c.sT (ofAdd (ν ≫ e.hom)) = C.dualPoint (ofAdd ν) := by
    obtain ⟨m, rfl⟩ := C.ell.surjective ν
    have h : cocharacterTransport C.pinH eH d.target.a.hom m = C.ell m ≫ e.hom := ha m
    rw [← h]
    exact ⟨hr gH eH heH m, DFunLike.congr_fun ht (ofAdd m)⟩
  have hS : IsConnectedReductive S := IsConnectedReductive.of_fieldExtension C.pinS.isConnectedReductive
  have hsq := ConjugatingIsoRoots.square C.pinS d.target.Z.i g e he
  have hP := IsRootDatumOf.torusTransport e _ hsq C.pinS.toSplitPinning.isRootDatum
  let P := torusTransportRootDatum e C.pinS.toSplitPinning.rootDatum
  have hspan := d.choice.corootImage_eq_corootSpan hS (P := P) hP
  refine MonoidHom.ext fun b => ?_
  change r.val (ofAdd (d.choice.corootMap K b.toAdd)) = c.sT (ofAdd (d.choice.corootMap K b.toAdd))
  have hb : d.choice.corootMap K b.toAdd ∈ P.corootSpan ℤ := by
    rw [← hspan]
    exact ⟨b.toAdd, rfl⟩
  generalize d.choice.corootMap K b.toAdd = m at hb ⊢
  induction hb using Submodule.span_induction with
  | mem m h =>
    obtain ⟨i, rfl⟩ := h
    obtain ⟨h₁, h₂⟩ := hh (C.pinS.toSplitPinning.rootDatum.coroot i)
    exact h₁.trans ((hk.coroot i).trans h₂.symm)
  | zero => simp
  | add m n _ _ hm hn => rw [ofAdd_add, map_mul, map_mul, hm, hn]
  | smul a m _ hm => rw [ofAdd_zsmul, map_zpow, map_zpow, hm]

omit [IsAlgClosed K] in
/-- On the target torus the single absolute factor pairs the image of the
    splitting class divided by the image of the lift class with the adjusted point. -/
theorem Diagram.AbsoluteValue.pairing {v : ℂˣ} (hv : d.AbsoluteValue v)
    (hk : C.IsAdjustedPoint kpt) (hr : d.target.RealizesDual kpt r) :
    ∃ (c : FactorChoice d) (A : splitCharacters F K d.choice.scTorus → Kˣ)
      (s t : TwistedConjugacy.Cocycle (K ≃ₐ[F] K)
        (affinePoints d.choice.scTorus.toGrp (CommAlgCat.of F K)))
      (hs : IsLocallyConstant s.val) (ht : IsLocallyConstant t.val),
      (∀ α ∈ rootFinset K d.target.Z.i, A (characterLattice.precompose
        ((CBC).map d.choice.scToTorus) α) = c.aData α) ∧
      IsSplittingCocycle C.pinSC d.choice.scInclusion A s ∧
      (∀ σ, scTorusPoints F K d.choice (t.val σ) = d.lift * (σ • d.lift)⁻¹) ∧
      HasTorusValue F K d.target.Z.T r
        (torusH1Map F K d.choice.scToTorus (lcClass s hs / lcClass t ht)) v := by
  obtain ⟨c, t, ht, κ, w, hl, hκ, hw, rfl⟩ := hv
  obtain ⟨-, -, A, a, κ', hA, ⟨s, hs, hsc, rfl⟩, hκ', hI⟩ := c.splitting
  have he : κ' = κ := Subtype.ext (hκ'.trans hκ.symm)
  subst κ'
  refine ⟨c, A, s, t, hs, ht, hA, hsc, hl, ?_⟩
  have hp : IsDualPullback F K d.choice.scToTorus κ r := by
    intro m
    rw [hκ, ← c.restriction_eq hk hr]
    rfl
  apply hasTorusValue_torusH1Map d.choice.scPreimage_isTorus d.target.Z.maximal.1
    d.choice.scToTorus hp
  obtain ⟨χ, hχ⟩ := exists_hom_hasTorusValue_iff _ d.choice.scPreimage_isTorus κ
  rw [hχ, map_div, (hχ _ _).mp hI, (hχ _ _).mp hw]

end Langlands.Endoscopy.LieTrace.OrdinaryContext
