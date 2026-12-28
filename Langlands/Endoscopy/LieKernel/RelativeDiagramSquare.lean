import Langlands.Endoscopy.LieKernel.RelativeChartTransport
import Langlands.Endoscopy.LieKernel.OrdinaryRoots
import Langlands.Endoscopy.TransferFactor.ConjugatingIsoMaximalProof
import Langlands.GroupScheme.Torus.SplitSubtorusRetract

/-! # The square of the two admissible embeddings -/

noncomputable section

namespace Langlands.Endoscopy.LieTrace.OrdinaryContext.Diagram

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open GroupScheme.Lie LocalDuality TransferFactor LieKernel HarmonicAnalysis
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

section
variable {K : Type u} [Field K]

-- The normalizer calculation of `TransferFactor.comp_eq_comp_of_weyl`, with
-- the stabilizer condition imposed directly on a tangent coordinate.
private theorem comp_eq_comp_of_tangent
    {G H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    {Tb T T' THb TH TH' : CommGroupScheme (Spec (CommRingCat.of K))}
    (ib : Tb.toGrp ⟶ G) (i : T.toGrp ⟶ G) (i' : T'.toGrp ⟶ G)
    (iHb : THb.toGrp ⟶ H) (iH : TH.toGrp ⟶ H) (iH' : TH'.toGrp ⟶ H)
    (hH : IsConnectedReductive H) (hiHb : IsMaximalTorus iHb) (hTHb : IsSplitTorus THb.toGrp)
    (hTb : IsSplitTorus Tb.toGrp)
    {J : Type u} (P : RootDatum J (characterLattice THb) (cocharacterLattice THb))
    (hP : IsRootDatumOf iHb P)
    {I : Type*} (R : RootDatum I (characterLattice Tb) (cocharacterLattice Tb))
    (hR : IsRootDatumOf ib R) (L : THb ⟶ Tb)
    (hcorr : ∀ j, ∃ a, P.coroot j ≫ L = R.coroot a ∧
      ∀ y : cocharacterLattice THb, R.toLinearMap (R.root a) (y ≫ L) = P.toLinearMap (P.root j) y)
    (e : Tb ≅ T) (e' : Tb ≅ T') (eH : THb ≅ TH) (eH' : THb ≅ TH')
    (g g' : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ G.X)
    (gH gH' : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ H.X)
    (he : CommGroupScheme.groupHom e.hom ≫ i = ib ≫ (G.innerIso g).hom)
    (he' : CommGroupScheme.groupHom e'.hom ≫ i' = ib ≫ (G.innerIso g').hom)
    (heH : CommGroupScheme.groupHom eH.hom ≫ iH = iHb ≫ (H.innerIso gH).hom)
    (heH' : CommGroupScheme.groupHom eH'.hom ≫ iH' = iHb ≫ (H.innerIso gH').hom)
    (f : TH ⟶ T) (f' : TH' ⟶ T') (hf : eH.hom ≫ f = L ≫ e.hom) (hf' : eH'.hom ≫ f' = L ≫ e'.hom)
    (φ : T ≅ T') (x : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ G.X)
    (hφ : CommGroupScheme.groupHom φ.hom ≫ i' = i ≫ (G.innerIso x).hom)
    (ψ : TH ≅ TH') (hψ : CommGroupScheme.groupHom ψ.hom ≫ iH' = iH)
    (t : lieKernel T.toGrp K) (δ : lieKernel TH.toGrp K)
    (hcent : ∀ (n : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ G.X) (τ : T ≅ T),
      IsNormalizingPoint i n τ → targetMap (CommGroupScheme.groupHom τ.hom) K t = t →
        τ = Iso.refl _)
    (hδ : targetMap (CommGroupScheme.groupHom f) K δ = t)
    (hfix : targetMap (CommGroupScheme.groupHom (ψ.hom ≫ f')) K δ =
      targetMap (CommGroupScheme.groupHom φ.hom) K t) :
    f ≫ φ.hom = ψ.hom ≫ f' := by
  -- `σ_H = e'_H⁻¹ ∘ ψ ∘ e_H` is induced by `g'_H⁻¹ g_H`
  let σH : THb ≅ THb := eH ≪≫ ψ ≪≫ eH'.symm
  have hσH : IsNormalizingPoint iHb (gH'⁻¹ * gH) σH := by
    have h1 := groupHom_inv_comp_eq_of_comp_eq eH' iH' iHb gH' heH'
    rw [IsNormalizingPoint, innerIso_mul_hom, ← Category.assoc, ← heH]
    change _ = CommGroupScheme.groupHom eH.hom ≫ CommGroupScheme.groupHom ψ.hom ≫
      CommGroupScheme.groupHom eH'.inv ≫ iHb
    rw [h1, ← hψ, Category.assoc, Category.assoc]
  obtain ⟨n, θ, hn, hθ⟩ := exists_normalizingPoint_comp_eq_of_coroots hH iHb hiHb hTHb hTb ib
    P hP R hR L hcorr hσH
  -- `f ∘ e⁻¹ ∘ θ ∘ e' = ψ ∘ f'`
  have hkey : f ≫ e.inv ≫ θ.hom ≫ e'.hom = ψ.hom ≫ f' := by
    have h2 : f ≫ e.inv = eH.inv ≫ L := by
      rw [Iso.eq_inv_comp, ← Category.assoc, hf, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    have h3 : eH'.inv ≫ L ≫ e'.hom = f' := by
      rw [← hf', Iso.inv_hom_id_assoc]
    rw [← Category.assoc, h2, Category.assoc, ← Category.assoc L, ← hθ]
    change eH.inv ≫ ((eH.hom ≫ ψ.hom ≫ eH'.inv) ≫ L) ≫ e'.hom = _
    simp only [Category.assoc, Iso.inv_hom_id_assoc, h3]
  -- `τ = φ⁻¹ ∘ e' ∘ θ ∘ e⁻¹` is induced by `x⁻¹ g' n g⁻¹` and fixes `t`
  let τ : T ≅ T := e.symm ≪≫ θ ≪≫ e' ≪≫ φ.symm
  have hτ : IsNormalizingPoint i (x⁻¹ * g' * n * g⁻¹) τ := by
    have h1 := groupHom_inv_comp_eq_of_comp_eq e i ib g he
    have h2 := groupHom_inv_comp_eq_of_comp_eq φ i' i x hφ
    rw [IsNormalizingPoint, innerIso_mul_hom, innerIso_mul_hom, innerIso_mul_hom]
    change _ = CommGroupScheme.groupHom e.inv ≫ CommGroupScheme.groupHom θ.hom ≫
      CommGroupScheme.groupHom e'.hom ≫ CommGroupScheme.groupHom φ.inv ≫ i
    have hn' : ib ≫ (G.innerIso n).hom = CommGroupScheme.groupHom θ.hom ≫ ib := hn
    rw [h2, ← Category.assoc (CommGroupScheme.groupHom e'.hom), he']
    simp only [Category.assoc]
    rw [← Category.assoc (CommGroupScheme.groupHom θ.hom), ← hn']
    simp only [Category.assoc]
    rw [← Category.assoc (CommGroupScheme.groupHom e.inv) ib, h1]
    simp only [Category.assoc]
  have hτrefl : τ = Iso.refl _ := by
    apply hcent _ _ hτ
    have hfτ : f ≫ τ.hom = (ψ.hom ≫ f') ≫ φ.inv := by
      change f ≫ e.inv ≫ θ.hom ≫ e'.hom ≫ φ.inv = _
      rw [← hkey]
      simp only [Category.assoc]
    calc targetMap (CommGroupScheme.groupHom τ.hom) K t =
        targetMap (CommGroupScheme.groupHom (f ≫ τ.hom)) K δ := by
          rw [groupHom_comp_groupHom, targetMap_comp_apply, hδ]
      _ = t := by
          rw [hfτ, groupHom_comp_groupHom, targetMap_comp_apply, hfix,
            ← targetMap_comp_apply, ← groupHom_comp_groupHom, Iso.hom_inv_id]
          apply Subtype.ext
          exact Category.comp_id _
  have hfinal : f ≫ τ.hom ≫ φ.hom = ψ.hom ≫ f' := by
    change f ≫ (e.inv ≫ θ.hom ≫ e'.hom ≫ φ.inv) ≫ φ.hom = _
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using hkey
  simpa only [hτrefl, Iso.refl_hom, Category.id_comp] using hfinal

end

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G S H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
  {C : OrdinaryContext K G S H} {y : Space H} {x : Space G}

local notation "BC" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "CBC" => CommGroupScheme.baseChange (algebraBaseMap F K)

private local instance {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] :
    IsAffineHom ((BC).obj M).X.hom := by
  change IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F K))
  infer_instance

/-- A comparison compatible with the two embeddings of the endoscopic tori. -/
structure CompatibleComparison (d e : C.Diagram y x) extends d.TorusComparison e where
  ψ : d.target.Y.T ≅ e.target.Y.T
  inclusion : CommGroupScheme.groupHom ψ.hom ≫ e.target.Y.i = d.target.Y.i
  square : d.target.a.hom ≫ φ.hom = ψ.hom ≫ e.target.a.hom

variable [IsSepClosure F K]

set_option maxHeartbeats 2200000 in
omit [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom] in
private theorem square_of_admissible [Smooth S.X.hom]
    (p : GaloisPinningData F K S) (r : GaloisPinningData F K H)
    (ℓ : cocharacterLattice r.toSplitPinning.torus →+ cocharacterLattice p.toSplitPinning.torus)
    (hRoots : ∀ i : r.toSplitPinning.rootIndex, ∃ j : p.toSplitPinning.rootIndex,
      ℓ (r.toSplitPinning.rootDatum.coroot i) = p.toSplitPinning.rootDatum.coroot j ∧
      ∀ y, r.toSplitPinning.rootDatum.toLinearMap (r.toSplitPinning.rootDatum.root i) y =
        p.toSplitPinning.rootDatum.toLinearMap (p.toSplitPinning.rootDatum.root j) (ℓ y))
    {T T' TH TH' : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : T.toGrp ⟶ S) (i' : T'.toGrp ⟶ S) (iH : TH.toGrp ⟶ H) (iH' : TH'.toGrp ⟶ H)
    (hi : IsTorus T.toGrp) (f : TH ⟶ T) (f' : TH' ⟶ T')
    (ad : IsAdmissibleEmbedding p r ℓ i iH f) (ae : IsAdmissibleEmbedding p r ℓ i' iH' f')
    (φ : T ≅ T') (ψ : TH ≅ TH') (hψ : CommGroupScheme.groupHom ψ.hom ≫ iH' = iH)
    (b : affinePoints S (CommAlgCat.of F K))
    (hb : ∀ z, affinePointsTarget T'.toGrp i' (CommAlgCat.of F K)
      (affinePointsTarget T.toGrp (CommGroupScheme.groupHom φ.hom) (CommAlgCat.of F K) z) =
      b * affinePointsTarget T.toGrp i (CommAlgCat.of F K) z * b⁻¹)
    (t : lieKernel ((CBC).obj T).toGrp K) (δ : lieKernel ((CBC).obj TH).toGrp K)
    (hcent : ∀ (n : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ ((BC).obj S).X)
      (τ : (CBC).obj T ≅ (CBC).obj T), IsNormalizingPoint ((BC).map i) n τ →
      targetMap (CommGroupScheme.groupHom τ.hom) K t = t → τ = Iso.refl _)
    (hδ : targetMap (CommGroupScheme.groupHom ((CBC).map f)) K δ = t)
    (hfix : targetMap (CommGroupScheme.groupHom ((CBC).map ψ.hom ≫ (CBC).map f')) K δ =
      targetMap (CommGroupScheme.groupHom ((CBC).map φ.hom)) K t) :
    f ≫ φ.hom = ψ.hom ≫ f' := by
  have : IsSepClosed K := IsSepClosure.sep_closed F
  obtain ⟨g, a, gH, aH, ha, haH, hf⟩ := ad
  obtain ⟨g', a', gH', aH', ha', haH', hf'⟩ := ae
  let L := aH.hom ≫ (CBC).map f ≫ a.inv
  have hL (ν : cocharacterLattice r.toSplitPinning.torus) : ν ≫ L = ℓ ν := by
    dsimp only [L]
    rw [← Category.assoc aH.hom, ← Category.assoc ν, hf, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have hfd : aH.hom ≫ (CBC).map f = L ≫ a.hom := by simp [L]
  have hfe : aH'.hom ≫ (CBC).map f' = L ≫ a'.hom := by
    apply IsSplitTorus.hom_ext_of_cocharacters_over_field r.toSplitPinning.isSplitTorus
    intro ν
    rw [hf', ← Category.assoc ν L, hL]
  have hφ := (baseChange_comp_innerIso i i' hi φ
    b hb).symm
  have hψK : CommGroupScheme.groupHom ((CBC).mapIso ψ).hom ≫ (BC).map iH' =
      (BC).map iH := by
    rw [← hψ, CategoryTheory.Functor.map_comp]
    rfl
  have hw := comp_eq_comp_of_tangent p.toSplitPinning.inclusion ((BC).map i)
    ((BC).map i') r.toSplitPinning.inclusion ((BC).map iH)
    ((BC).map iH') r.toSplitPinning.isConnectedReductive
    r.toSplitPinning.isMaximalTorus r.toSplitPinning.isSplitTorus
    p.toSplitPinning.isSplitTorus r.toSplitPinning.rootDatum
    r.toSplitPinning.isRootDatum p.toSplitPinning.rootDatum
    p.toSplitPinning.isRootDatum L (by
      intro j
      obtain ⟨i, hi, hr⟩ := hRoots j
      exact ⟨i, (hL _).trans hi, fun ν => by rw [hL]; exact (hr ν).symm⟩)
    a a' aH aH' ((basePoints F K S).symm g) ((basePoints F K S).symm g')
    ((basePoints F K H).symm gH) ((basePoints F K H).symm gH')
    ha.groupHom_comp_baseChange_eq ha'.groupHom_comp_baseChange_eq
    haH.groupHom_comp_baseChange_eq haH'.groupHom_comp_baseChange_eq
    ((CBC).map f) ((CBC).map f') hfd hfe ((CBC).mapIso φ) ((basePoints F K S).symm b) hφ
    ((CBC).mapIso ψ) hψK t δ hcent hδ hfix
  let := GaloisCocharacterDescent.faithful_algebraPullback F K
  apply Additive.toMul.injective
  apply (BC).map_injective
  change CommGroupScheme.groupHom ((CBC).map (f ≫ φ.hom)) =
    CommGroupScheme.groupHom ((CBC).map (ψ.hom ≫ f'))
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  exact congrArg CommGroupScheme.groupHom hw

/-- Root compatibility makes the comparison square commute for every pair of diagrams. -/
theorem nonempty_compatibleComparison (d e : C.Diagram y x) (hS : IsConnectedReductive S)
    (hRoots : C.CarriesRoots) : Nonempty (d.CompatibleComparison e) := by
  have : Smooth S.X.hom := hS.smooth
  obtain ⟨q⟩ := d.nonempty_torusComparison e
  obtain ⟨ψ, hψ, hp⟩ := d.target.Y.exists_iso e.target.Y
  refine ⟨q, ψ, hψ, ?_⟩
  refine square_of_admissible C.pinS C.pinH C.ell.toAddMonoidHom hRoots
    d.target.Z.i e.target.Z.i d.target.Y.i e.target.Y.i d.target.Z.maximal.1
    d.target.a.hom e.target.a.hom d.target.admissible e.target.admissible q.φ ψ hψ
    (coverPoints F K C.sc (d.liftRatio e)) q.torus
    (d.target.Z.geometricPoint K) (d.target.Y.geometricPoint K)
    (fun _ _ hn hfix => (d.target.Z.normalizer_of_fixes hn hfix).2)
    (d.target.Y.geometricPoint_map d.target.Z _ d.target.point) ?_
  rw [groupHom_comp_groupHom, targetMap_comp_apply,
    d.target.Y.geometricPoint_map e.target.Y _ hp,
    e.target.Y.geometricPoint_map e.target.Z _ e.target.point,
    d.target.Z.geometricPoint_map e.target.Z _ q.point]

end Langlands.Endoscopy.LieTrace.OrdinaryContext.Diagram
