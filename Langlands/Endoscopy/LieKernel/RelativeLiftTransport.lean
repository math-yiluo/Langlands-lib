import Langlands.Endoscopy.LieKernel.RelativeDiagramSquare
import Langlands.Endoscopy.TransferFactor.InvariantUniquenessProof
import Langlands.Endoscopy.LocalDuality.InnerFormH1FiniteGalois

/-! # Lift cocycles and the splitting term under change of diagram -/

noncomputable section

namespace Langlands.Endoscopy.LieTrace.OrdinaryContext.Diagram

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LocalDuality Data Parameter Generic TransferFactor LieKernel HarmonicAnalysis
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

universe u

set_option backward.isDefEq.respectTransparency false

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {G S H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
  {C : OrdinaryContext K G S H} {y : Space H} {x : Space G} {d e : C.Diagram y x}

set_option maxHeartbeats 1100000

local notation "CBC" => CommGroupScheme.baseChange (algebraBaseMap F K)

/-- The error of Galois invariance of the ratio of two lifts, in the second cover torus. -/
structure LiftCocycle (d e : C.Diagram y x) where
  z : TwistedConjugacy.Cocycle (K ≃ₐ[F] K)
    (affinePoints e.choice.scTorus.toGrp (CommAlgCat.of F K))
  lc : IsLocallyConstant z.val
  eval : ∀ σ, scTorusPoints F K e.choice (z.val σ) = d.liftRatio e * (σ • d.liftRatio e)⁻¹

private theorem exists_lift_point [Smooth S.X.hom] (q : d.TorusComparison e) (σ : K ≃ₐ[F] K) :
    ∃ t, scTorusPoints F K e.choice t = d.liftRatio e * (σ • d.liftRatio e)⁻¹ := by
  have : IsSepClosed K := IsSepClosure.sep_closed F
  let g := coverPoints F K C.sc (d.liftRatio e)
  obtain ⟨t, ht⟩ := e.target.Z.galois_mem_of_conj d.target.Z q.φ.symm g⁻¹ (by
    intro z
    have h := q.torus (affinePointsTarget _ (CommGroupScheme.groupHom q.φ.inv)
      (CommAlgCat.of F K) z)
    have hid : affinePointsTarget _ (CommGroupScheme.groupHom q.φ.hom) (CommAlgCat.of F K)
        (affinePointsTarget _ (CommGroupScheme.groupHom q.φ.inv) (CommAlgCat.of F K) z) = z :=
      affinePointsTarget_inv_hom q.φ.symm z
    rw [hid] at h
    change torusPoints F K d.choice (affinePointsTarget _ (CommGroupScheme.groupHom q.φ.inv)
      (CommAlgCat.of F K) z) = g⁻¹ * torusPoints F K e.choice z * (g⁻¹)⁻¹
    rw [h]
    dsimp only [g]
    group) σ
  apply exists_scTorusPoints_eq F K e.choice _ t
  rw [map_mul, map_inv]
  rw [inv_inv, map_inv] at ht
  refine Eq.trans ?_ ht.symm
  change g * (coverPoints F K C.sc (σ • d.liftRatio e))⁻¹ = _
  rw [show coverPoints F K C.sc (σ • d.liftRatio e) = GaloisPoint.conjugate F K S σ g by
    change (_ ≫ d.liftRatio e) ≫ _ = _ ≫ d.liftRatio e ≫ _
    rw [Category.assoc]]

/-- A comparison gives a locally constant lift cocycle. -/
theorem TorusComparison.nonempty_liftCocycle [Smooth S.X.hom] (q : d.TorusComparison e) :
    Nonempty (d.LiftCocycle e) := by
  choose f hf using exists_lift_point q
  have hl : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro σ
    have h := InnerFormGalois.isLocallyConstant_smul (F := F) (K := K) (G := C.sc.cover)
      (d.liftRatio e)
    refine ((IsLocallyConstant.iff_eventually_eq _).mp h σ).mono fun τ hτ => ?_
    apply scTorusPoints_injective F K e.choice
    rw [hf, hf, show τ • d.liftRatio e = σ • d.liftRatio e from hτ]
  refine ⟨⟨f, ?_⟩, hl, hf⟩
  intro σ τ
  apply scTorusPoints_injective F K e.choice
  rw [map_mul, scTorusPoints_smul, hf, hf, hf]
  simp only [liftRatio, smul_mul', smul_inv', mul_smul]
  group

omit [IsSepClosure F K] in
/-- Transport of an endoscopic conjugator along the comparison of centralizers. -/
theorem CompatibleComparison.endoscopic (q : d.CompatibleComparison e)
    {h : affinePoints H (CommAlgCat.of F K)}
    {a : C.pinH.toSplitPinning.torus ≅ (CBC).obj d.target.Y.T}
    (ha : IsConjugatingIso C.pinH d.target.Y.i h a) :
    IsConjugatingIso C.pinH e.target.Y.i h (a ≪≫ (CBC).mapIso q.ψ) := by
  have hi : CommGroupScheme.groupHom ((CBC).mapIso q.ψ).hom ≫
      (GroupScheme.baseChange (algebraBaseMap F K)).map e.target.Y.i =
      (GroupScheme.baseChange (algebraBaseMap F K)).map d.target.Y.i := by
    rw [← q.inclusion, CategoryTheory.Functor.map_comp]
    rfl
  intro t
  have h := ha t
  rw [← hi] at h
  exact h

omit [IsSepClosure F K] in
/-- The square on cocharacters for an arbitrary pinned endoscopic conjugator. -/
theorem CompatibleComparison.embed (q : d.CompatibleComparison e)
    (a : C.pinH.toSplitPinning.torus ≅ (CBC).obj d.target.Y.T)
    (ν : cocharacterLattice C.pinH.toSplitPinning.torus) :
    ν ≫ (a ≪≫ (CBC).mapIso q.ψ).hom ≫ (CBC).map e.target.a.hom =
    (ν ≫ a.hom ≫ (CBC).map d.target.a.hom) ≫ (CBC).map q.φ.hom := by
  simp only [Iso.trans_hom, CategoryTheory.Functor.mapIso_hom, Category.assoc,
    ← CategoryTheory.Functor.map_comp, q.square]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private theorem transport_dual (q : d.CompatibleComparison e) (c : FactorChoice d) :
    ∃ h a, IsConjugatingIso C.pinH e.target.Y.i h a ∧
      C.jH ((c.sT.comp (cocharacterMap F K q.φ.inv).toMultiplicative).comp
        (cocharacterTransport C.pinH a e.target.a.hom).toMultiplicative) = C.datum.s := by
  obtain ⟨h, a, ha, hs⟩ := c.transport
  refine ⟨h, _, q.endoscopic ha, ?_⟩
  rw [← hs]
  apply congrArg C.jH
  refine MonoidHom.ext fun ξ => ?_
  change c.sT (Multiplicative.ofAdd ((Multiplicative.toAdd ξ ≫ (a ≪≫ (CBC).mapIso q.ψ).hom ≫
    (CBC).map e.target.a.hom) ≫ (CBC).map q.φ.inv)) =
    c.sT (Multiplicative.ofAdd (Multiplicative.toAdd ξ ≫ a.hom ≫ (CBC).map d.target.a.hom))
  rw [q.embed, Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

/-- A transported factor choice with its Tate–Nakayama correction. -/
structure TransportedFactor (q : d.CompatibleComparison e) (r : d.LiftCocycle e)
    (c : FactorChoice d) where
  target : FactorChoice e
  character : target.sT = c.sT.comp (cocharacterMap F K q.φ.inv).toMultiplicative
  κ : fixedDual (torusAction F K e.choice.scTorus)
  restriction : κ.val = scRestriction F K e.choice target.sT
  δ : ℂˣ
  pairing : HasTorusValue F K e.choice.scTorus κ (lcClass r.z r.lc) δ
  changeI : target.I = c.I * δ

/-- The change of splitting term is the pairing of the lift cocycle. -/
theorem CompatibleComparison.nonempty_transportedFactor (q : d.CompatibleComparison e)
    (r : d.LiftCocycle e) (c : FactorChoice d) : Nonempty (TransportedFactor q r c) := by
  have : IsSepClosed K := IsSepClosure.sep_closed F
  obtain ⟨hd, ha, aSc, _, κ, haSc, ⟨z, hz, hzs, rfl⟩, hκ, hv⟩ := c.splitting
  obtain ⟨κ', hκ', hp⟩ := exists_fixedDual_transport C.sc d.target.Z.maximal e.target.Z.maximal
    q.φ q.φsc (d.liftRatio e) q.torus q.sc c.sT κ hκ
  obtain ⟨χ, hχ⟩ := exists_hom_hasTorusValue_iff _ e.choice.scPreimage_isTorus κ'
  have hA := (hχ _ _).mp (hasTorusValue_torusH1Map d.choice.scPreimage_isTorus
    e.choice.scPreimage_isTorus q.φsc.hom hp hv)
  have hR := mem_rootFinset_transport_iff d.target.Z.i e.target.Z.i d.target.Z.maximal.1 q.φ
    (coverPoints F K C.sc (d.liftRatio e)) q.torus
  let w := mapCocycle _ (affinePointsTarget_smul q.φsc.hom) z
  have hw := isLocallyConstant_mapCocycle _ (affinePointsTarget_smul q.φsc.hom) z hz
  have hsplit := isSplittingCocycle_transport C.pinSC d.choice.scInclusion e.choice.scInclusion
    q.φsc (d.liftRatio e) q.sc aSc hzs (mulCocycle w r.z) (by
      intro σ
      change scTorusPoints F K e.choice (w.val σ * r.z.val σ) = _
      rw [map_mul, r.eval]
      rfl)
  refine ⟨⟨fun α => c.aData ((CBC).map q.φ.hom ≫ α), fun α hα =>
    (c.values _ ((hR α).mp hα)).trans (q.toTorusComparison.rootValue α),
    _, transport_dual q c, c.I * χ (lcClass r.z r.lc),
    hd, isADatum_transport q.φ hR ha, _, _, κ', fun α hα => ?_,
    ⟨_, isLocallyConstant_mulCocycle hw r.lc, hsplit, rfl⟩, hκ', (hχ _ _).mpr ?_⟩,
    rfl, κ', hκ', _, (hχ _ _).mpr rfl, rfl⟩
  · beta_reduce
    rw [← haSc _ ((hR α).mp hα)]
    change aSc ((CBC).map q.φsc.hom ≫ (CBC).map e.choice.scToTorus ≫ α) =
      aSc ((CBC).map d.choice.scToTorus ≫ (CBC).map q.φ.hom ≫ α)
    rw [← Category.assoc, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
      ← CategoryTheory.Functor.map_comp, baseChange_scToTorus_transport C.sc d.target.Z.maximal
        e.target.Z.maximal q.φ q.φsc (d.liftRatio e) q.torus q.sc]
  · change χ (torusH1Map F K q.φsc.hom (lcClass z hz) * lcClass r.z r.lc) = _
    rw [map_mul, hA]

end Langlands.Endoscopy.LieTrace.OrdinaryContext.Diagram
