import Langlands.Endoscopy.LieKernel.RelativeLiftTransport

/-! # Transport of the relative value for ordinary Lie diagrams -/

noncomputable section

namespace Langlands.Endoscopy.LieTrace.OrdinaryContext

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LocalDuality Data Parameter Generic TransferFactor LieKernel HarmonicAnalysis
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

universe u

set_option backward.isDefEq.respectTransparency false

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G S H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
  {C : OrdinaryContext K G S H} {y : Space H} {x : Space G} {d e : C.Diagram y x}

set_option maxHeartbeats 1600000

local notation "CBC" => CommGroupScheme.baseChange (algebraBaseMap F K)

variable {y' : Space H} {x' : Space G} {d' e' : C.Diagram y' x'}
  {U : CommGroupScheme (Spec (CommRingCat.of F))}

local notation "P" => CommAlgCat.of F K

namespace Diagram.CompatibleComparison

/-- The map from the new cover torus to the same invariant quotient. -/
def leg (q : d.CompatibleComparison e) (f : d.choice.scTorus ⟶ U) : e.choice.scTorus ⟶ U :=
  q.φsc.inv ≫ f

/-- The transported map on points sends the image of a point to its old value. -/
theorem leg_apply (q : d.CompatibleComparison e) (f : d.choice.scTorus ⟶ U)
    (t : affinePoints d.choice.scTorus.toGrp P) :
    affinePointsTarget _ (CommGroupScheme.groupHom (q.leg f)) P
      (affinePointsTarget _ (CommGroupScheme.groupHom q.φsc.hom) P t) =
    affinePointsTarget _ (CommGroupScheme.groupHom f) P t := by
  rw [leg, groupHom_comp_groupHom, TransferFactor.affinePointsTarget_comp,
    affinePointsTarget_inv_hom]

private theorem central_iff (q : d.CompatibleComparison e)
    (t : affinePoints d.choice.scTorus.toGrp P) (z : Subgroup.center (Lie.AffinePoints C.sc.cover K)) :
    scTorusPoints F K e.choice
      (affinePointsTarget _ (CommGroupScheme.groupHom q.φsc.hom) P t) = z.val ↔
    scTorusPoints F K d.choice t = z.val := by
  rw [q.sc]
  have h : d.liftRatio e * z.val * (d.liftRatio e)⁻¹ = z.val := by
    rw [(Subgroup.mem_center_iff.mp z.property) (d.liftRatio e), mul_inv_cancel_right]
  exact ⟨fun he => mul_left_cancel (mul_right_cancel (he.trans h.symm)), fun he => by rw [he, h]⟩

private theorem onto_sc (q : d.CompatibleComparison e) (t : affinePoints e.choice.scTorus.toGrp P) :
    ∃ s, affinePointsTarget _ (CommGroupScheme.groupHom q.φsc.hom) P s = t :=
  ⟨_, affinePointsTarget_inv_hom q.φsc.symm t⟩

/-- The antidiagonal center and the quotient are unchanged by the two conjugations. -/
theorem quotient (q : d.CompatibleComparison e) (q' : d'.CompatibleComparison e')
    {l : d.choice.scTorus ⟶ U} {m : d'.choice.scTorus ⟶ U}
    (h : IsInvariantQuotient F K d.choice.scInclusion d'.choice.scInclusion l m) :
    IsInvariantQuotient F K e.choice.scInclusion e'.choice.scInclusion (q.leg l) (q'.leg m) := by
  refine ⟨h.isTorus, fun u => ?_, fun t t' => ?_⟩
  · obtain ⟨a, b, hab⟩ := h.onto u
    refine ⟨affinePointsTarget _ (CommGroupScheme.groupHom q.φsc.hom) P a,
      affinePointsTarget _ (CommGroupScheme.groupHom q'.φsc.hom) P b, ?_⟩
    rw [leg_apply, leg_apply, hab]
  · obtain ⟨a, rfl⟩ := q.onto_sc t
    obtain ⟨b, rfl⟩ := q'.onto_sc t'
    rw [leg_apply, leg_apply, h.kernel]
    apply exists_congr
    intro z
    exact and_congr (q.central_iff a z⁻¹).symm (q'.central_iff b z).symm

variable [IsSepClosure F K]

private theorem coroot_back (q : d.CompatibleComparison e) (ν : e.choice.scLattice K) :
    d.choice.corootMap K (cocharacterMap F K q.φsc.inv ν) =
    e.choice.corootMap K ν ≫ (CBC).map q.φ.inv := by
  change (ν ≫ (CBC).map q.φsc.inv) ≫ (CBC).map d.choice.scToTorus =
    (ν ≫ (CBC).map e.choice.scToTorus) ≫ (CBC).map q.φ.inv
  rw [Category.assoc, Category.assoc, baseChange_scToTorus_transport_inv C.sc d.target.Z.maximal
    e.target.Z.maximal q.φ q.φsc (d.liftRatio e) q.torus q.sc]

private theorem coroot_forward (q : d.CompatibleComparison e) (ν : d.choice.scLattice K) :
    e.choice.corootMap K (cocharacterMap F K q.φsc.hom ν) =
    d.choice.corootMap K ν ≫ (CBC).map q.φ.hom := by
  change (ν ≫ (CBC).map q.φsc.hom) ≫ (CBC).map e.choice.scToTorus =
    (ν ≫ (CBC).map d.choice.scToTorus) ≫ (CBC).map q.φ.hom
  rw [Category.assoc, Category.assoc, ← CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.map_comp, baseChange_scToTorus_transport C.sc d.target.Z.maximal
    e.target.Z.maximal q.φ q.φsc (d.liftRatio e) q.torus q.sc]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private theorem restrict_leg (q : d.CompatibleComparison e) {r : d.LiftCocycle e}
    {c : FactorChoice d} (b : TransportedFactor q r c) (l : d.choice.scTorus ⟶ U)
    (κ : fixedDual (torusAction F K U))
    (h : ∀ ν, κ.val (Multiplicative.ofAdd (ν ≫ (CBC).map l)) =
      c.sT (Multiplicative.ofAdd (d.choice.corootMap K ν))) (ν : e.choice.scLattice K) :
    κ.val (Multiplicative.ofAdd (ν ≫ (CBC).map (q.leg l))) =
      b.target.sT (Multiplicative.ofAdd (e.choice.corootMap K ν)) := by
  have he := h (cocharacterMap F K q.φsc.inv ν)
  rw [q.coroot_back] at he
  rw [leg, CategoryTheory.Functor.map_comp, ← Category.assoc, b.character]
  exact he

/-- Conjugate the comparison of the two cover lattices while keeping the dual element of
    the quotient fixed. -/
theorem su (q : d.CompatibleComparison e) (q' : d'.CompatibleComparison e')
    {r : d.LiftCocycle e} {r' : d'.LiftCocycle e'} {c : FactorChoice d} {c' : FactorChoice d'}
    (b : TransportedFactor q r c) (b' : TransportedFactor q' r' c')
    {l : d.choice.scTorus ⟶ U} {m : d'.choice.scTorus ⟶ U}
    (κ : fixedDual (torusAction F K U))
    (hs : IsSUElement C.sc C.pinS C.pinH C.ell.toAddMonoidHom d.target.Z.i d.target.Z.maximal
      d'.target.Z.i d'.target.Z.maximal d.target.Y.i d'.target.Y.i
      d.target.a.hom d'.target.a.hom l m c.sT c'.sT κ.val) :
    IsSUElement C.sc C.pinS C.pinH C.ell.toAddMonoidHom e.target.Z.i e.target.Z.maximal
      e'.target.Z.i e'.target.Z.maximal e.target.Y.i e'.target.Y.i
      e.target.a.hom e'.target.a.hom (q.leg l) (q'.leg m) b.target.sT b'.target.sT κ.val := by
  obtain ⟨g, g', a, a', h, h', u, u', φ, ha, ha', hu, hu', hf, hf', hφ, hl, hm, htriv⟩ := hs
  let φ' := (cocharacterMap F K q'.φsc.hom).comp (φ.comp (cocharacterMap F K q.φsc.inv))
  refine ⟨_, _, _, _, h, h', _, _, φ',
    isConjugatingIso_trans C.pinS d.target.Z.i e.target.Z.i q.φ
      (coverPoints F K C.sc (d.liftRatio e)) q.torus ha,
    isConjugatingIso_trans C.pinS d'.target.Z.i e'.target.Z.i q'.φ
      (coverPoints F K C.sc (d'.liftRatio e')) q'.torus ha',
    q.endoscopic hu, q'.endoscopic hu', fun ν => ?_, fun ν => ?_, fun ν => ?_,
    q.restrict_leg b l κ hl, q'.restrict_leg b' m κ hm, fun t ν n hn ht => ?_⟩
  · rw [q.embed, hf, Category.assoc]
    rfl
  · rw [q'.embed, hf', Category.assoc]
    rfl
  · change e'.choice.corootMap K (cocharacterMap F K q'.φsc.hom
      (φ (cocharacterMap F K q.φsc.inv ν))) = _
    rw [q'.coroot_forward, hφ, q.coroot_back]
    simp only [Iso.trans_inv, Iso.trans_hom, CategoryTheory.Functor.mapIso_inv,
      CategoryTheory.Functor.mapIso_hom, Category.assoc]
  · apply htriv t (cocharacterMap F K q.φsc.inv ν) n hn
    rw [ht]
    change (φ (cocharacterMap F K q.φsc.inv ν) ≫ (CBC).map q'.φsc.hom) ≫
      (CBC).map (q'.φsc.inv ≫ m) - ν ≫ (CBC).map (q.φsc.inv ≫ l) =
      _ - (ν ≫ (CBC).map q.φsc.inv) ≫ (CBC).map l
    rw [Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_assoc,
      CategoryTheory.Functor.map_comp (CBC) q.φsc.inv l, Category.assoc]

omit [IsSepClosure F K] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem lift_point (q : d.CompatibleComparison e) (r : d.LiftCocycle e)
    (σ : K ≃ₐ[F] K) (t : affinePoints d.choice.scTorus.toGrp P)
    (ht : scTorusPoints F K d.choice t = d.lift * C.u σ * (σ • d.lift)⁻¹) :
    scTorusPoints F K e.choice
      (affinePointsTarget _ (CommGroupScheme.groupHom q.φsc.hom) P t * r.z.val σ) =
      e.lift * C.u σ * (σ • e.lift)⁻¹ := by
  rw [map_mul, q.sc, ht, r.eval]
  simp only [liftRatio, smul_mul', smul_inv']
  group

omit [IsSepClosure F K] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The new relative invariant differs by the inverse of the first lift class
and the second lift class, each mapped to the same quotient. -/
theorem cocycle (q : d.CompatibleComparison e) (q' : d'.CompatibleComparison e')
    (r : d.LiftCocycle e) (r' : d'.LiftCocycle e')
    {l : d.choice.scTorus ⟶ U} {m : d'.choice.scTorus ⟶ U}
    {z : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints U.toGrp P)}
    (hz : IsLocallyConstant z.val) (hc : RelativeCocycle d d' l m z) :
    ∃ (w : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints U.toGrp P))
      (hw : IsLocallyConstant w.val), RelativeCocycle e e' (q.leg l) (q'.leg m) w ∧
      lcClass w hw = lcClass z hz * (torusH1Map F K (q.leg l) (lcClass r.z r.lc))⁻¹ *
        torusH1Map F K (q'.leg m) (lcClass r'.z r'.lc) := by
  obtain ⟨t, t', ht⟩ := hc
  let a := mapCocycle _ (affinePointsTarget_smul (q.leg l)) r.z
  let a' := mapCocycle _ (affinePointsTarget_smul (q'.leg m)) r'.z
  have ha := isLocallyConstant_mapCocycle _ (affinePointsTarget_smul (q.leg l)) r.z r.lc
  have ha' := isLocallyConstant_mapCocycle _ (affinePointsTarget_smul (q'.leg m)) r'.z r'.lc
  refine ⟨mulCocycle (mulCocycle z (invCocycle a)) a',
    isLocallyConstant_mulCocycle
      (isLocallyConstant_mulCocycle hz (isLocallyConstant_invCocycle ha)) ha', ?_, rfl⟩
  refine ⟨_, _, fun σ => ⟨q.lift_point r σ (t σ) (ht σ).1,
    q'.lift_point r' σ (t' σ) (ht σ).2.1, ?_⟩⟩
  change z.val σ *
    (affinePointsTarget _ (CommGroupScheme.groupHom (q.leg l)) P (r.z.val σ))⁻¹ *
    affinePointsTarget _ (CommGroupScheme.groupHom (q'.leg m)) P (r'.z.val σ) = _
  rw [(ht σ).2.2, map_mul, map_mul, leg_apply, leg_apply, mul_inv_rev]
  exact (show ∀ a b c d : affinePoints U.toGrp P, a * b * c * d = c * a * (b * d) from
    fun a b c d => by rw [mul_comm (a * b) c, mul_assoc, mul_assoc, mul_assoc]) _ _ _ _

private theorem pairing (q : d.CompatibleComparison e)
    {r : d.LiftCocycle e} {c : FactorChoice d} (b : TransportedFactor q r c)
    (l : d.choice.scTorus ⟶ U) (hU : IsTorus U.toGrp) (κ : fixedDual (torusAction F K U))
    (h : ∀ ν, κ.val (Multiplicative.ofAdd (ν ≫ (CBC).map (q.leg l))) =
      b.target.sT (Multiplicative.ofAdd (e.choice.corootMap K ν))) :
    HasTorusValue F K U κ (torusH1Map F K (q.leg l) (lcClass r.z r.lc)) b.δ := by
  refine hasTorusValue_torusH1Map e.choice.scPreimage_isTorus hU (q.leg l) ?_ b.pairing
  intro ν
  rw [b.restriction, h]
  rfl

/-- Transport both diagrams and the whole relative value witness. -/
theorem transport [Smooth S.X.hom] (q : d.CompatibleComparison e) (q' : d'.CompatibleComparison e')
    {v : ℂ} (hv : RelativeValue d d' v) : RelativeValue e e' v := by
  obtain ⟨c, c', U, l, m, z, hz, κ, III, hu, hc, hs, hIII, rfl⟩ := hv
  obtain ⟨r⟩ := q.toTorusComparison.nonempty_liftCocycle
  obtain ⟨r'⟩ := q'.toTorusComparison.nonempty_liftCocycle
  obtain ⟨b⟩ := q.nonempty_transportedFactor r c
  obtain ⟨b'⟩ := q'.nonempty_transportedFactor r' c'
  obtain ⟨w, hw, hwc, hwz⟩ := q.cocycle q' r r' hz hc
  have hs' := q.su q' b b' κ hs
  refine ⟨b.target, b'.target, U, q.leg l, q'.leg m, w, hw, κ, III * b.δ⁻¹ * b'.δ,
    q.quotient q' hu, hwc, hs', ?_, ?_⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hl, hm, _⟩ := hs'
    obtain ⟨χ, hχ⟩ := exists_hom_hasTorusValue_iff U hu.isTorus κ
    have ha := (hχ _ _).mp (q.pairing b l hu.isTorus κ hl)
    have ha' := (hχ _ _).mp (q'.pairing b' m hu.isTorus κ hm)
    rw [hχ, hwz, map_mul, map_mul, map_inv, (hχ _ _).mp hIII, ha, ha']
  · rw [b.changeI, b'.changeI]
    congr 1
    simp [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]

end Diagram.CompatibleComparison

variable [IsSepClosure F K] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [LocallyOfFiniteType G.X.hom]

/-- In a context carrying roots and coroots, any other two diagrams for the same
pairs admit the same relative value. -/
theorem RelativeValue.transport (hS : IsConnectedReductive S) (hRoots : C.CarriesRoots)
    (e : C.Diagram y x) (e' : C.Diagram y' x') {v : ℂ} (hv : RelativeValue d d' v) :
    RelativeValue e e' v := by
  have : Smooth S.X.hom := hS.smooth
  obtain ⟨q⟩ := d.nonempty_compatibleComparison e hS hRoots
  obtain ⟨q'⟩ := d'.nonempty_compatibleComparison e' hS hRoots
  exact q.transport q' hv

end Langlands.Endoscopy.LieTrace.OrdinaryContext
