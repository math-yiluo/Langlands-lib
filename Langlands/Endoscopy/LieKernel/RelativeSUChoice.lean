import Langlands.Endoscopy.LieKernel.OrdinaryRoots
import Langlands.Endoscopy.LieKernel.RelativeFactorChoice
import Langlands.Endoscopy.Rigid.LanglandsShelstadTransferProof
import Langlands.Endoscopy.Rigid.CentralTorusRoots
import Langlands.Endoscopy.TransferFactor.WeylTwistCorootSpan

/-! # Comparing the characters of the relative quotient -/

noncomputable section

namespace Langlands.Endoscopy.LieTrace.OrdinaryContext

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LocalDuality Data Parameter Generic TransferFactor LieKernel HarmonicAnalysis Rigid
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G S H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
  {C : OrdinaryContext K G S H} {y y' : Space H} {x x' : Space G}
  {d : C.Diagram y x} {d' : C.Diagram y' x'}

/-- The compatible conjugations on one side of the definition of `IsSUElement`. -/
structure Diagram.Conjugations (d : C.Diagram y x) where
  s : affinePoints S (CommAlgCat.of F K)
  e : C.pinS.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj d.target.Z.T
  h : affinePoints H (CommAlgCat.of F K)
  f : C.pinH.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj d.target.Y.T
  he : IsConjugatingIso C.pinS d.target.Z.i s e
  hf : IsConjugatingIso C.pinH d.target.Y.i h f
  compat : ∀ ξ : cocharacterLattice C.pinH.toSplitPinning.torus,
    cocharacterTransport C.pinH f d.target.a.hom ξ = C.ell ξ ≫ e.hom

namespace Diagram.Conjugations

/-- Project a cocharacter of the covering torus into pinned endoscopic coordinates. -/
def pinned (P : d.Conjugations) : d.choice.scLattice K →+ cocharacterLattice C.pinH.toSplitPinning.torus :=
  C.ell.symm.toAddMonoidHom.comp ((cocharacterLattice.congr P.e.symm).toAddMonoidHom.comp
    (d.choice.corootMap K).toAddMonoidHom)

omit [LocallyOfFiniteType G.X.hom] in
theorem ell_pinned (P : d.Conjugations) (ν : d.choice.scLattice K) :
    C.ell (P.pinned ν) = d.choice.corootMap K ν ≫ P.e.inv :=
  C.ell.apply_symm_apply _

omit [LocallyOfFiniteType G.X.hom] in
theorem transport_pinned (P : d.Conjugations) (ν : d.choice.scLattice K) :
    cocharacterTransport C.pinH P.f d.target.a.hom (P.pinned ν) = d.choice.corootMap K ν := by
  rw [P.compat, P.ell_pinned, Category.assoc, Iso.inv_hom_id, Category.comp_id]

omit [LocallyOfFiniteType G.X.hom] in
theorem pinned_eq (P : d.Conjugations) (Q : d'.Conjugations)
    {ν : d.choice.scLattice K} {ν₂ : d'.choice.scLattice K}
    (h : d'.choice.corootMap K ν₂ = d.choice.corootMap K ν ≫ P.e.inv ≫ Q.e.hom) :
    Q.pinned ν₂ = P.pinned ν := by
  apply C.ell.injective
  rw [Q.ell_pinned, P.ell_pinned, h, Category.assoc, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

variable [IsSepClosure F K]

omit [LocallyOfFiniteType G.X.hom] in
theorem pinned_sub (P Q : d.Conjugations) (ν : d.choice.scLattice K) (n : ℤ)
    (hν : ∀ i, n ∣ C.pinH.toSplitPinning.rootDatum.toLinearMap
      (C.pinH.toSplitPinning.rootDatum.root i) (P.pinned ν)) :
    ∃ b ∈ C.pinH.toSplitPinning.rootDatum.corootSpan ℤ, Q.pinned ν - P.pinned ν = n • b := by
  have hN := isNormalizingPoint_of_isConjugatingIso C.pinH Q.hf P.hf
  have ht : P.pinned ν ≫ (P.f ≪≫ Q.f.symm).hom = Q.pinned ν := by
    apply C.ell.injective
    apply (cancel_mono Q.e.hom).mp
    rw [← Q.compat, ← Q.compat, cocharacterTransport_trans, P.transport_pinned, Q.transport_pinned]
  obtain ⟨b, hb, heq⟩ := AlgebraicFundamentalGroup.IsNormalizingPoint.exists_sub_eq_smul_of_dvd
    C.pinH.toSplitPinning.isConnectedReductive C.pinH.toSplitPinning.isSplitTorus
    C.pinH.toSplitPinning.isMaximalTorus C.pinH.toSplitPinning.isRootDatum hN n (P.pinned ν) hν
  exact ⟨b, hb, by rw [← ht]; exact heq⟩

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]

private local instance {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj M).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd M.X.hom (algebraBaseMap F K))
  infer_instance

/-- Centrality on roots of unity forces divisibility for each pinned endoscopic root. -/
theorem dvd_pinned (P : d.Conjugations) (hC : C.CarriesRoots)
    (ν : d.choice.scLattice K) {n : ℤ} (hn : n ≠ 0)
    (hc : ∀ ζ : Kˣ, ζ ^ n.natAbs = 1 → scTorusPoints F K d.choice (cocharacterEval ν ζ) ∈
      Subgroup.center (affinePoints C.sc.cover (CommAlgCat.of F K))) (i : C.pinH.rootIndex) :
    n ∣ C.pinH.toSplitPinning.rootDatum.toLinearMap (C.pinH.toSplitPinning.rootDatum.root i)
      (P.pinned ν) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : IsSepClosed K := IsSepClosure.sep_closed F
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_units_pnat (K := K) ⟨n.natAbs, Int.natAbs_pos.mpr hn⟩
  have hcen := coverPoints_scTorusPoints_mem_center C.sc d.target.Z.i d.target.Z.maximal _
    (hc ζ hζ.pow_eq_one)
  have hs := scTorusPoints_square F K d.choice (cocharacterEval ν ζ)
  rw [affinePointsTarget_cocharacterEval] at hs
  have hcentral : affinePointsTarget _ d.target.Z.i (CommAlgCat.of F K)
      (cocharacterEval (d.choice.corootMap K ν) ζ) ∈
      Subgroup.center (affinePoints S (CommAlgCat.of F K)) := by
    exact hs.symm ▸ hcen
  obtain ⟨j, -, hj⟩ := hC i
  rw [hj, P.ell_pinned]
  have hsq := ConjugatingIsoRoots.square C.pinS d.target.Z.i P.s P.e P.he
  have hR := IsRootDatumOf.torusTransport P.e
    (((GroupScheme.baseChange (algebraBaseMap F K)).obj S).innerIso
      ((basePoints F K S).symm P.s)) hsq C.pinS.toSplitPinning.isRootDatum
  let R := torusTransportRootDatum P.e C.pinS.toSplitPinning.rootDatum
  have hp : R.toLinearMap (R.root j) (d.choice.corootMap K ν) =
      C.pinS.toSplitPinning.rootDatum.toLinearMap (C.pinS.toSplitPinning.rootDatum.root j)
        (d.choice.corootMap K ν ≫ P.e.inv) := by
    unfold R
    rw [torusTransportRootDatum_root]
    have hm : d.choice.corootMap K ν = cocharacterLattice.congr P.e
        (d.choice.corootMap K ν ≫ P.e.inv) := by
      change _ = (_ ≫ P.e.inv) ≫ P.e.hom
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    conv_lhs => rw [hm]
    rw [torusTransportRootDatum_pairing]
  rw [← hp, hR.1]
  apply Int.natAbs_dvd.mp
  apply (hζ.zpow_eq_one_iff_dvd _).mp
  rw [← rationalCharacterEval_cocharacterEval]
  exact rationalCharacterEval_root_eq_one_of_mem_center C.pinS.toSplitPinning.isConnectedReductive
    d.target.Z.i _ hcentral (hR.2.1 ▸ Set.mem_range_self j)

/-- A divided difference of the two identifications is invisible to the right character. -/
theorem sT_difference (P P' : d.Conjugations) (Q Q' : d'.Conjugations)
    (c : FactorChoice d') (hC : C.CarriesRoots)
    (ν : d.choice.scLattice K) (a b w : d'.choice.scLattice K) {n : ℤ} (hn : n ≠ 0)
    (hc : ∀ ζ : Kˣ, ζ ^ n.natAbs = 1 → scTorusPoints F K d.choice (cocharacterEval ν ζ) ∈
      Subgroup.center (affinePoints C.sc.cover (CommAlgCat.of F K)))
    (ha : d'.choice.corootMap K a = d.choice.corootMap K ν ≫ P.e.inv ≫ Q.e.hom)
    (hb : d'.choice.corootMap K b = d.choice.corootMap K ν ≫ P'.e.inv ≫ Q'.e.hom)
    (hw : b - a = n • w) : c.sT (Multiplicative.ofAdd (d'.choice.corootMap K w)) = 1 := by
  have hdvd := P.dvd_pinned hC ν hn hc
  have h₁ := P.pinned_eq Q ha
  have h₂ := P'.pinned_eq Q' hb
  obtain ⟨r, hr, her⟩ := P.pinned_sub P' ν n hdvd
  obtain ⟨s, hs, hes⟩ := Q.pinned_sub Q' a n (by rw [h₁]; exact hdvd)
  have he : Q'.pinned w = r - s := by
    have := C.pinH.toSplitPinning.isSplitTorus.torsionFree_cocharacterLattice
    apply smul_right_injective _ hn
    change n • Q'.pinned w = n • (r - s)
    rw [← map_zsmul, ← hw, map_sub, smul_sub, ← her, ← hes, h₁, h₂]
    abel
  obtain ⟨xH, sH, hL⟩ := C.dualH
  have hker := apply_corootSpan_eq_one C.datum (MonoidHom.id _) hL.1 (c.transport_eq Q'.hf)
  rw [← Q'.transport_pinned, he]
  exact hker _ (sub_mem hr hs)

end Diagram.Conjugations

variable {U : CommGroupScheme (Spec (CommRingCat.of F))}
  {left : d.choice.scTorus ⟶ U} {right : d'.choice.scTorus ⟶ U}

omit [LocallyOfFiniteType G.X.hom] in
/-- The kernel of the quotient detects central values on roots of unity. -/
theorem central_of_saturation
    (hq : IsInvariantQuotient F K d.choice.scInclusion d'.choice.scInclusion left right)
    {n : ℤ} {m : Ylat F K U} {ν : d.choice.scLattice K} {a : d'.choice.scLattice K}
    (hm : n • m = latticeMap right a - latticeMap left ν)
    (ζ : Kˣ) (hζ : ζ ^ n.natAbs = 1) :
    scTorusPoints F K d.choice (cocharacterEval ν ζ) ∈
      Subgroup.center (affinePoints C.sc.cover (CommAlgCat.of F K)) := by
  have h : affinePointsTarget _ (CommGroupScheme.groupHom left) (CommAlgCat.of F K)
        (cocharacterEval ν ζ)⁻¹ *
      affinePointsTarget _ (CommGroupScheme.groupHom right) (CommAlgCat.of F K)
        (cocharacterEval a ζ) = 1 := by
    rw [map_inv, affinePointsTarget_cocharacterEval, affinePointsTarget_cocharacterEval,
      ← cocharacterEval_neg, ← cocharacterEval_add, add_comm, ← sub_eq_add_neg, ← hm,
      cocharacterEval_zsmul, ← cocharacterEval_zpow, pow_natAbs_eq_one.mp hζ, cocharacterEval_one]
  obtain ⟨z, hz, -⟩ := (hq.kernel _ _).mp h
  change scTorusPoints F K d.choice (cocharacterEval ν ζ)⁻¹ = z.val⁻¹ at hz
  rw [map_inv, inv_inj] at hz
  rw [hz]
  exact z.property

variable [IsSepClosure F K] [CharZero F]

omit [LocallyOfFiniteType G.X.hom] in
/-- Conjugation by either lift has the same effect on central torsion points. -/
theorem exists_divided_difference (ν : d.choice.scLattice K) (a b : d'.choice.scLattice K)
    {n : ℤ} (hn : n ≠ 0)
    (hc : ∀ ζ : Kˣ, ζ ^ n.natAbs = 1 → scTorusPoints F K d.choice (cocharacterEval ν ζ) ∈
      Subgroup.center (affinePoints C.sc.cover (CommAlgCat.of F K)))
    (p q : affinePoints C.sc.cover (CommAlgCat.of F K))
    (hp : ∀ ζ : Kˣ, scTorusPoints F K d'.choice (cocharacterEval a ζ) =
      p * scTorusPoints F K d.choice (cocharacterEval ν ζ) * p⁻¹)
    (hq : ∀ ζ : Kˣ, scTorusPoints F K d'.choice (cocharacterEval b ζ) =
      q * scTorusPoints F K d.choice (cocharacterEval ν ζ) * q⁻¹) :
    ∃ w, b - a = n • w := by
  have ht : ∀ ζ : Kˣ, ζ ^ n.natAbs = 1 → cocharacterEval (b - a) ζ = 1 := by
    intro ζ hζ
    apply scTorusPoints_injective F K d'.choice
    rw [sub_eq_add_neg, cocharacterEval_add, cocharacterEval_neg, map_mul, map_inv, hp, hq,
      Subgroup.mem_center_iff.mp (hc ζ hζ) p, Subgroup.mem_center_iff.mp (hc ζ hζ) q,
      mul_inv_cancel_right, mul_inv_cancel_right, mul_inv_cancel, map_one]
  obtain ⟨w, hw⟩ := exists_eq_zsmul_of_cocharacterEval_eq_one d'.choice.scPreimage_isTorus
    ⟨n.natAbs, Int.natAbs_pos.mpr hn⟩ _ ht
  obtain ⟨k, hk⟩ : n ∣ (n.natAbs : ℤ) := Int.natAbs_dvd.mp (dvd_refl _)
  refine ⟨k • w, ?_⟩
  change b - a = (n.natAbs : ℤ) • w at hw
  rw [hw, hk, mul_smul]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The two restrictions and the saturation condition determine the character of the
quotient even when the identifications used for saturation differ. -/
theorem FactorChoice.sU_eq (c : FactorChoice d) (c' : FactorChoice d') (hC : C.CarriesRoots)
    (hq : IsInvariantQuotient F K d.choice.scInclusion d'.choice.scInclusion left right)
    {κ κ' : Multiplicative (Ylat F K U) →* ℂˣ}
    (hκ : IsSUElement C.sc C.pinS C.pinH C.ell.toAddMonoidHom d.target.Z.i d.target.Z.maximal
      d'.target.Z.i d'.target.Z.maximal d.target.Y.i d'.target.Y.i
      d.target.a.hom d'.target.a.hom left right c.sT c'.sT κ)
    (hκ' : IsSUElement C.sc C.pinS C.pinH C.ell.toAddMonoidHom d.target.Z.i d.target.Z.maximal
      d'.target.Z.i d'.target.Z.maximal d.target.Y.i d'.target.Y.i
      d.target.a.hom d'.target.a.hom left right c.sT c'.sT κ') : κ = κ' := by
  obtain ⟨p, q, e, f, u, v, g, h, φ, he, hf, hg, hh, hl, hr, hφ, -, hR, hs⟩ := hκ
  obtain ⟨p', q', e', f', u', v', g', h', ψ, he', hf', hg', hh', hl', hr', hψ, -, hR', hs'⟩ := hκ'
  let P : d.Conjugations := ⟨p, e, u, g, he, hg, hl⟩
  let Q : d'.Conjugations := ⟨q, f, v, h, hf, hh, hr⟩
  let P' : d.Conjugations := ⟨p', e', u', g', he', hg', hl'⟩
  let Q' : d'.Conjugations := ⟨q', f', v', h', hf', hh', hr'⟩
  obtain ⟨a, ha⟩ := exists_scTorusPoints_cocharacterEval_conj C.sc C.pinS d.target.Z.i
    d.target.Z.maximal d'.target.Z.i d'.target.Z.maximal he hf φ hφ
  obtain ⟨b, hb⟩ := exists_scTorusPoints_cocharacterEval_conj C.sc C.pinS d.target.Z.i
    d.target.Z.maximal d'.target.Z.i d'.target.Z.maximal he' hf' ψ hψ
  refine eq_of_isInvariantQuotient_of_saturation C.sc d.target.Z.i d.target.Z.maximal
    d'.target.Z.i d'.target.Z.maximal left right hq φ a ha κ κ'
    (fun w => (hR w).trans (hR' w).symm) hs ?_
  intro m ν n hn hm
  have hc := central_of_saturation (d := d) (d' := d') hq (m := m) (ν := ν) (a := φ ν) hm
  obtain ⟨w, hw⟩ := exists_divided_difference (d := d) (d' := d') ν (φ ν) (ψ ν) hn hc a b
    (ha ν) (hb ν)
  have hsw := P.sT_difference P' Q Q' c' hC ν (φ ν) (ψ ν) w hn hc (hφ ν) (hψ ν) hw
  have hm' : n • (m + latticeMap right w) = latticeMap right (ψ ν) - latticeMap left ν := by
    change n • m = latticeMap right (φ ν) - latticeMap left ν at hm
    rw [smul_add, hm, ← map_zsmul, ← hw, map_sub]
    abel
  have ht := hs' _ ν n hn hm'
  rw [ofAdd_add, map_mul, latticeMap_apply, hR', hsw, mul_one] at ht
  exact ht

end Langlands.Endoscopy.LieTrace.OrdinaryContext
