import Langlands.Endoscopy.TransferFactor.WeilInnerQuotient
import Langlands.Endoscopy.TransferFactor.GaloisTwistRootDivisibility
import Langlands.Endoscopy.TransferFactor.AdmissibleEmbeddingTransport
import Langlands.Endoscopy.TransferFactor.SUElementUniqueness
import Langlands.Endoscopy.TransferFactor.WeilPinnedRootDatumProof
import Langlands.Endoscopy.Rigid.LanglandsShelstadTransferProof

/-! # Compatibility of the dual element under a change of admissible tori -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Weil.Inner

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

open Langlands.Endoscopy.Rigid
open Multiplicative

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsSepClosure F K]
  {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {aL : W → ComplexGL L.n} {D : EndoscopicDatum L aL} {q : W →* (K ≃ₐ[F] K)}
  {G G' H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom G'.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  {a₀ : AlgebraicFundamentalGroup.Choice F G} [IsAffineHom a₀.cover.X.hom]
  [LocallyOfFiniteType a₀.cover.X.hom] {dsc : GaloisPinningData F K a₀.cover}
  {dG : GaloisPinningData F K G} {dH : GaloisPinningData F K H}
  {ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus}
  {pair : TorusPairingFamily F K W} {art : Subgroup W → W → Kˣ}
  {jH : PinnedDualTorus dH →* ComplexGL L.n} {s₀ sH : W → ComplexGL L.n}
  {ψ : affinePoints G' (CommAlgCat.of F K) ≃* affinePoints G (CommAlgCat.of F K)}
  {u u' : (K ≃ₐ[F] K) → affinePoints a₀.cover (CommAlgCat.of F K)}
  {γH γH' : affinePoints H (CommAlgCat.of F F)} {γG γG' : affinePoints G' (CommAlgCat.of F F)}
  {c c' b b' : QuasiSplitChoice F K L G H} {U V : CommGroupScheme (Spec (CommRingCat.of F))}

local notation "B" => CommGroupScheme.baseChange (algebraBaseMap F K)

/-- The isomorphism on the simply connected preimages lies above an
isomorphism of admissible tori identifying their endoscopic tori inside `H`. -/
theorem compare_admissible
    (hd : IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH c.imageInG c)
    (hb : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH b.imageInG b)
    (ht : CentralizerLeTorus F K (sc a₀ c) c.image)
    (hs : CentralizerLeTorus F K (sc a₀ b) b.image)
    (k : affinePoints a₀.cover (CommAlgCat.of F K))
    (hk : coverPoints F K a₀ k * GaloisPoint.extend F K G c.imageInG * (coverPoints F K a₀ k)⁻¹ =
      GaloisPoint.extend F K G b.imageInG)
    (f : (sc a₀ c).scTorus ≅ (sc a₀ b).scTorus)
    (hf : ∀ t, scTorusPoints F K (sc a₀ b) (pts K f.hom t) =
      k * scTorusPoints F K (sc a₀ c) t * k⁻¹) :
    ∃ (e : c.torus ≅ b.torus) (t : c.torusH ≅ b.torusH),
      c.embedding ≫ e.hom = t.hom ≫ b.embedding ∧
      CommGroupScheme.groupHom t.hom ≫ b.inclusionH = c.inclusionH ∧
      (B).map (f.hom ≫ (sc a₀ b).scToTorus) = (B).map ((sc a₀ c).scToTorus ≫ e.hom) := by
  have hs' : CentralizerLeImage F K b.inclusion b.imageInG := by
    intro z hz
    rw [extend_imageInG a₀ b] at hz
    exact hs z hz
  have hy : (coverPoints F K a₀ k)⁻¹ * GaloisPoint.extend F K G b.imageInG *
      ((coverPoints F K a₀ k)⁻¹)⁻¹ = torusPoints F K (sc a₀ c)
        (GaloisPoint.extend F K c.torus.toGrp c.image) := by
    rw [← hk, extend_imageInG a₀ c]
    group
  obtain ⟨_, _, hH, eH, _, heH, _⟩ := hb.admissible
  have hiH := conjugatingIsoMaximalTorus.{u} F K H hd.reductiveH dH b.torusH b.inclusionH hH eH heH
  obtain ⟨e, t, he, ht', -, hepts⟩ := exists_torusIso_comp_eq_of_isAdmissibleEmbedding
    D q a₀ dsc dG dH ℓ pair art jH s₀ sH hd (isStronglyRegularPoint_imageInG a₀ c ht)
    hc b.isMaximal hiH hb.admissible hb.point (δS := b.image) rfl hs'
    (y := (coverPoints F K a₀ k)⁻¹) hy
  refine ⟨e, t, he, ht', baseChange_scToTorus_transport a₀ c.isMaximal b.isMaximal e f k ?_ hf⟩
  simpa only [inv_inv] using hepts

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [TopologicalSpace W]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] in
/-- A change of the identification with the pinned torus of `H` changes a
cocharacter by a multiple of a coroot combination, with the same divisor
as the one common to all its root pairings. -/
theorem compare_pinned
    {h h' : affinePoints H (CommAlgCat.of F K)}
    {e : dH.toSplitPinning.torus ≅ (B).obj c.torusH}
    {e' : dH.toSplitPinning.torus ≅ (B).obj b.torusH}
    (he : IsConjugatingIso dH c.inclusionH h e) (he' : IsConjugatingIso dH b.inclusionH h' e')
    (t : c.torusH ≅ b.torusH) (ht : CommGroupScheme.groupHom t.hom ≫ b.inclusionH = c.inclusionH)
    (n : ℤ) (y : cocharacterLattice dH.toSplitPinning.torus)
    (hy : ∀ j, n ∣ dH.toSplitPinning.rootDatum.toLinearMap (dH.toSplitPinning.rootDatum.root j) y) :
    ∃ d ∈ dH.toSplitPinning.rootDatum.corootSpan ℤ,
      y ≫ e.hom ≫ (B).map t.hom = (y + n • d) ≫ e'.hom := by
  have htK : CommGroupScheme.groupHom ((B).mapIso t).hom ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map b.inclusionH =
      (GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusionH := by
    rw [← ht, Functor.map_comp]
    rfl
  have hcomp : IsConjugatingIso dH b.inclusionH h (e ≪≫ (B).mapIso t) := by
    intro x
    have h1 := he x
    rw [← htK] at h1
    exact h1
  have hN := isNormalizingPoint_of_isConjugatingIso dH he' hcomp
  obtain ⟨d, hd, hde⟩ := AlgebraicFundamentalGroup.IsNormalizingPoint.exists_sub_eq_smul_of_dvd
    dH.toSplitPinning.isConnectedReductive dH.toSplitPinning.isSplitTorus
    dH.toSplitPinning.isMaximalTorus dH.toSplitPinning.isRootDatum hN n y hy
  refine ⟨d, hd, ?_⟩
  rw [← hde, add_sub_cancel]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsSepClosure F K] in
/-- The endoscopic map of cocharacters is surjective by centralizing the
image of the dual torus. -/
theorem surjective_pinned
    (hd : IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH) :
    Function.Surjective ℓ := by
  obtain ⟨jG, x₀, Ĝ, -, -, -, hGs, hcompat⟩ := hd.dualG
  obtain ⟨xH, hconn, Ĥ, -, -, -, hHs⟩ := hd.dualH
  refine (RootDatumChoice.bijective_of_dualTorus ℓ jG jH hGs.1.injective hHs.1.injective
    hcompat.torus (fun s => ?_)).2
  obtain ⟨t, ht⟩ := hGs.1.centralizer_le _ (D.le (hHs.1.torus_mem s)) (fun t => by
    rw [← hcompat.torus, ← map_mul, ← map_mul]
    exact congrArg jH (mul_comm s _))
  exact ⟨t, ht⟩

local instance baseChangeAffine {X : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom X.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj X).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd X.X.hom (algebraBaseMap F K))
  infer_instance

section Coordinates
/-- On the simply connected preimage, centrality at roots of unity
implies the required divisibility on the pinned endoscopic torus. -/
theorem dvd_of_central [CharZero F]
    {hH : affinePoints H (CommAlgCat.of F K)}
    {eH : dH.toSplitPinning.torus ≅ (B).obj c.torusH}
    {e : dG.toSplitPinning.torus ≅ (B).obj c.torus}
    (hd : IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH c.imageInG c)
    (heH : IsConjugatingIso dH c.inclusionH hH eH)
    (hℓ : ∀ y : cocharacterLattice dH.toSplitPinning.torus,
      y ≫ eH.hom ≫ (B).map c.embedding = ℓ y ≫ e.hom)
    (ν : (sc a₀ c).scLattice K) (y : cocharacterLattice dH.toSplitPinning.torus)
    (hy : (sc a₀ c).corootMap K ν = ℓ y ≫ e.hom) (n : ℕ+)
    (hz : ∀ ζ : Kˣ, ζ ^ (n : ℕ) = 1 → scTorusPoints F K (sc a₀ c) (cocharacterEval ν ζ) ∈
      Subgroup.center (affinePoints a₀.cover (CommAlgCat.of F K))) :
    ∀ j, (n : ℤ) ∣ dH.toSplitPinning.rootDatum.toLinearMap (dH.toSplitPinning.rootDatum.root j) y := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : IsSepClosed K := IsSepClosure.sep_closed F
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_units_pnat (K := K) n
  have hcent := coverPoints_scTorusPoints_mem_center a₀ c.inclusion c.isMaximal
    _ (hz ζ hζ.pow_eq_one)
  have hcent' : affinePointsTarget c.torus.toGrp c.inclusion (CommAlgCat.of F K)
      (cocharacterEval ((sc a₀ c).corootMap K ν) ζ) ∈
      Subgroup.center (affinePoints G (CommAlgCat.of F K)) := by
    change torusPoints F K (sc a₀ c) (cocharacterEval (latticeMap (sc a₀ c).scToTorus ν) ζ) ∈ _
    rw [← affinePointsTarget_cocharacterEval, torusPoints_scToTorus]
    exact hcent
  intro j
  have hdvd := dvd_pinnedRoot_of_dvd_roots hd hc heH (y ≫ eH.hom) (k := (n : ℤ)) (by
    intro χ hχ
    rw [Category.assoc, hℓ, ← hy]
    apply (hζ.zpow_eq_one_iff_dvd _).mp
    rw [← rationalCharacterEval_cocharacterEval]
    exact rationalCharacterEval_root_eq_one_of_mem_center dG.toSplitPinning.isConnectedReductive
      c.inclusion _ hcent' hχ) j
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using hdvd

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [TopologicalSpace W]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [IsAffineHom a₀.cover.X.hom]
  [LocallyOfFiniteType a₀.cover.X.hom] in
/-- Transport of one cocharacter in pinned coordinates. The discrepancy
is a multiple of an endoscopic coroot combination. -/
theorem transport_coordinate
    {hH hHb : affinePoints H (CommAlgCat.of F K)}
    {eH : dH.toSplitPinning.torus ≅ (B).obj c.torusH}
    {eHb : dH.toSplitPinning.torus ≅ (B).obj b.torusH}
    {e : dG.toSplitPinning.torus ≅ (B).obj c.torus}
    {eb : dG.toSplitPinning.torus ≅ (B).obj b.torus}
    (heH : IsConjugatingIso dH c.inclusionH hH eH)
    (heHb : IsConjugatingIso dH b.inclusionH hHb eHb)
    (hℓ : ∀ y : cocharacterLattice dH.toSplitPinning.torus,
      y ≫ eH.hom ≫ (B).map c.embedding = ℓ y ≫ e.hom)
    (hℓb : ∀ y : cocharacterLattice dH.toSplitPinning.torus,
      y ≫ eHb.hom ≫ (B).map b.embedding = ℓ y ≫ eb.hom)
    (f : (sc a₀ c).scTorus ≅ (sc a₀ b).scTorus)
    (φ : c.torus ≅ b.torus) (t : c.torusH ≅ b.torusH)
    (hφ : c.embedding ≫ φ.hom = t.hom ≫ b.embedding)
    (ht : CommGroupScheme.groupHom t.hom ≫ b.inclusionH = c.inclusionH)
    (hf : (B).map (f.hom ≫ (sc a₀ b).scToTorus) = (B).map ((sc a₀ c).scToTorus ≫ φ.hom))
    (ν : (sc a₀ c).scLattice K) (y : cocharacterLattice dH.toSplitPinning.torus)
    (hy : (sc a₀ c).corootMap K ν = ℓ y ≫ e.hom) (n : ℤ)
    (hdvd : ∀ j, n ∣ dH.toSplitPinning.rootDatum.toLinearMap (dH.toSplitPinning.rootDatum.root j) y) :
    ∃ d ∈ dH.toSplitPinning.rootDatum.corootSpan ℤ,
      (sc a₀ b).corootMap K (latticeMap f.hom ν) = ℓ (y + n • d) ≫ eb.hom := by
  obtain ⟨d, hd, heq⟩ := compare_pinned heH heHb t ht n y hdvd
  refine ⟨d, hd, ?_⟩
  have hν : ν ≫ (B).map (sc a₀ c).scToTorus = ℓ y ≫ e.hom := hy
  change (ν ≫ (B).map f.hom) ≫ (B).map (sc a₀ b).scToTorus = _
  rw [Category.assoc, ← Functor.map_comp, hf, Functor.map_comp, ← Category.assoc, hν,
    ← hℓ, Category.assoc, Category.assoc, ← Functor.map_comp, hφ, Functor.map_comp,
    ← Category.assoc (eH.hom), ← Category.assoc, heq, Category.assoc, hℓb]

end Coordinates

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [TopologicalSpace W]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [IsAffineHom a₀.cover.X.hom]
  [LocallyOfFiniteType a₀.cover.X.hom] in
/-- A saturated relation between the two factors identifies the values at
roots of unity as the same central point. Hence after conjugation the two
lifts to the final preimage torus agree modulo `n`. -/
theorem divisible_lift [CharZero F]
    {l : (sc a₀ c).scTorus ⟶ U} {r : (sc a₀ c').scTorus ⟶ U}
    (hq : IsInvariantQuotient F K (sc a₀ c).scInclusion (sc a₀ c').scInclusion l r)
    (k k' : affinePoints a₀.cover (CommAlgCat.of F K))
    (f : (sc a₀ c).scTorus ≅ (sc a₀ b).scTorus)
    (g : (sc a₀ c').scTorus ≅ (sc a₀ b').scTorus)
    (hf : ∀ t, scTorusPoints F K (sc a₀ b) (pts K f.hom t) =
      k * scTorusPoints F K (sc a₀ c) t * k⁻¹)
    (hg : ∀ t, scTorusPoints F K (sc a₀ b') (pts K g.hom t) =
      k' * scTorusPoints F K (sc a₀ c') t * k'⁻¹)
    (φb : (sc a₀ b).scLattice K →+ (sc a₀ b').scLattice K)
    (x : affinePoints a₀.cover (CommAlgCat.of F K))
    (hx : ∀ ν (z : Kˣ), scTorusPoints F K (sc a₀ b') (cocharacterEval (φb ν) z) =
      x * scTorusPoints F K (sc a₀ b) (cocharacterEval ν z) * x⁻¹)
    (lam : Ylat F K U) (ν : (sc a₀ c).scLattice K) (ν' : (sc a₀ c').scLattice K) (n : ℕ+)
    (hm : (n : ℤ) • lam = latticeMap r ν' - latticeMap l ν) :
    (∀ ζ : Kˣ, ζ ^ (n : ℕ) = 1 → scTorusPoints F K (sc a₀ c) (cocharacterEval ν ζ) ∈
      Subgroup.center (affinePoints a₀.cover (CommAlgCat.of F K))) ∧
    ∃ δ : (sc a₀ b').scLattice K,
      latticeMap g.hom ν' - φb (latticeMap f.hom ν) = (n : ℤ) • δ := by
  have key : ∀ ζ : Kˣ, ζ ^ (n : ℕ) = 1 →
      ∃ z : Subgroup.center (affinePoints a₀.cover (CommAlgCat.of F K)),
        scTorusPoints F K (sc a₀ c) (cocharacterEval ν ζ) = z.val ∧
        scTorusPoints F K (sc a₀ c') (cocharacterEval ν' ζ) = z.val := by
    intro ζ hζ
    have h1 : pts K l (cocharacterEval (-ν) ζ) * pts K r (cocharacterEval ν' ζ) = 1 := by
      unfold pts
      rw [affinePointsTarget_cocharacterEval, affinePointsTarget_cocharacterEval,
        ← cocharacterEval_add, map_neg, add_comm, ← sub_eq_add_neg, ← hm,
        natCast_zsmul, cocharacterEval_eq_one_of_pow _ hζ]
    obtain ⟨z, hz, hz'⟩ := (hq.kernel _ _).1 h1
    change scTorusPoints F K (sc a₀ c) (cocharacterEval (-ν) ζ) = z.val⁻¹ at hz
    rw [cocharacterEval_neg, map_inv, inv_inj] at hz
    exact ⟨z, hz, hz'⟩
  refine ⟨fun ζ hζ => ?_, exists_eq_zsmul_of_cocharacterEval_eq_one
    (sc a₀ b').scPreimage_isTorus n _ (fun ζ hζ => ?_)⟩
  · obtain ⟨z, hz, -⟩ := key ζ hζ
    rw [hz]
    exact z.property
  · obtain ⟨z, hz, hz'⟩ := key ζ hζ
    apply scTorusPoints_injective F K (sc a₀ b')
    rw [sub_eq_add_neg, cocharacterEval_add, cocharacterEval_neg, map_mul, map_inv, hx,
      ← affinePointsTarget_cocharacterEval, ← affinePointsTarget_cocharacterEval, map_one]
    unfold pts at hf hg
    rw [hf, hg, hz, hz', Subgroup.mem_center_iff.mp z.property k, mul_inv_cancel_right,
      Subgroup.mem_center_iff.mp z.property k', mul_inv_cancel_right,
      Subgroup.mem_center_iff.mp z.property x, mul_inv_cancel_right, mul_inv_cancel]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsSepClosure F K] in
/-- A saturation condition can be checked on positive multiples. -/
theorem saturation_positive (κ : Multiplicative (Ylat F K U) →* ℂˣ) (a : Ylat F K U)
    (h : ∀ (lam : Ylat F K U) (n : ℕ+), (n : ℤ) • lam = a → κ (ofAdd lam) = 1)
    (lam : Ylat F K U) (n : ℤ) (hn : n ≠ 0) (he : n • lam = a) : κ (ofAdd lam) = 1 := by
  let k : ℕ+ := ⟨n.natAbs, Int.natAbs_pos.mpr hn⟩
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · have hk : (k : ℤ) = -n := by change (n.natAbs : ℤ) = -n; omega
    have h1 := h (-lam) k (by rw [hk, neg_smul, smul_neg, neg_neg, he])
    simpa only [ofAdd_neg, map_inv, inv_eq_one] using h1
  · have hk : (k : ℤ) = n := by change (n.natAbs : ℤ) = n; omega
    exact h lam k (hk.symm ▸ he)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsSepClosure F K] in
/-- Subtract the right-hand image of the divided discrepancy to obtain
the saturation relation for the second quotient. -/
theorem saturation_image {T T' S S' : CommGroupScheme (Spec (CommRingCat.of F))}
    {l : T ⟶ U} {r : T' ⟶ U} {p : S ⟶ V} {p' : S' ⟶ V}
    {f : T ⟶ S} {g : T' ⟶ S'} {m : U ⟶ V}
    (hl : l ≫ m = f ≫ p) (hr : r ≫ m = g ≫ p')
    (lam : Ylat F K U) (ν : Ylat F K T) (ν' : Ylat F K T') (n : ℤ)
    (hm : n • lam = latticeMap r ν' - latticeMap l ν)
    (δ ξ : Ylat F K S') (hδ : latticeMap g ν' - ξ = n • δ) :
    n • (latticeMap m lam - latticeMap p' δ) = latticeMap p' ξ - latticeMap p (latticeMap f ν) := by
  have hl' : latticeMap m (latticeMap l ν) = latticeMap p (latticeMap f ν) := by
    simp only [latticeMap_apply, Category.assoc, ← Functor.map_comp, hl]
  have hr' : latticeMap m (latticeMap r ν') = latticeMap p' (latticeMap g ν') := by
    simp only [latticeMap_apply, Category.assoc, ← Functor.map_comp, hr]
  rw [smul_sub, ← map_zsmul, ← map_zsmul, hm, ← hδ, map_sub, map_sub, hl', hr']
  abel

/-- The character of an admissible torus is trivial on the image of the
endoscopic coroot span in any compatible pinned coordinates. -/
theorem pinned_trivial
    {hH : affinePoints H (CommAlgCat.of F K)}
    {eH : dH.toSplitPinning.torus ≅ (B).obj c.torusH}
    {e : dG.toSplitPinning.torus ≅ (B).obj c.torus}
    (hd : IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH c.imageInG c)
    (heH : IsConjugatingIso dH c.inclusionH hH eH)
    (hℓ : ∀ y : cocharacterLattice dH.toSplitPinning.torus,
      y ≫ eH.hom ≫ (B).map c.embedding = ℓ y ≫ e.hom)
    (d : cocharacterLattice dH.toSplitPinning.torus)
    (hd' : d ∈ dH.toSplitPinning.rootDatum.corootSpan ℤ) : c.sT (ofAdd (ℓ d ≫ e.hom)) = 1 := by
  obtain ⟨_, -, -, -, -, -, hL⟩ := hd.dualH
  rw [← hℓ]
  exact apply_corootSpan_eq_one D q hL.1
    (dualTorus_transport_eq_of_isConjugatingIso hd hc heH) d hd'

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [TopologicalSpace W]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [IsAffineHom a₀.cover.X.hom]
  [LocallyOfFiniteType a₀.cover.X.hom] in
/-- Subtracting the two changes of pinned coordinates and dividing by
`n` computes the correction term in the ordinary torus. -/
theorem divided_coordinate
    {eb : dG.toSplitPinning.torus ≅ (B).obj b.torus}
    {eb' : dG.toSplitPinning.torus ≅ (B).obj b'.torus}
    (φb : (sc a₀ b).scLattice K →+ (sc a₀ b').scLattice K)
    (hφb : ∀ ν, (sc a₀ b').corootMap K (φb ν) = (sc a₀ b).corootMap K ν ≫ eb.inv ≫ eb'.hom)
    (ν : (sc a₀ b).scLattice K) (ν' δ : (sc a₀ b').scLattice K) (n : ℤ) (hn : n ≠ 0)
    (hδ : ν' - φb ν = n • δ) (y d d' : cocharacterLattice dH.toSplitPinning.torus)
    (hy : (sc a₀ b).corootMap K ν = ℓ (y + n • d) ≫ eb.hom)
    (hy' : (sc a₀ b').corootMap K ν' = ℓ (y + n • d') ≫ eb'.hom) :
    (sc a₀ b').corootMap K δ = ℓ (d' - d) ≫ eb'.hom := by
  apply ylat_smul_injective (K := K) b'.isMaximal.1 hn
  change n • (sc a₀ b').corootMap K δ = n • (ℓ (d' - d) ≫ eb'.hom)
  rw [← map_zsmul, ← hδ, map_sub, hy', hφb, hy, Category.assoc, Iso.hom_inv_id_assoc,
    ← Preadditive.sub_comp, ← map_sub, add_sub_add_left_eq_sub, ← smul_sub, map_zsmul,
    Preadditive.zsmul_comp]

omit [IsAffineHom G'.X.hom] in
/-- The pullback of `s_V` under the homomorphism induced by conjugation
on both factors is `s_U`. -/
theorem dual_pullback [CharZero F]
    (hd : IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    {l : (sc a₀ c).scTorus ⟶ U} {r : (sc a₀ c').scTorus ⟶ U}
    {p : (sc a₀ b).scTorus ⟶ V} {p' : (sc a₀ b').scTorus ⟶ V}
    (hc : IsInnerFormChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH ψ u γH γH' γG γG' c c' l r)
    {γG₁ γG₂ : affinePoints G' (CommAlgCat.of F F)}
    (hb : IsInnerFormChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH ψ u' γH γH' γG₁ γG₂ b b' p p')
    : ∀ (k k' : affinePoints a₀.cover (CommAlgCat.of F K))
      (f : (sc a₀ c).scTorus ≅ (sc a₀ b).scTorus)
      (g : (sc a₀ c').scTorus ≅ (sc a₀ b').scTorus)
      (m : U ⟶ V) (κU : fixedDual (torusAction F K U)) (κV : fixedDual (torusAction F K V)),
      CentralizerLeTorus F K (sc a₀ c) c.image → CentralizerLeTorus F K (sc a₀ b) b.image →
      CentralizerLeTorus F K (sc a₀ c') c'.image → CentralizerLeTorus F K (sc a₀ b') b'.image →
      coverPoints F K a₀ k * GaloisPoint.extend F K G c.imageInG * (coverPoints F K a₀ k)⁻¹ =
        GaloisPoint.extend F K G b.imageInG →
      coverPoints F K a₀ k' * GaloisPoint.extend F K G c'.imageInG * (coverPoints F K a₀ k')⁻¹ =
        GaloisPoint.extend F K G b'.imageInG →
      (∀ t, scTorusPoints F K (sc a₀ b) (pts K f.hom t) =
        k * scTorusPoints F K (sc a₀ c) t * k⁻¹) →
      (∀ t, scTorusPoints F K (sc a₀ b') (pts K g.hom t) =
        k' * scTorusPoints F K (sc a₀ c') t * k'⁻¹) →
      l ≫ m = f.hom ≫ p → r ≫ m = g.hom ≫ p' →
      IsSUElement a₀ dG dH ℓ c.inclusion c.isMaximal c'.inclusion c'.isMaximal
        c.inclusionH c'.inclusionH c.embedding c'.embedding l r c.sT c'.sT κU.val →
      IsSUElement a₀ dG dH ℓ b.inclusion b.isMaximal b'.inclusion b'.isMaximal
        b.inclusionH b'.inclusionH b.embedding b'.embedding p p' b.sT b'.sT κV.val →
      IsDualPullback F K m κU κV := by
  intro k k' f g m κU κV ht hs ht' hs' hk hk' hf hg hl hr hU hV
  obtain ⟨h, h', e, e', hH, hH', eH, eH', φ, he, he', heH, heH', hℓ, hℓ', hφ, -, hright, hsat⟩ := hU
  obtain ⟨hb₀, hb₀', eb, eb', hHb, hHb', eHb, eHb', φb, heb, heb', heHb, heHb', hℓb, hℓb',
    hφb, -, hrightb, hsatb⟩ := hV
  obtain ⟨a, t, ha, htc, hfc⟩ := compare_admissible hd hc.choice hb.choice ht hs k hk f hf
  obtain ⟨a', t', ha', htc', hgc⟩ := compare_admissible hd hc.choice' hb.choice' ht' hs' k' hk' g hg
  obtain ⟨x, hx⟩ := exists_scTorusPoints_cocharacterEval_conj a₀ dG c.inclusion c.isMaximal
    c'.inclusion c'.isMaximal he he' φ hφ
  obtain ⟨xb, hxb⟩ := exists_scTorusPoints_cocharacterEval_conj a₀ dG b.inclusion b.isMaximal
    b'.inclusion b'.isMaximal heb heb' φb hφb
  let κ := κV.val.comp (latticeMap (K := K) m).toAddMonoidHom.toMultiplicative
  have hsurr := surjective_pinned hd
  have heq : κU.val = κ := by
    refine eq_of_isInvariantQuotient_of_saturation a₀ c.inclusion c.isMaximal c'.inclusion
      c'.isMaximal l r hc.quotient φ x hx κU.val κ ?_ hsat ?_
    · intro ν'
      rw [hright]
      change _ = κV.val (ofAdd ((ν' ≫ (B).map r) ≫ (B).map m))
      rw [Category.assoc, ← Functor.map_comp, hr, Functor.map_comp, ← Category.assoc, hrightb]
      obtain ⟨y, hy⟩ := hsurr ((sc a₀ c').corootMap K ν' ≫ e'.inv)
      have hy' : (sc a₀ c').corootMap K ν' = ℓ y ≫ e'.hom := by
        rw [hy, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      obtain ⟨d, hd', hdy⟩ := transport_coordinate heH' heHb' hℓ' hℓb' g a' t' ha' htc' hgc
        ν' y hy' 1 (fun _ => one_dvd _)
      change _ = b'.sT (ofAdd ((sc a₀ b').corootMap K (latticeMap g.hom ν')))
      rw [hdy, hy', one_smul, map_add, Preadditive.add_comp, ofAdd_add, map_mul,
        pinned_trivial hd hb.choice' heHb' hℓb' d hd', mul_one]
      obtain ⟨_, -, -, -, -, -, hL⟩ := hd.dualH
      have hcomp := hL.1.injective ((dualTorus_transport_eq_of_isConjugatingIso hd hc.choice' heH').trans
        (dualTorus_transport_eq_of_isConjugatingIso hd hb.choice' heHb').symm)
      rw [← hℓ', ← hℓb']
      exact DFunLike.congr_fun hcomp (ofAdd y)
    · intro lam ν n hn hrel
      refine saturation_positive κ (latticeMap r (φ ν) - latticeMap l ν)
        (fun z N hz => ?_) lam n hn hrel
      have hN : (N : ℤ) ≠ 0 := by exact_mod_cast N.ne_zero
      obtain ⟨hzν, δ, hδ⟩ := divisible_lift (c := c) (c' := c') (b := b) (b' := b')
        hc.quotient k k' f g hf hg φb xb hxb z ν (φ ν) N hz
      obtain ⟨y, hy⟩ := hsurr ((sc a₀ c).corootMap K ν ≫ e.inv)
      have hy₁ : (sc a₀ c).corootMap K ν = ℓ y ≫ e.hom := by
        rw [hy, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      have hy₂ : (sc a₀ c').corootMap K (φ ν) = ℓ y ≫ e'.hom := by
        rw [hφ, hy, Category.assoc]
      have hdvd := dvd_of_central hd hc.choice heH hℓ ν y hy₁ N hzν
      obtain ⟨d, hd₁, hdy⟩ := transport_coordinate heH heHb hℓ hℓb f a t ha htc hfc
        ν y hy₁ (N : ℤ) hdvd
      obtain ⟨d', hd₂, hdy'⟩ := transport_coordinate heH' heHb' hℓ' hℓb' g a' t' ha' htc' hgc
        (φ ν) y hy₂ (N : ℤ) hdvd
      have hcδ := divided_coordinate (a₀ := a₀) (b := b) (b' := b') (ℓ := ℓ)
        φb hφb _ _ δ _ hN hδ y d d' hdy hdy'
      have hval : κV.val (ofAdd (latticeMap p' δ)) = 1 := by
        exact (hrightb δ).trans (by
          rw [hcδ]
          exact pinned_trivial hd hb.choice' heHb' hℓb' _ (sub_mem hd₂ hd₁))
      have hz' := saturation_image hl hr z ν (φ ν) _ hz δ _ hδ
      have hsat' := hsatb _ (latticeMap f.hom ν) _ hN hz'
      rw [sub_eq_add_neg, ofAdd_add, ofAdd_neg, map_mul, map_inv, hval, inv_one, mul_one] at hsat'
      exact hsat'
  exact fun y => DFunLike.congr_fun heq (ofAdd y)

/-- Independence of the inner-form relative value in characteristic zero. -/
theorem independence [CharZero F] (v : AbsoluteValue F ℝ)
    (hd : IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    (hreg : IsStronglyRegularPoint F K γG) (hreg' : IsStronglyRegularPoint F K γG')
    {r r' : ℂ}
    (hr : IsInnerFormRelativeFactorValue D q a₀ dsc dG dH ℓ pair art jH s₀ sH v ψ u
      γH γG γH' γG' r)
    (hr' : IsInnerFormRelativeFactorValue D q a₀ dsc dG dH ℓ pair art jH s₀ sH v ψ u'
      γH γG γH' γG' r') : r = r' := by
  obtain ⟨c, c', U, l, r₀, hc, rfl⟩ := hr
  obtain ⟨b, b', V, p, p', hb, rfl⟩ := hr'
  exact independence_of_pullback v hd hreg hreg' hc hb (dual_pullback hd hc hb)

end Langlands.Endoscopy.TransferFactor.Weil.Inner
