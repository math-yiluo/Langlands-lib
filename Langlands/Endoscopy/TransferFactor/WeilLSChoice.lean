import Langlands.Endoscopy.TransferFactor.WeilLSRelative

/-! # Multiplication of the endoscopic element with fixed extension -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme Multiplicative
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.Cover Langlands.Endoscopy.Rigid
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Weil.LS

universe u

open Langlands.Endoscopy.TransferFactor.Weil.Inner

section Choice
variable {F K : Type u} [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [IsSepClosure F K]
  {W : Type u} [Group W] [TopologicalSpace W] {L : Generic.MatrixLGroup W}
  {D : StandardEndoscopicDatum L} {q : W →* (K ≃ₐ[F] K)}
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  {a₀ : AlgebraicFundamentalGroup.Choice F G} [IsAffineHom a₀.cover.X.hom]
  [LocallyOfFiniteType a₀.cover.X.hom] {dsc : GaloisPinningData F K a₀.cover}
  {dG : GaloisPinningData F K G} {dH : GaloisPinningData F K H}
  {ℓ : cocharacterLattice dH.toSplitPinning.torus →+
    cocharacterLattice dG.toSplitPinning.torus}
  {pair : TorusPairingFamily F K W} {art : Subgroup W → W → Kˣ}
  {jH : PinnedDualTorus dH →* ComplexGL L.untwisted.n} {s₀ sH : W → ComplexGL L.untwisted.n}
  {γH : affinePoints H (CommAlgCat.of F F)} {γG : affinePoints G (CommAlgCat.of F F)}
  {c : QuasiSplitChoice F K L.untwisted G H}
  {E : StandardEndoscopicDatum L}
  {t : extensionCentralizerComponent D → Multiplicative (Ylat F K c.torus) →* ℂˣ}

theorem exists_coordinates
    (hd : IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c) :
    ∃ t, Coordinates D c t := by
  obtain ⟨t, h, hf, hcont, h₀⟩ := family hd hc
  exact ⟨t, h, hf, hcont, h₀⟩

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsSepClosure F K] in
/-- The hypotheses on the pinned groups only use the extension. -/
theorem transfer_data (hg : E.group = D.group)
    (hd : IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH) :
    IsQuasiSplitTransferData E q a₀ dsc dG dH ℓ pair art jH s₀ sH := by
  refine ⟨hd.topologicalGroup, hd.continuous, hd.denseRange, hd.reductive, hd.reductiveH,
    hd.rational, hd.correspondence, hd.dualG, ?_⟩
  rw [hg]
  exact hd.dualH

omit [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] in
/-- The two absolute pairing predicates are constant as the multiplier varies. -/
theorem sc_values (a₀ : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a₀.cover.X.hom]
    [LocallyOfFiniteType a₀.cover.X.hom] (dsc : GaloisPinningData F K a₀.cover)
    (γG : affinePoints G (CommAlgCat.of F F)) (ht : Coordinates D c t)
    (z : extensionCentralizerComponent D) :
    IsDeltaIValue F K (sc a₀ c) dsc c.aData (t z * c.sT) =
      IsDeltaIValue F K (sc a₀ c) dsc c.aData c.sT ∧
    IsDeltaIIIOneValue F K (sc a₀ c) γG c.image (t z * c.sT) =
      IsDeltaIIIOneValue F K (sc a₀ c) γG c.image c.sT := by
  let := preconnected D
  let a := sc a₀ c
  let o : extensionCentralizerComponent D := ⟨1, one_mem D⟩
  let f := fun w => scRestriction F K a (t w)
  have hf (w) := sc_fixed a _ (ht.fixed w)
  let χ : fixedDual (torusAction F K a.scTorus) := ⟨f z, hf z⟩
  have hn : component _ χ = 1 := by
    apply neutral _ f hf (fun y => ht.continuous (a.corootMap K y)) o z
    dsimp [f]
    rw [ht.one o rfl]
    rfl
  have ha (b : TorusH1 F K a.scTorus) (w : ℂˣ) :
      (∃ κ : fixedDual (torusAction F K a.scTorus),
        κ.val = scRestriction F K a (t z * c.sT) ∧ HasTorusValue F K a.scTorus κ b w) ↔
      (∃ κ : fixedDual (torusAction F K a.scTorus),
        κ.val = scRestriction F K a c.sT ∧ HasTorusValue F K a.scTorus κ b w) := by
    constructor <;> rintro ⟨κ, he, hv⟩
    · refine ⟨χ⁻¹ * κ, ?_, pairing_mul a.scPreimage_isTorus (by rw [map_inv, hn, inv_one]) hv⟩
      change χ.val⁻¹ * κ.val = _
      change κ.val = χ.val * scRestriction F K a c.sT at he
      rw [he]
      exact inv_mul_cancel_left χ.val (scRestriction F K a c.sT)
    · refine ⟨χ * κ, ?_, pairing_mul a.scPreimage_isTorus hn hv⟩
      change χ.val * κ.val = χ.val * scRestriction F K a c.sT
      rw [he]
  constructor
  · funext v
    apply propext
    constructor <;> rintro ⟨hr, hd, s, b, κ, hs, hb, hk, hv⟩
    · obtain ⟨κ', hk', hv'⟩ := (ha b v).mp ⟨κ, hk, hv⟩
      exact ⟨hr, hd, s, b, κ', hs, hb, hk', hv'⟩
    · obtain ⟨κ', hk', hv'⟩ := (ha b v).mpr ⟨κ, hk, hv⟩
      exact ⟨hr, hd, s, b, κ', hs, hb, hk', hv'⟩
  · funext v
    apply propext
    constructor <;> rintro ⟨b, κ, hb, hk, hv⟩
    · obtain ⟨κ', hk', hv'⟩ := (ha b v⁻¹).mp ⟨κ, hk, hv⟩
      exact ⟨b, κ', hb, hk', hv'⟩
    · obtain ⟨κ', hk', hv'⟩ := (ha b v⁻¹).mpr ⟨κ, hk, hv⟩
      exact ⟨b, κ', hb, hk', hv'⟩

/-- The only coordinate to change in an admissible choice. -/
abbrev adjust (c : QuasiSplitChoice F K L.untwisted G H)
    (s : Multiplicative (Ylat F K c.torus) →* ℂˣ) :=
  { c with sT := s * c.sT }

/-- The unchanged extension gives the same comparison of χ-embeddings. -/
theorem choice (hg : E.group = D.group) (z : extensionCentralizerComponent D)
    (hs : E.s = z.val * D.s) (v : AbsoluteValue F ℝ)
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c)
    (ht : Coordinates D c t) :
    IsQuasiSplitChoice E q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG (adjust c (t z)) ∧
    deltaQuasiSplitPart E q a₀ dsc pair s₀ sH v (adjust c (t z)) =
      deltaQuasiSplitPart D q a₀ dsc pair s₀ sH v c ∧
    deltaZero E q a₀ dsc pair s₀ sH v γG (adjust c (t z)) =
      deltaZero D q a₀ dsc pair s₀ sH v γG c := by
  classical
  obtain ⟨hi, hj⟩ := sc_values a₀ dsc γG ht z
  let P := fun A : StandardEndoscopicDatum L => IsDeltaIIITwoValue A c.rootDatum c.base
    c.rootDatumH c.baseH (characterLattice.galoisRepresentation F K c.torus)
    (cocharacterLattice.galoisRepresentation F K c.torus) q (pair c.torus)
    (Abelianization.of c.image) c.weilChi c.dualTorus c.rootHom c.rootHomH s₀ sH
  have hk : P E = P D := by
    funext w
    unfold P IsDeltaIIITwoValue IsDeltaIIITwoCocycle
    rw [hg]
  constructor
  · refine ⟨hc.rational, hc.admissible, hc.point, hc.aDatum, hc.chiDatum, hc.chi_weilChi,
      hc.rootDatum, hc.rootSubpairing, hc.rootsH, hc.dualTorus_eq, ?_, ?_, ?_, ?_⟩
    · change c.dualTorus (t z * c.sT) = _
      rw [map_mul, ht.image, hc.sT, hs]
    · exact (congrArg Exists hi).mpr hc.deltaI
    · exact (congrArg Exists hj).mpr hc.deltaIIIOne
    · exact (congrArg Exists hk).mpr hc.deltaIIITwo
  let value (R : ℂˣ → Prop) := if h : ∃ w, R w then h.choose else 1
  let b := adjust c (t z)
  have hi' : deltaI F K (sc a₀ b) dsc b.aData b.sT = deltaI F K (sc a₀ c) dsc c.aData c.sT :=
    congrArg value hi
  have hj' : deltaIIIOne F K (sc a₀ b) γG b.image b.sT = deltaIIIOne F K (sc a₀ c) γG c.image c.sT :=
    congrArg value hj
  have hk' : deltaIIITwo E b.rootDatum b.base b.rootDatumH b.baseH
      (characterLattice.galoisRepresentation F K b.torus)
      (cocharacterLattice.galoisRepresentation F K b.torus) q (pair b.torus)
      (Abelianization.of b.image) b.weilChi b.dualTorus b.rootHom b.rootHomH s₀ sH =
    deltaIIITwo D c.rootDatum c.base c.rootDatumH c.baseH
      (characterLattice.galoisRepresentation F K c.torus)
      (cocharacterLattice.galoisRepresentation F K c.torus) q (pair c.torus)
      (Abelianization.of c.image) c.weilChi c.dualTorus c.rootHom c.rootHomH s₀ sH := congrArg value hk
  constructor
  · unfold deltaQuasiSplitPart
    rw [hi', hk']
  · unfold deltaZero
    rw [hi', hj', hk']

/-- Transfer an inner form evaluation with the same twisting cochain and quotient. -/
theorem inner [CharZero F] (hg : E.group = D.group) (z : extensionCentralizerComponent D)
    (hs : E.s = z.val * D.s) (v : AbsoluteValue F ℝ)
    (hd : IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    {G' : GroupScheme (Spec (CommRingCat.of F))}
    {ψ : affinePoints G' (CommAlgCat.of F K) ≃* affinePoints G (CommAlgCat.of F K)}
    {u : (K ≃ₐ[F] K) → affinePoints a₀.cover (CommAlgCat.of F K)}
    {γH' : affinePoints H (CommAlgCat.of F F)} {g g' : affinePoints G' (CommAlgCat.of F F)} {s : ℂ}
    (hr : IsInnerFormRelativeFactorValue D q a₀ dsc dG dH ℓ pair art jH s₀ sH v ψ u γH g γH' g' s) :
    IsInnerFormRelativeFactorValue E q a₀ dsc dG dH ℓ pair art jH s₀ sH v ψ u γH g γH' g' s := by
  classical
  obtain ⟨c, c', U, l, r, hc, rfl⟩ := hr
  obtain ⟨t, ht⟩ := exists_coordinates hd hc.choice
  obtain ⟨t', ht'⟩ := exists_coordinates hd hc.choice'
  obtain ⟨hb, hQ, -⟩ := choice hg z hs v hc.choice ht
  obtain ⟨hb', hQ', -⟩ := choice hg z hs v hc.choice' ht'
  have he := relative_values hd hc.choice hc.choice' hc.quotient ht ht' z ψ u g g'
  let b := adjust c (t z)
  let b' := adjust c' (t' z)
  let value (R : ℂˣ → Prop) := if h : ∃ w, R w then h.choose else 1
  have heq : deltaIIIOneRel a₀ dG dH ℓ b.inclusion b.isMaximal b'.inclusion b'.isMaximal
      b.inclusionH b'.inclusionH b.embedding b'.embedding l r ψ u g g' b.image b'.image b.sT b'.sT =
    deltaIIIOneRel a₀ dG dH ℓ c.inclusion c.isMaximal c'.inclusion c'.isMaximal
      c.inclusionH c'.inclusionH c.embedding c'.embedding l r ψ u g g' c.image c'.image c.sT c'.sT :=
    congrArg value he
  refine ⟨b, b', U, l, r, ⟨hc.twist, hc.quotient, hb, hb', (congrArg Exists he).mpr hc.deltaIIIOne⟩,
    ?_⟩
  rw [hQ, hQ', heq]

end Choice

end Langlands.Endoscopy.TransferFactor.Weil.LS
