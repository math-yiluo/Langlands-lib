import Langlands.Endoscopy.TransferFactor.ArchChoicePoint
import Langlands.Endoscopy.TransferFactor.WeilInnerQuotient

/-! # Changes of coordinates and sign pairings in the inner-form factor -/

noncomputable section

section

set_option linter.unusedSectionVars false

namespace Langlands.Endoscopy.TransferFactor.Arch

open Langlands.Endoscopy.Rigid

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open scoped _root_.CategoryTheory.MonObj
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.TransferFactor
open TwistedConjugacy StableOrbit

universe u

set_option backward.isDefEq.respectTransparency false

section Values

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [CharZero F]
  [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K]

/-- **Tate–Nakayama value of a product of images of cocycles.** If `e = m(B) a₁(A₁) a₂(A₂)⁻¹`
for homomorphisms of tori `m : U → V`, `aᵢ : Tᵢ → V` along which `κ` pulls back to `κ_U`,
`κ₁`, `κ₂`, then the value of `[e]` at `κ` is `r w₁ w₂⁻¹` for the values `r`, `w₁`, `w₂` of
`[B]`, `[A₁]`, `[A₂]` (multiplicativity and naturality of the Tate–Nakayama pairing). -/
theorem hasSignValue_lcClass_of_eq_mul_mul_inv
    {U T₁ T₂ V : CommGroupScheme (Spec (CommRingCat.of F))}
    (_hU : IsTorus U.toGrp) (_hT₁ : IsTorus T₁.toGrp) (_hT₂ : IsTorus T₂.toGrp)
    (hV : IsTorus V.toGrp) (m : U ⟶ V) (a₁ : T₁ ⟶ V) (a₂ : T₂ ⟶ V)
    {κU : fixedDual (torusAction F K U)} {κ₁ : fixedDual (torusAction F K T₁)}
    {κ₂ : fixedDual (torusAction F K T₂)} {κ : fixedDual (torusAction F K V)}
    (hm : IsDualPullback F K m κU κ) (h₁ : IsDualPullback F K a₁ κ₁ κ)
    (h₂ : IsDualPullback F K a₂ κ₂ κ)
    (B : Cocycle (K ≃ₐ[F] K) (affinePoints U.toGrp (CommAlgCat.of F K)))
    (hB : IsLocallyConstant B.val)
    (A₁ : Cocycle (K ≃ₐ[F] K) (affinePoints T₁.toGrp (CommAlgCat.of F K)))
    (hA₁ : IsLocallyConstant A₁.val)
    (A₂ : Cocycle (K ≃ₐ[F] K) (affinePoints T₂.toGrp (CommAlgCat.of F K)))
    (hA₂ : IsLocallyConstant A₂.val)
    (e : Cocycle (K ≃ₐ[F] K) (affinePoints V.toGrp (CommAlgCat.of F K)))
    (he : IsLocallyConstant e.val)
    (h : ∀ σ, e.val σ =
      affinePointsTarget U.toGrp (CommGroupScheme.groupHom m) (CommAlgCat.of F K) (B.val σ) *
        affinePointsTarget T₁.toGrp (CommGroupScheme.groupHom a₁) (CommAlgCat.of F K)
          (A₁.val σ) *
        (affinePointsTarget T₂.toGrp (CommGroupScheme.groupHom a₂) (CommAlgCat.of F K)
          (A₂.val σ))⁻¹)
    {r w₁ w₂ : ℂˣ} (hr : HasSignValue F K U κU (lcClass B hB) r)
    (hw₁ : HasSignValue F K T₁ κ₁ (lcClass A₁ hA₁) w₁)
    (hw₂ : HasSignValue F K T₂ κ₂ (lcClass A₂ hA₂) w₂) :
    HasSignValue F K V κ (lcClass e he) (r * w₁ * w₂⁻¹) := by
  let _ : Fact Arch.TorusDualityStatement.{u} := ⟨Arch.torusDuality⟩
  obtain ⟨χ, hχ⟩ := exists_hom_hasSignValue_iff V hV κ
  have e₀ := (hχ _ _).1 (hasSignValue_torusH1Map F K _ _ m hm hr)
  have e₁ := (hχ _ _).1 (hasSignValue_torusH1Map F K _ _ a₁ h₁ hw₁)
  have e₂ := (hχ _ _).1 (hasSignValue_torusH1Map F K _ _ a₂ h₂ hw₂)
  have key : ∀ (z t : Cocycle (K ≃ₐ[F] K) (affinePoints V.toGrp (CommAlgCat.of F K)))
      (hz : IsLocallyConstant z.val) (ht : IsLocallyConstant t.val),
      (∀ σ, z.val σ = t.val σ) → lcClass z hz = lcClass t ht := by
    intro z t hz ht hzt
    cases (Subtype.ext (funext hzt) : z = t)
    rfl
  have hcl : lcClass e he = torusH1Map F K m (lcClass B hB) *
      torusH1Map F K a₁ (lcClass A₁ hA₁) * (torusH1Map F K a₂ (lcClass A₂ hA₂))⁻¹ := by
    rw [torusH1Map_lcClass_eq_mapCocycle, torusH1Map_lcClass_eq_mapCocycle,
      torusH1Map_lcClass_eq_mapCocycle, ← lcClass_invCocycle_eq, ← lcClass_mulCocycle_eq,
      ← lcClass_mulCocycle_eq]
    exact key _ _ _ _ h
  apply (hχ _ _).2
  rw [hcl, map_mul, map_mul, map_inv, e₀, e₁, e₂]

end Values

end Langlands.Endoscopy.TransferFactor.Arch

end

section

set_option linter.unusedSectionVars false

open Langlands.Endoscopy.TransferFactor.Weil.Inner (invariant_of_conjugator)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Arch.Weil.Inner

universe u

section Transport

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {G : GroupScheme (Spec (CommRingCat.of F))}
variable [CharZero F] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))]
  {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {aL : W → ComplexGL L.n} {D : EndoscopicDatum L aL} {q : W →* (K ≃ₐ[F] K)}
  {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  {a₀ : AlgebraicFundamentalGroup.Choice F G} [IsAffineHom a₀.cover.X.hom]
  [LocallyOfFiniteType a₀.cover.X.hom] {dsc : GaloisPinningData F K a₀.cover}
  {dG : GaloisPinningData F K G} {dH : GaloisPinningData F K H}
  {ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus}
  {pair : TorusPairingFamily F K W} {art : Subgroup W → W → Kˣ}
  {jH : PinnedDualTorus dH →* ComplexGL L.n} {s₀ sH : W → ComplexGL L.n}

/-- Moving the admissible embedding from `c` to `b` multiplies the quasi-split
part by the pairing of the ordinary cocycle of the conjugator with `s` on `b`.
Keeping this cocycle allows direct cancellation against the relative term. -/
theorem quasiSplitPart_transport (v : AbsoluteValue F ℝ)
    (hd : TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    {γH : affinePoints H (CommAlgCat.of F F)} {c b : QuasiSplitChoice F K L G H}
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH c.imageInG c)
    (hb : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH b.imageInG b)
    (ht : CentralizerLeTorus F K (choiceWithTorus a₀ c.inclusion c.isMaximal) c.image)
    (hs : CentralizerLeTorus F K (choiceWithTorus a₀ b.inclusion b.isMaximal) b.image)
    (k : affinePoints a₀.cover (CommAlgCat.of F K))
    (hk : coverPoints F K a₀ k * GaloisPoint.extend F K G c.imageInG * (coverPoints F K a₀ k)⁻¹ =
      torusPoints F K (choiceWithTorus a₀ b.inclusion b.isMaximal)
        (GaloisPoint.extend F K b.torus.toGrp b.image)) :
    ∃ (z : TwistedConjugacy.Cocycle (K ≃ₐ[F] K)
        (affinePoints (choiceWithTorus a₀ b.inclusion b.isMaximal).scTorus.toGrp (CommAlgCat.of F K)))
      (hz : IsLocallyConstant z.val)
      (κ : fixedDual (torusAction F K (choiceWithTorus a₀ b.inclusion b.isMaximal).scTorus))
      (w : ℂˣ),
      (∀ σ, scTorusPoints F K (choiceWithTorus a₀ b.inclusion b.isMaximal) (z.val σ) =
        k * (σ • k)⁻¹) ∧
      κ.val = scRestriction F K (choiceWithTorus a₀ b.inclusion b.isMaximal) b.sT ∧
      HasSignValue F K (choiceWithTorus a₀ b.inclusion b.isMaximal).scTorus κ (lcClass z hz) w ∧
      deltaQuasiSplitPart D q a₀ dsc pair s₀ sH v b =
        deltaQuasiSplitPart D q a₀ dsc pair s₀ sH v c * (w : ℂ) := by
  let _ : Fact Arch.TorusDualityStatement.{u} := ⟨Arch.torusDuality⟩
  let a := choiceWithTorus a₀ b.inclusion b.isMaximal
  obtain ⟨z, hz, hx⟩ := invariant_of_conjugator a c.imageInG b.image hs k hk
  obtain ⟨-, -, κ, -, hκ, -⟩ := hb.deltaIIIOne
  obtain ⟨w, hw, -⟩ := existsUnique_hasSignValue F K a.scTorus a.scPreimage_isTorus κ (lcClass z hz)
  refine ⟨z, hz, κ, w, hx, hκ, hw, ?_⟩
  have hv : IsDeltaIIIOneValue F K a c.imageInG b.image b.sT w⁻¹ :=
    ⟨_, κ, ⟨z, hz, ⟨k, hk, hx⟩, rfl⟩, hκ, by rwa [inv_inv]⟩
  have hb' : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH c.imageInG b :=
    { hb with deltaIIIOne := ⟨_, hv⟩ }
  have hreg := isStronglyRegularPoint_imageInG a₀ c ht
  rw [← deltaZero_imageInG_eq D q a₀ dsc dG dH ℓ pair art jH s₀ sH v hc ht,
    deltaZeroIndependence F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH v hd
      γH c.imageInG c b hreg hc hb']
  unfold deltaZero deltaQuasiSplitPart
  rw [deltaIIIOneValueEq F K G a _ _ _ _ hs hv, Units.val_inv_eq_inv_val]
  field_simp

end Transport

end Langlands.Endoscopy.TransferFactor.Arch.Weil.Inner

end

section

set_option linter.unusedSectionVars false

open Langlands.Endoscopy.TransferFactor.Weil.Inner (centralizerLeTorus_of_inner cochain_difference
  pts relative_point change_coordinate compare_tori sc)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Arch.Weil.Inner

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

section Assemble

variable [CharZero F] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K]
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

/-- A comparison on one side of a relative factor. The isomorphism of tori
and the ordinary cocycle have the same specified conjugator. -/
theorem one_side (v : AbsoluteValue F ℝ)
    (hd : TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH c.imageInG c)
    (hb : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH b.imageInG b)
    (hreg : IsStronglyRegularPoint F K γG)
    (h d : affinePoints a₀.cover (CommAlgCat.of F K))
    (hh : coverPoints F K a₀ h * ψ (GaloisPoint.extend F K G' γG) * (coverPoints F K a₀ h)⁻¹ =
      torusPoints F K (sc a₀ c) (GaloisPoint.extend F K c.torus.toGrp c.image))
    (hd' : coverPoints F K a₀ d * ψ (GaloisPoint.extend F K G' γG) * (coverPoints F K a₀ d)⁻¹ =
      torusPoints F K (sc a₀ b) (GaloisPoint.extend F K b.torus.toGrp b.image)) :
    ∃ (f : (sc a₀ c).scTorus ≅ (sc a₀ b).scTorus)
      (z : TwistedConjugacy.Cocycle (K ≃ₐ[F] K)
        (affinePoints (sc a₀ b).scTorus.toGrp (CommAlgCat.of F K)))
      (hz : IsLocallyConstant z.val) (κ : fixedDual (torusAction F K (sc a₀ b).scTorus))
      (w : ℂˣ),
      CentralizerLeTorus F K (sc a₀ c) c.image ∧ CentralizerLeTorus F K (sc a₀ b) b.image ∧
      (coverPoints F K a₀ (d * h⁻¹) * GaloisPoint.extend F K G c.imageInG *
        (coverPoints F K a₀ (d * h⁻¹))⁻¹ = GaloisPoint.extend F K G b.imageInG) ∧
      (∀ t, scTorusPoints F K (sc a₀ b) (pts K f.hom t) =
        d * h⁻¹ * scTorusPoints F K (sc a₀ c) t * (d * h⁻¹)⁻¹) ∧
      (∀ σ, scTorusPoints F K (sc a₀ b) (z.val σ) = d * h⁻¹ * (σ • (d * h⁻¹))⁻¹) ∧
      κ.val = scRestriction F K (sc a₀ b) b.sT ∧
      HasSignValue F K (sc a₀ b).scTorus κ (lcClass z hz) w ∧
      deltaQuasiSplitPart D q a₀ dsc pair s₀ sH v b =
        deltaQuasiSplitPart D q a₀ dsc pair s₀ sH v c * (w : ℂ) := by
  have ht := centralizerLeTorus_of_inner hd.reductive (sc a₀ c) ψ hreg c.image h hh
  have hs := centralizerLeTorus_of_inner hd.reductive (sc a₀ b) ψ hreg b.image d hd'
  have hk : coverPoints F K a₀ (d * h⁻¹) * GaloisPoint.extend F K G c.imageInG *
        (coverPoints F K a₀ (d * h⁻¹))⁻¹ =
      torusPoints F K (sc a₀ b) (GaloisPoint.extend F K b.torus.toGrp b.image) := by
    rw [extend_imageInG a₀ c, ← hh, ← hd', map_mul, map_inv]
    group
  obtain ⟨f, hf⟩ := compare_tori a₀ c.isMaximal b.isMaximal c.imageInG c.image b.image ht hs
    (d * h⁻¹) (extend_imageInG a₀ c) hk
  obtain ⟨z, hz, κ, w, hrest⟩ := quasiSplitPart_transport v hd hc hb ht hs (d * h⁻¹) hk
  exact ⟨f, z, hz, κ, w, ht, hs, hk.trans (extend_imageInG a₀ b).symm, hf, hrest⟩

private theorem cancel_pairings (x y : ℂ) (r w w' : ℂˣ) :
    x / y * (r : ℂ) = x * (w : ℂ) / (y * (w' : ℂ)) * ((r * w' * w⁻¹ : ℂˣ) : ℂ) := by
  simp only [Units.val_mul, Units.val_inv_eq_inv_val, div_eq_mul_inv, mul_inv_rev]
  field_simp

/-- The independence calculation given compatibility of the two dual elements
on the invariant quotients. -/
theorem independence_of_pullback (v : AbsoluteValue F ℝ)
    (hd : TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    (hreg : IsStronglyRegularPoint F K γG) (hreg' : IsStronglyRegularPoint F K γG')
    {l : (sc a₀ c).scTorus ⟶ U} {r : (sc a₀ c').scTorus ⟶ U}
    {p : (sc a₀ b).scTorus ⟶ V} {p' : (sc a₀ b').scTorus ⟶ V}
    (hc : IsInnerFormChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH ψ u γH γH' γG γG' c c' l r)
    (hb : IsInnerFormChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH ψ u' γH γH' γG γG' b b' p p')
    (hpull : ∀ (k k' : affinePoints a₀.cover (CommAlgCat.of F K))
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
      IsDualPullback F K m κU κV) :
    deltaQuasiSplitPart D q a₀ dsc pair s₀ sH v c /
        deltaQuasiSplitPart D q a₀ dsc pair s₀ sH v c' *
      (deltaIIIOneRel a₀ dG dH ℓ c.inclusion c.isMaximal c'.inclusion c'.isMaximal
        c.inclusionH c'.inclusionH c.embedding c'.embedding l r ψ u γG γG' c.image c'.image
        c.sT c'.sT : ℂ) =
    deltaQuasiSplitPart D q a₀ dsc pair s₀ sH v b /
        deltaQuasiSplitPart D q a₀ dsc pair s₀ sH v b' *
      (deltaIIIOneRel a₀ dG dH ℓ b.inclusion b.isMaximal b'.inclusion b'.isMaximal
        b.inclusionH b'.inclusionH b.embedding b'.embedding p p' ψ u' γG γG' b.image b'.image
        b.sT b'.sT : ℂ) := by
  let _ : Fact Arch.TorusDualityStatement.{u} := ⟨Arch.torusDuality⟩
  unfold deltaIIIOneRel
  rw [dite_eq_left hc.deltaIIIOne, dite_eq_left hb.deltaIIIOne]
  obtain ⟨_, κU, ⟨z, hz, ⟨h, h', x, x', hh, hh', hx⟩, rfl⟩, hU, hv⟩ :=
    hc.deltaIIIOne.choose_spec
  obtain ⟨_, κV, ⟨t, ht, ⟨d, d', y, y', hD, hD', hy⟩, rfl⟩, hV, hv'⟩ :=
    hb.deltaIIIOne.choose_spec
  obtain ⟨f, A, hA, κ, w, ht₁, hs₁, hk, hf, ha, hκ, hw, hQ⟩ :=
    one_side (ψ := ψ) v hd hc.choice hb.choice hreg h d hh hD
  obtain ⟨g, A', hA', κ', w', ht₂, hs₂, hk', hg, ha', hκ', hw', hQ'⟩ :=
    one_side (ψ := ψ) v hd hc.choice' hb.choice' hreg' h' d' hh' hD'
  obtain ⟨m, hl, hr⟩ := TransferFactor.Weil.Inner.descend hc.quotient hb.quotient (sc a₀ c).scPreimage_isTorus
    (sc a₀ c').scPreimage_isTorus f.hom g.hom (d * h⁻¹) (d' * h'⁻¹) hf hg
  have hm := hpull _ _ f g m κU κV ht₁ hs₁ ht₂ hs₂ hk hk' hf hg hl hr hU hV
  obtain ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, hp, hp', -⟩ := hV
  have h₁ : IsDualPullback F K p κ κV := by
    intro ν
    rw [hκ]
    exact (hp ν).symm
  have h₂ : IsDualPullback F K p' κ' κV := by
    intro ν
    rw [hκ']
    exact (hp' ν).symm
  have hval := hasSignValue_lcClass_of_eq_mul_mul_inv hc.quotient.isTorus
    (sc a₀ b').scPreimage_isTorus (sc a₀ b).scPreimage_isTorus hb.quotient.isTorus m p' p
    hm h₂ h₁ z hz A' hA' A hA t ht (fun σ => by
      rw [(hy σ).2.2, (hx σ).2.2]
      have hcentral := cochain_difference hd.reductive a₀ hc.twist hb.twist σ
      exact relative_point hb.quotient f.hom g.hom m hl hr (x σ) (x' σ)
        (y σ) (A.val σ) (y' σ) (A'.val σ) _ hcentral
        (change_coordinate a₀ c.isMaximal b.isMaximal f.hom h d _ _ σ _ _ _ hcentral hf
          (hx σ).1 (hy σ).1 (ha σ))
        (change_coordinate a₀ c'.isMaximal b'.isMaximal g.hom h' d' _ _ σ _ _ _ hcentral hg
          (hx σ).2.1 (hy σ).2.1 (ha' σ))) hv hw' hw
  have he := (existsUnique_hasSignValue F K V hb.quotient.isTorus κV (lcClass t ht)).unique
    hv' hval
  rw [hQ, hQ', he]
  exact cancel_pairings _ _ _ _ _

end Assemble

end Langlands.Endoscopy.TransferFactor.Arch.Weil.Inner

end
