import Langlands.Endoscopy.TransferFactor.ArchInnerIndependenceProof
import Langlands.Endoscopy.TransferFactor.ArchLocalConjugacy
import Langlands.Endoscopy.TransferFactor.WeilInnerConjugacyProof

/-! # Conjugacy for the relative inner-form factor at infinity -/

noncomputable section

section

set_option linter.unusedSectionVars false

open Langlands.Endoscopy.TransferFactor.Weil.Inner (centralizerLeTorus_of_inner pts relative_point
  change_coordinate compare_tori sc)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Arch.Weil.Inner

universe u

open LocalConjugacy
open Langlands.Endoscopy.TransferFactor.Weil.LocalConjugacy (reembed move_conjugator root_sets)

section Recover

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {C : GroupScheme (Spec (CommRingCat.of F))}
  {S S' U V : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : S.toGrp ⟶ C} {j : S'.toGrp ⟶ C} {p : S ⟶ V} {p' : S' ⟶ V}

private theorem pts_smul (f : S ⟶ V) (σ : K ≃ₐ[F] K)
    (x : affinePoints S.toGrp (CommAlgCat.of F K)) :
    pts K f (σ • x) = σ • pts K f x := by
  change (_ ≫ x) ≫ _ = _ ≫ x ≫ _
  rw [Category.assoc]

/-- Recover the first coordinate from the relative cocycles and the second
coordinate. This needs no local constancy of an inner twist cochain. -/
private theorem recover (hv : IsInvariantQuotient F K i j p p')
    (hi : Function.Injective (affinePointsTarget _ i (CommAlgCat.of F K)))
    (m : U ⟶ V)
    (z : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints U.toGrp (CommAlgCat.of F K)))
    (hz : IsLocallyConstant z.val)
    (a' : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints S'.toGrp (CommAlgCat.of F K)))
    (ha' : IsLocallyConstant a'.val)
    (t : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints V.toGrp (CommAlgCat.of F K)))
    (ht : IsLocallyConstant t.val)
    (x : (K ≃ₐ[F] K) → affinePoints S.toGrp (CommAlgCat.of F K))
    (hx : ∀ σ, t.val σ = pts K m (z.val σ) * pts K p' (a'.val σ) * (pts K p (x σ))⁻¹) :
    ∃ (a : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints S.toGrp (CommAlgCat.of F K))),
      IsLocallyConstant a.val ∧ (∀ σ, a.val σ = x σ) ∧
      ∀ σ, t.val σ = pts K m (z.val σ) * pts K p' (a'.val σ) * (pts K p (a.val σ))⁻¹ := by
  have hinj : Function.Injective (pts K p) := by
    apply (injective_iff_map_eq_one _).mpr
    intro y hy
    obtain ⟨w, hw, hw'⟩ := (hv.kernel y 1).mp (by rw [map_one, mul_one]; exact hy)
    apply hi
    rw [hw, ← hw', map_one, inv_one, map_one]
  have he (σ) : pts K p (x σ) = pts K m (z.val σ) * pts K p' (a'.val σ) * (t.val σ)⁻¹ := by
    rw [hx, mul_inv_rev, inv_inv, mul_left_comm, mul_inv_cancel, mul_one]
  refine ⟨⟨x, ?_⟩, ?_, fun _ => rfl, hx⟩
  · intro σ τ
    apply hinj
    rw [map_mul, pts_smul, he, he, he, z.property, t.property, a'.property,
      map_mul, map_mul, pts_smul, pts_smul]
    simp only [smul_mul', smul_inv', mul_inv_rev]
    ac_rfl
  · refine IsLocallyConstant.desc _ (pts K p) ?_ hinj
    change IsLocallyConstant (pts K p ∘ x)
    rw [show pts K p ∘ x = (pts K m ∘ z.val) * (pts K p' ∘ a'.val) * t.val⁻¹ from funext he]
    exact ((hz.comp _).mul (ha'.comp _)).mul ht.inv

end Recover

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [CharZero F]
  [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K]
  {W : Type u} [Group W] [TopologicalSpace W] {L : Generic.MatrixLGroup W}
  {D : StandardEndoscopicDatum L} {q : W →* (K ≃ₐ[F] K)}
  {G G' H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom G'.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  {a₀ : AlgebraicFundamentalGroup.Choice F G} [IsAffineHom a₀.cover.X.hom]
  [LocallyOfFiniteType a₀.cover.X.hom] {dsc : GaloisPinningData F K a₀.cover}
  {dG : GaloisPinningData F K G} {dH : GaloisPinningData F K H}
  {ℓ : cocharacterLattice dH.toSplitPinning.torus →+
    cocharacterLattice dG.toSplitPinning.torus}
  {pair : TorusPairingFamily F K W} {art : Subgroup W → W → Kˣ}
  {jH : PinnedDualTorus dH →* ComplexGL L.untwisted.n} {s₀ sH : W → ComplexGL L.untwisted.n}
  {ψ : affinePoints G' (CommAlgCat.of F K) ≃* affinePoints G (CommAlgCat.of F K)}
  {u : (K ≃ₐ[F] K) → affinePoints a₀.cover (CommAlgCat.of F K)}
  {γH γH' : affinePoints H (CommAlgCat.of F F)} {γG γG' : affinePoints G' (CommAlgCat.of F F)}
  {γH₁ : affinePoints H (CommAlgCat.of F F)} {γG₁ : affinePoints G' (CommAlgCat.of F F)}
  {c c' b b' : QuasiSplitChoice F K L.untwisted G H}
  {U V : CommGroupScheme (Spec (CommRingCat.of F))}
  {l : (sc a₀ c).scTorus ⟶ U} {r : (sc a₀ c').scTorus ⟶ U}
  {p : (sc a₀ b).scTorus ⟶ V} {p' : (sc a₀ b').scTorus ⟶ V}

section Stable

-- Moving the first inclusion changes only one conjugator in the witness for `IsSUElement`.
omit [TopologicalSpace W] [IsAffineHom G'.X.hom] [LocallyOfFiniteType G.X.hom]
  [LocallyOfFiniteType H.X.hom] [IsAffineHom a₀.cover.X.hom]
  [LocallyOfFiniteType a₀.cover.X.hom] in
private theorem reembed_rel
    {j : c.torusH.toGrp ⟶ H} {h : affinePoints H (CommAlgCat.of F K)}
    (hj : ∀ t, affinePointsTarget _ j (CommAlgCat.of F K) t =
      h * affinePointsTarget _ c.inclusionH (CommAlgCat.of F K) t * h⁻¹) :
    IsDeltaIIIOneRelValue a₀ dG dH ℓ c.inclusion c.isMaximal c'.inclusion c'.isMaximal
        c.inclusionH c'.inclusionH c.embedding c'.embedding l r ψ u γG γG' c.image c'.image
        c.sT c'.sT =
    IsDeltaIIIOneRelValue a₀ dG dH ℓ c.inclusion c.isMaximal c'.inclusion c'.isMaximal
        j c'.inclusionH c.embedding c'.embedding l r ψ u γG γG' c.image c'.image
        c.sT c'.sT := by
  have hi : ∀ t, affinePointsTarget _ c.inclusionH (CommAlgCat.of F K) t =
      h⁻¹ * affinePointsTarget _ j (CommAlgCat.of F K) t * (h⁻¹)⁻¹ := by
    intro t
    rw [hj]
    group
  funext w
  apply propext
  constructor
  · rintro ⟨z, κ, hz, ⟨x, x', e, e', y, y', f, f', φ, hx, hx', hy, hy', rest⟩, hw⟩
    exact ⟨z, κ, hz, ⟨x, x', e, e', h * y, y', f, f', φ, hx, hx', move_conjugator hj hy,
      hy', rest⟩, hw⟩
  · rintro ⟨z, κ, hz, ⟨x, x', e, e', y, y', f, f', φ, hx, hx', hy, hy', rest⟩, hw⟩
    exact ⟨z, κ, hz, ⟨x, x', e, e', h⁻¹ * y, y', f, f', φ, hx, hx', move_conjugator hi hy,
      hy', rest⟩, hw⟩

omit [IsAffineHom G'.X.hom] in
private theorem move_inner (v : AbsoluteValue F ℝ)
    (hc : IsInnerFormChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH ψ u γH γH' γG γG' c c' l r)
    {w : ℂ} (hw : w = deltaQuasiSplitPart D q a₀ dsc pair s₀ sH v c /
        deltaQuasiSplitPart D q a₀ dsc pair s₀ sH v c' *
      (deltaIIIOneRel a₀ dG dH ℓ c.inclusion c.isMaximal c'.inclusion c'.isMaximal
        c.inclusionH c'.inclusionH c.embedding c'.embedding l r ψ u γG γG' c.image c'.image
        c.sT c'.sT : ℂ))
    (j : c.torusH.toGrp ⟶ H)
    (hp : affinePointsTarget _ j (CommAlgCat.of F F) c.point = γH₁)
    {h : affinePoints H (CommAlgCat.of F K)}
    (hj : ∀ t, affinePointsTarget _ j (CommAlgCat.of F K) t =
      h * affinePointsTarget _ c.inclusionH (CommAlgCat.of F K) t * h⁻¹)
    (hr : rootFinsetFrom K c.inclusion j c.embedding =
      rootFinsetFrom K c.inclusion c.inclusionH c.embedding)
    (hf : rootFinset K j = rootFinset K c.inclusionH) :
    IsInnerFormRelativeFactorValue D q a₀ dsc dG dH ℓ pair art jH s₀ sH v ψ u
      γH₁ γG γH' γG' w := by
  have hrel := reembed_rel (dG := dG) (dH := dH) (ℓ := ℓ) (ψ := ψ) (u := u) (γG := γG)
    (γG' := γG') (c := c) (c' := c') (l := l) (r := r) hj
  have hq := hc.choice
  obtain ⟨P, β, xH, hsub, hroots, hval, hIII⟩ := reindex hq _ hr
  let b := { c with inclusionH := j, rootDatumH := P, baseH := β, rootHomH := xH }
  obtain ⟨x, e, y, f, hx, hy, hxy⟩ := hq.admissible
  refine ⟨b, c', U, l, r, ⟨hc.twist, hc.quotient, ?_, hc.choice', ?_⟩, ?_⟩
  · refine ⟨hq.rational, ⟨x, e, h * y, f, hx, move_conjugator hj hy, hxy⟩, hp, hq.aDatum,
      hq.chiDatum, hq.chi_weilChi, hq.rootDatum, hsub, hroots, ?_, hq.sT,
      hq.deltaI, hq.deltaIIIOne, hval⟩
    obtain ⟨g, φ, hφ, htor⟩ := hq.dualTorus_eq
    exact ⟨h * g, φ, move_conjugator hj hφ, htor⟩
  · have hval' := hc.deltaIIIOne
    rw [hrel] at hval'
    exact hval'
  · have hQ : deltaQuasiSplitPart D q a₀ dsc pair s₀ sH v c =
        deltaQuasiSplitPart D q a₀ dsc pair s₀ sH v b := by
      have hII : deltaIIOf K c.inclusion j c.embedding c.aData c.chi c.point =
          deltaIIOf K c.inclusion c.inclusionH c.embedding c.aData c.chi c.point := by
        unfold deltaIIOf
        rw [hr]
      have hIV : deltaIVOf K v c.inclusion j c.embedding c.point =
          deltaIVOf K v c.inclusion c.inclusionH c.embedding c.point := by
        unfold deltaIVOf
        rw [hf]
      unfold deltaQuasiSplitPart
      rw [← hII, ← hIV, hIII]
      rfl
    rw [hw, hQ]
    unfold deltaIIIOneRel
    rw [hrel]
    rfl

/-- Use both witnesses to identify the endoscopic centralizers, then transport
the first witness to the new endoscopic point with its relative value unchanged. -/
private theorem stable_inner (v : AbsoluteValue F ℝ)
    (hd : TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    (hc₀ : IsInnerFormChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH ψ u γH γH' γG γG' c c' l r)
    (hb : IsInnerFormChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH ψ u γH₁ γH' γG₁ γG' b b' p p')
    (hreg : IsStronglyRegularPoint F K γG)
    (h : affinePoints H (CommAlgCat.of F K))
    (hh : GaloisPoint.extend F K H γH₁ = h * GaloisPoint.extend F K H γH * h⁻¹)
    (g : affinePoints G' (CommAlgCat.of F F)) (hg : γG₁ = g * γG * g⁻¹)
    {w : ℂ} (hw : w = deltaQuasiSplitPart D q a₀ dsc pair s₀ sH v c /
        deltaQuasiSplitPart D q a₀ dsc pair s₀ sH v c' *
      (deltaIIIOneRel a₀ dG dH ℓ c.inclusion c.isMaximal c'.inclusion c'.isMaximal
        c.inclusionH c'.inclusionH c.embedding c'.embedding l r ψ u γG γG' c.image c'.image
        c.sT c'.sT : ℂ)) :
    IsInnerFormRelativeFactorValue D q a₀ dsc dG dH ℓ pair art jH s₀ sH v ψ u
      γH₁ γG γH' γG' w := by
  obtain ⟨_, _, _, ⟨_, _, ⟨x, _, _, _, hx, -⟩, -⟩, -⟩ := hc₀.deltaIIIOne
  obtain ⟨_, _, _, ⟨_, _, ⟨z, _, _, _, hz, -⟩, -⟩, -⟩ := hb.deltaIIIOne
  have hrc := isStronglyRegularPoint_imageInG a₀ c
    (centralizerLeTorus_of_inner hd.reductive (sc a₀ c) ψ hreg c.image x hx)
  let e := (MulAut.conj (GaloisPoint.extend F K G' g)).trans ψ
  have he : e (GaloisPoint.extend F K G' γG) = ψ (GaloisPoint.extend F K G' γG₁) := by
    rw [hg, map_mul (GaloisPoint.extend F K G'), map_mul (GaloisPoint.extend F K G'),
      map_inv (GaloisPoint.extend F K G')]
    rfl
  have hrb := isStronglyRegularPoint_imageInG a₀ b
    (centralizerLeTorus_of_inner hd.reductive (sc a₀ b) e hreg b.image z (by rw [he]; exact hz))
  have hc := hc₀.choice
  have hc' := hb.choice
  have : Smooth H.X.hom := hd.reductiveH.smooth
  have hcent := endoscopicCentralizerLeTorus F K W L.untwisted 1 D q G H a₀ dsc dG dH ℓ
    pair art jH s₀ sH hd γH c.imageInG c hrc hc
  have hcent' := endoscopicCentralizerLeTorus F K W L.untwisted 1 D q G H a₀ dsc dG dH ℓ
    pair art jH s₀ sH hd γH₁ b.imageInG b hrb hc'
  obtain ⟨_, _, y, f, -, hy, -⟩ := hc.admissible
  obtain ⟨_, _, y', f', -, hy', -⟩ := hc'.admissible
  have hi := conjugatingIsoMaximalTorus F K H hd.reductiveH dH c.torusH c.inclusionH y f hy
  have hi' := conjugatingIsoMaximalTorus F K H hd.reductiveH dH b.torusH b.inclusionH y' f' hy'
  obtain ⟨j, hp, hj⟩ := reembed hi hi' c.point b.point hc.point hc'.point hcent hcent' h hh
  have hr := root_sets hi hj
  have hr' : rootFinsetFrom K c.inclusion j c.embedding =
      rootFinsetFrom K c.inclusion c.inclusionH c.embedding := by
    classical
    simp only [rootFinsetFrom, hr]
  have hf : rootFinset K j = rootFinset K c.inclusionH := by
    classical
    exact congrArg (fun S : Set (splitCharacters F K c.torusH) =>
      if h : S.Finite then h.toFinset else ∅) hr
  exact move_inner v hc₀ hw j hp hj hr' hf

end Stable

section Rational

private theorem compare_projected {P : Type u} [Group P]
    (H D X U Hσ Dσ Xσ : P) (hx : X * U = U * Xσ) :
    let M := D * X * H⁻¹
    (M * (H * U * Hσ⁻¹) * M⁻¹)⁻¹ * (D * U * Dσ⁻¹) = M * (Dσ * Xσ * Hσ⁻¹)⁻¹ := by
  intro M
  have he : M * (H * U * Hσ⁻¹) = (D * U * Dσ⁻¹) * (Dσ * Xσ * Hσ⁻¹) := by
    calc M * (H * U * Hσ⁻¹) = D * (X * U) * Hσ⁻¹ := by unfold M; group
      _ = _ := by rw [hx]; group
  rw [he]
  group

omit [CharZero F] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K]
  [TopologicalSpace W] [IsAffineHom G'.X.hom] [LocallyOfFiniteType G.X.hom]
  [LocallyOfFiniteType H.X.hom] [IsAffineHom a₀.cover.X.hom]
  [LocallyOfFiniteType a₀.cover.X.hom] in
private theorem mapped_rational (hu : IsInnerTwistCochain F K a₀ ψ u)
    (g : affinePoints G' (CommAlgCat.of F F))
    (h d k : affinePoints a₀.cover (CommAlgCat.of F K))
    (s : affinePoints b.torus.toGrp (CommAlgCat.of F K))
    (hs : coverPoints F K a₀ d * ψ (GaloisPoint.extend F K G' g) * (coverPoints F K a₀ h)⁻¹ =
      torusPoints F K (sc a₀ b) s * coverPoints F K a₀ k)
    (f : (sc a₀ c).scTorus ⟶ (sc a₀ b).scTorus)
    (hf : ∀ x, scTorusPoints F K (sc a₀ b) (pts K f x) =
      k * scTorusPoints F K (sc a₀ c) x * k⁻¹)
    (x : (K ≃ₐ[F] K) → affinePoints (sc a₀ c).scTorus.toGrp (CommAlgCat.of F K))
    (y : (K ≃ₐ[F] K) → affinePoints (sc a₀ b).scTorus.toGrp (CommAlgCat.of F K))
    (hx : ∀ σ, scTorusPoints F K (sc a₀ c) (x σ) = h * u σ * (σ • h)⁻¹)
    (hy : ∀ σ, scTorusPoints F K (sc a₀ b) (y σ) = d * u σ * (σ • d)⁻¹)
    (A B : TwistedConjugacy.Cocycle (K ≃ₐ[F] K)
      (affinePoints (sc a₀ b).scTorus.toGrp (CommAlgCat.of F K)))
    (hA : IsLocallyConstant A.val) (hB : IsLocallyConstant B.val)
    (ha : ∀ σ, scTorusPoints F K (sc a₀ b) (A.val σ) = k * (σ • k)⁻¹)
    (hb : ∀ σ, B.val σ = (pts K f (x σ))⁻¹ * y σ) :
    torusH1Map F K (sc a₀ b).scToTorus (lcClass A hA) =
      torusH1Map F K (sc a₀ b).scToTorus (lcClass B hB) := by
  let P := coverPoints F K a₀
  let I := torusPoints F K (sc a₀ b)
  let J := pts K (sc a₀ b).scToTorus
  let X := ψ (GaloisPoint.extend F K G' g)
  let M := P d * X * (P h)⁻¹
  have hM : M = I s * P k := hs
  have proj (w : affinePoints (sc a₀ b).scTorus.toGrp (CommAlgCat.of F K)) :
      I (J w) = P (scTorusPoints F K (sc a₀ b) w) := torusPoints_scToTorus (sc a₀ b) w
  -- In the ordinary torus the factor `s` in `M = I s * P k` gives the coboundary.
  apply Subtype.ext
  apply Quotient.sound
  refine ⟨s⁻¹, fun σ => ?_⟩
  change J (B.val σ) = (s⁻¹)⁻¹ * J (A.val σ) * σ • s⁻¹
  apply torusPoints_injective (sc a₀ b)
  have hπ (w : affinePoints a₀.cover (CommAlgCat.of F K)) : P (σ • w) = σ • P w := by
    change (_ ≫ w) ≫ _ = _ ≫ w ≫ _
    rw [Category.assoc]
  have hσ : I (σ • s) = σ • I s := by
    change (_ ≫ s) ≫ _ = _ ≫ s ≫ _
    rw [Category.assoc]
  have hX : X * P (u σ) = P (u σ) * (σ • X) := by
    have e := hu σ (σ • X)
    rw [inv_smul_smul, show ψ.symm X = _ from ψ.symm_apply_apply _,
      show σ • GaloisPoint.extend F K G' g = GaloisPoint.extend F K G' g from
        GaloisPoint.conjugate_extend F K G' σ g] at e
    exact (eq_mul_inv_iff_mul_eq.mp e)
  have hfx : I (J (pts K f (x σ))) = M * (P h * P (u σ) * (σ • P h)⁻¹) * M⁻¹ := by
    have e : I (J (pts K f (x σ))) = P k * (P h * P (u σ) * (σ • P h)⁻¹) * (P k)⁻¹ := by
      rw [proj, hf, hx, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, hπ]
    calc _ = I s * I (J (pts K f (x σ))) * (I s)⁻¹ := by
            rw [← map_mul, mul_comm s, map_mul, mul_inv_cancel_right]
      _ = _ := by rw [e, hM]; group
  have hBσ : I (J (B.val σ)) = M * (σ • M)⁻¹ := by
    rw [hb, map_mul J, map_inv J, map_mul I, map_inv I, hfx, proj, hy,
      map_mul P, map_mul P, map_inv P, hπ]
    unfold M
    rw [smul_mul', smul_mul', smul_inv']
    exact compare_projected _ _ _ _ _ _ _ hX
  change I (J (B.val σ)) = I _
  rw [hBσ, hM, inv_inv, smul_inv', map_mul I, map_mul I, map_inv I, proj, ha,
    map_mul P, map_inv P, hπ, hσ, smul_mul']
  group

/-- Factor the transport of the two rational images through the cover and the
target torus, and compute the resulting multiplier of `deltaQuasiSplitPart`. -/
private theorem rational_side (v : AbsoluteValue F ℝ)
    (hd : TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH c.imageInG c)
    (hb : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH b.imageInG b)
    (hreg : IsStronglyRegularPoint F K γG)
    (g : affinePoints G' (CommAlgCat.of F F)) (hg : γG₁ = g * γG * g⁻¹)
    (h d : affinePoints a₀.cover (CommAlgCat.of F K))
    (hh : coverPoints F K a₀ h * ψ (GaloisPoint.extend F K G' γG) * (coverPoints F K a₀ h)⁻¹ =
      torusPoints F K (sc a₀ c) (GaloisPoint.extend F K c.torus.toGrp c.image))
    (hd' : coverPoints F K a₀ d * ψ (GaloisPoint.extend F K G' γG₁) * (coverPoints F K a₀ d)⁻¹ =
      torusPoints F K (sc a₀ b) (GaloisPoint.extend F K b.torus.toGrp b.image)) :
    ∃ (k : affinePoints a₀.cover (CommAlgCat.of F K))
      (s : affinePoints b.torus.toGrp (CommAlgCat.of F K))
      (f : (sc a₀ c).scTorus ≅ (sc a₀ b).scTorus)
      (z : TwistedConjugacy.Cocycle (K ≃ₐ[F] K)
        (affinePoints (sc a₀ b).scTorus.toGrp (CommAlgCat.of F K)))
      (hz : IsLocallyConstant z.val) (κ : fixedDual (torusAction F K (sc a₀ b).scTorus))
      (w : ℂˣ),
      coverPoints F K a₀ d * ψ (GaloisPoint.extend F K G' g) * (coverPoints F K a₀ h)⁻¹ =
        torusPoints F K (sc a₀ b) s * coverPoints F K a₀ k ∧
      CentralizerLeTorus F K (sc a₀ c) c.image ∧ CentralizerLeTorus F K (sc a₀ b) b.image ∧
      (coverPoints F K a₀ k * GaloisPoint.extend F K G c.imageInG *
        (coverPoints F K a₀ k)⁻¹ = GaloisPoint.extend F K G b.imageInG) ∧
      (∀ t, scTorusPoints F K (sc a₀ b) (pts K f.hom t) =
        k * scTorusPoints F K (sc a₀ c) t * k⁻¹) ∧
      (∀ σ, scTorusPoints F K (sc a₀ b) (z.val σ) = k * (σ • k)⁻¹) ∧
      κ.val = scRestriction F K (sc a₀ b) b.sT ∧
      HasSignValue F K (sc a₀ b).scTorus κ (lcClass z hz) w ∧
      deltaQuasiSplitPart D q a₀ dsc pair s₀ sH v b =
        deltaQuasiSplitPart D q a₀ dsc pair s₀ sH v c * (w : ℂ) := by
  let e := (MulAut.conj (GaloisPoint.extend F K G' g)).trans ψ
  have he : e (GaloisPoint.extend F K G' γG) = ψ (GaloisPoint.extend F K G' γG₁) := by
    rw [hg, map_mul (GaloisPoint.extend F K G'), map_mul (GaloisPoint.extend F K G'),
      map_inv (GaloisPoint.extend F K G')]
    rfl
  have ht := centralizerLeTorus_of_inner hd.reductive (sc a₀ c) ψ hreg c.image h hh
  have hs := centralizerLeTorus_of_inner hd.reductive (sc a₀ b) e hreg b.image d
    (by rw [he]; exact hd')
  let M := coverPoints F K a₀ d * ψ (GaloisPoint.extend F K G' g) * (coverPoints F K a₀ h)⁻¹
  let I := torusPoints F K (sc a₀ b)
  obtain ⟨k, s, hks⟩ := exists_coverPoints_mul_torusPoints (sc a₀ b) M⁻¹
  have hM : M = I s⁻¹ * coverPoints F K a₀ k⁻¹ := by
    rw [map_inv, map_inv, ← mul_inv_rev]
    exact (inv_eq_iff_eq_inv.mp hks)
  have hconj : M * GaloisPoint.extend F K G c.imageInG * M⁻¹ =
      I (GaloisPoint.extend F K b.torus.toGrp b.image) := by
    rw [extend_imageInG a₀ c, ← hh]
    change _ = torusPoints F K (sc a₀ b) _
    rw [← hd', hg]
    simp only [map_mul, map_inv, M]
    group
  have hk : coverPoints F K a₀ k⁻¹ * GaloisPoint.extend F K G c.imageInG *
        (coverPoints F K a₀ k⁻¹)⁻¹ =
      torusPoints F K (sc a₀ b) (GaloisPoint.extend F K b.torus.toGrp b.image) := by
    calc _ = (I s⁻¹)⁻¹ * (M * GaloisPoint.extend F K G c.imageInG * M⁻¹) * I s⁻¹ := by rw [hM]; group
      _ = _ := by rw [hconj, ← map_inv, ← map_mul, ← map_mul, mul_comm (s⁻¹)⁻¹, inv_inv, mul_inv_cancel_right]
  obtain ⟨f, hf⟩ := compare_tori a₀ c.isMaximal b.isMaximal c.imageInG c.image b.image ht hs
    k⁻¹ (extend_imageInG a₀ c) hk
  obtain ⟨z, hz, κ, w, hrest⟩ := quasiSplitPart_transport v hd hc hb ht hs k⁻¹ hk
  exact ⟨k⁻¹, s⁻¹, f, z, hz, κ, w, hM, ht, hs, hk.trans (extend_imageInG a₀ b).symm, hf, hrest⟩

private theorem cancel_pairings (x y : ℂ) (r w w' : ℂˣ) :
    x / y * (r : ℂ) = x * (w : ℂ) / (y * (w' : ℂ)) * ((r * w' * w⁻¹ : ℂˣ) : ℂ) := by
  simp only [Units.val_mul, Units.val_inv_eq_inv_val, div_eq_mul_inv, mul_inv_rev]
  field_simp

private theorem rational_inner (v : AbsoluteValue F ℝ)
    (hd : TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    (hreg : IsStronglyRegularPoint F K γG) (hreg' : IsStronglyRegularPoint F K γG')
    (g₀ : affinePoints G' (CommAlgCat.of F F)) (hg₀ : γG₁ = g₀ * γG * g₀⁻¹)
    (hc : IsInnerFormChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH ψ u γH γH' γG γG' c c' l r)
    (hb : IsInnerFormChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH ψ u γH γH' γG₁ γG' b b' p p') :
    deltaQuasiSplitPart D q a₀ dsc pair s₀ sH v c /
        deltaQuasiSplitPart D q a₀ dsc pair s₀ sH v c' *
      (deltaIIIOneRel a₀ dG dH ℓ c.inclusion c.isMaximal c'.inclusion c'.isMaximal
        c.inclusionH c'.inclusionH c.embedding c'.embedding l r ψ u γG γG' c.image c'.image
        c.sT c'.sT : ℂ) =
    deltaQuasiSplitPart D q a₀ dsc pair s₀ sH v b /
        deltaQuasiSplitPart D q a₀ dsc pair s₀ sH v b' *
      (deltaIIIOneRel a₀ dG dH ℓ b.inclusion b.isMaximal b'.inclusion b'.isMaximal
        b.inclusionH b'.inclusionH b.embedding b'.embedding p p' ψ u γG₁ γG' b.image b'.image
        b.sT b'.sT : ℂ) := by
  let _ : Fact Arch.TorusDualityStatement.{u} := ⟨Arch.torusDuality⟩
  unfold deltaIIIOneRel
  rw [dite_eq_left hc.deltaIIIOne, dite_eq_left hb.deltaIIIOne]
  obtain ⟨_, κU, ⟨z, hz, ⟨h, h', x, x', hh, hh', hx⟩, rfl⟩, hU, hv⟩ :=
    hc.deltaIIIOne.choose_spec
  obtain ⟨_, κV, ⟨t, ht, ⟨d, d', y, y', hD, hD', hy⟩, rfl⟩, hV, hv'⟩ :=
    hb.deltaIIIOne.choose_spec
  obtain ⟨k, s, f, A, hA, κ, w, hM, ht₁, hs₁, hk, hf, ha, hκ, hw, hQ⟩ :=
    rational_side (ψ := ψ) v hd hc.choice hb.choice hreg g₀ hg₀ h d hh hD
  obtain ⟨g, A', hA', κ', w', ht₂, hs₂, hk', hg, ha', hκ', hw', hQ'⟩ :=
    one_side (ψ := ψ) v hd hc.choice' hb.choice' hreg' h' d' hh' hD'
  obtain ⟨m, hl, hr⟩ := TransferFactor.Weil.Inner.descend hc.quotient hb.quotient (sc a₀ c).scPreimage_isTorus
    (sc a₀ c').scPreimage_isTorus f.hom g.hom k (d' * h'⁻¹) hf hg
  have hm := dual_pullback hd hc hb k (d' * h'⁻¹) f g m κU κV ht₁ hs₁ ht₂ hs₂ hk hk' hf hg hl hr hU hV
  obtain ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, hp, hp', -⟩ := hV
  have h₁ : IsDualPullback F K p κ κV := by
    intro ν
    rw [hκ]
    exact (hp ν).symm
  have h₂ : IsDualPullback F K p' κ' κV := by
    intro ν
    rw [hκ']
    exact (hp' ν).symm
  -- The twisted coordinates need not be cocycles separately. Recover their ratio
  -- from the two relative cocycles and the ordinary change on the reference side.
  obtain ⟨B, hB, hbx, hbt⟩ := recover hb.quotient (scTorusPoints_injective F K (sc a₀ b))
    m z hz A' hA' t ht (fun σ => (pts K f.hom (x σ))⁻¹ * y σ) (fun σ => by
      rw [(hy σ).2.2, (hx σ).2.2]
      apply relative_point hb.quotient f.hom g.hom m hl hr (x σ) (x' σ)
        (y σ) _ (y' σ) (A'.val σ) 1 (Subgroup.one_mem _)
      · rw [one_mul, mul_inv_cancel_left]
      · have e := change_coordinate a₀ c'.isMaximal b'.isMaximal g.hom h' d' (u σ) (u σ)
          σ _ _ _ (by rw [mul_inv_cancel]; exact Subgroup.one_mem _) hg
          (hx σ).2.1 (hy σ).2.1 (ha' σ)
        rwa [mul_inv_cancel] at e)
  have hmap := mapped_rational (c := c) (b := b) hc.twist g₀ h d k s hM f.hom hf x y
    (fun σ => (hx σ).1) (fun σ => (hy σ).1) A B hA hB ha hbx
  -- The fixed lift makes the pairing with `κ` factor through the projected class.
  obtain ⟨ρ, hρ⟩ := fixed_lift hd hb.choice
  have hpρ : IsDualPullback F K (sc a₀ b).scToTorus κ ρ := by
    intro ν
    rw [hκ, ← hρ]
    rfl
  have hwB : HasSignValue F K (sc a₀ b).scTorus κ (lcClass B hB) w := by
    obtain ⟨w₀, hw₀, -⟩ := existsUnique_hasSignValue F K _ (sc a₀ b).scPreimage_isTorus κ
      (lcClass B hB)
    have hwa := hasSignValue_torusH1Map F K _ _ (sc a₀ b).scToTorus hpρ hw
    have hwb := hasSignValue_torusH1Map F K _ _ (sc a₀ b).scToTorus hpρ hw₀
    rw [hmap] at hwa
    rw [(existsUnique_hasSignValue F K b.torus b.isMaximal.1 ρ _).unique hwa hwb]
    exact hw₀
  have hval := hasSignValue_lcClass_of_eq_mul_mul_inv hc.quotient.isTorus
    (sc a₀ b').scPreimage_isTorus (sc a₀ b).scPreimage_isTorus hb.quotient.isTorus m p' p
    hm h₂ h₁ z hz A' hA' B hB t ht hbt hv hw' hwB
  have he := (existsUnique_hasSignValue F K V hb.quotient.isTorus κV (lcClass t ht)).unique
    hv' hval
  rw [hQ, hQ', he]
  exact cancel_pairings _ _ _ _ _

end Rational

/-- Invariance for a stable conjugation on the endoscopic side and an
arbitrary rational conjugation on the inner form. -/
theorem conjugacy (v : AbsoluteValue F ℝ)
    (hd : TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    (hreg : IsStronglyRegularPoint F K γG) (hreg' : IsStronglyRegularPoint F K γG')
    (h : affinePoints H (CommAlgCat.of F K))
    (hh : GaloisPoint.extend F K H γH₁ = h * GaloisPoint.extend F K H γH * h⁻¹)
    (g : affinePoints G' (CommAlgCat.of F F)) (hg : γG₁ = g * γG * g⁻¹)
    {w w' : ℂ}
    (hw : IsInnerFormRelativeFactorValue D q a₀ dsc dG dH ℓ pair art jH s₀ sH v ψ u
      γH γG γH' γG' w)
    (hw' : IsInnerFormRelativeFactorValue D q a₀ dsc dG dH ℓ pair art jH s₀ sH v ψ u
      γH₁ γG₁ γH' γG' w') : w = w' := by
  obtain ⟨c, c', U, l, r, hc, he⟩ := hw
  obtain ⟨b, b', V, p, p', hb, rfl⟩ := hw'
  obtain ⟨_, _, _, _, _, hc₁, rfl⟩ := stable_inner v hd hc hb hreg h hh g hg he
  exact rational_inner v hd hreg hreg' g hg hc₁ hb

end Langlands.Endoscopy.TransferFactor.Arch.Weil.Inner

namespace Langlands.Endoscopy.TransferFactor.Arch.Weil

universe u

/-- Langlands–Shelstad 4.1.C for the relative factor of an inner form. -/
theorem innerFormRelativeFactorConjugacy :
    InnerFormRelativeFactorConjugacyStatement.{u} := by
  intro F K _ _ _ _ _ _ W _ _ L D q G G' H _ _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art jH s₀ sH
    v ψ u hd _ γH γH₁ γH' γG γG₁ γG' r r₁ hreg hreg' hh hg hr hr₁
  obtain ⟨h, hh⟩ := hh
  obtain ⟨g, hg⟩ := hg
  exact Inner.conjugacy v hd hreg hreg' h hh g hg hr hr₁

end Langlands.Endoscopy.TransferFactor.Arch.Weil

end
