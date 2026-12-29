import Langlands.Endoscopy.TransferFactor.WeilInnerTransport
import Langlands.Endoscopy.TransferFactor.TorusTransportFields
import Langlands.Endoscopy.Rigid.InvariantQuotientDescent
import Langlands.Endoscopy.Rigid.CommonObjectTateNakayama

/-! # Comparing presentations of the invariant quotient -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Weil.Inner

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

section Quotient

variable {C : GroupScheme (Spec (CommRingCat.of F))}
    {T T' S S' U V : CommGroupScheme (Spec (CommRingCat.of F))}
    {i : T.toGrp ⟶ C} {i' : T'.toGrp ⟶ C} {j : S.toGrp ⟶ C} {j' : S'.toGrp ⟶ C}
    {l : T ⟶ U} {r : T' ⟶ U} {p : S ⟶ V} {q : S' ⟶ V}

/-- The point map of a homomorphism of tori over the splitting field. -/
abbrev pts (K : Type u) [Field K] [Algebra F K] (f : T ⟶ U) :=
  affinePointsTarget T.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of F K)

theorem pts_comp (f : T ⟶ U) (g : U ⟶ V) (x : affinePoints T.toGrp (CommAlgCat.of F K)) :
    pts K (f ≫ g) x = pts K g (pts K f x) :=
  affinePointsTarget_comp (CommGroupScheme.groupHom f) (CommGroupScheme.groupHom g) x

/-- A map given by conjugation on each preimage torus descends to the
quotient, since it preserves the antidiagonal centre. -/
theorem descend [CharZero F] [IsSepClosure F K]
    (hu : IsInvariantQuotient F K i i' l r) (hv : IsInvariantQuotient F K j j' p q)
    (ht : IsTorus T.toGrp) (ht' : IsTorus T'.toGrp)
    (f : T ⟶ S) (g : T' ⟶ S') (k k' : affinePoints C (CommAlgCat.of F K))
    (hf : ∀ x, affinePointsTarget _ j (CommAlgCat.of F K) (pts K f x) =
      k * affinePointsTarget _ i (CommAlgCat.of F K) x * k⁻¹)
    (hg : ∀ y, affinePointsTarget _ j' (CommAlgCat.of F K) (pts K g y) =
      k' * affinePointsTarget _ i' (CommAlgCat.of F K) y * k'⁻¹) :
    ∃ m : U ⟶ V, l ≫ m = f ≫ p ∧ r ≫ m = g ≫ q := by
  refine Rigid.exists_hom_of_isInvariantQuotient hu ht ht' hv.isTorus (f ≫ p) (g ≫ q) ?_
  rintro x y ⟨z, hx, hy⟩
  change pts K (f ≫ p) x * pts K (g ≫ q) y = 1
  rw [pts_comp, pts_comp]
  apply (hv.kernel _ _).mpr
  refine ⟨z, ?_, ?_⟩
  · rw [hf, hx, Subgroup.mem_center_iff.mp (inv_mem z.property) k, mul_inv_cancel_right]
  · rw [hg, hy, Subgroup.mem_center_iff.mp z.property k', mul_inv_cancel_right]

/-- The relative cocycle changes by the inverse of the first ordinary
cocycle and the second ordinary cocycle. A common central multiplier
in both coordinates vanishes in the quotient. -/
theorem relative_point (hv : IsInvariantQuotient F K j j' p q)
    (f : T ⟶ S) (g : T' ⟶ S') (m : U ⟶ V)
    (hl : l ≫ m = f ≫ p) (hr : r ≫ m = g ≫ q)
    (x : affinePoints T.toGrp (CommAlgCat.of F K))
    (x' : affinePoints T'.toGrp (CommAlgCat.of F K))
    (y a : affinePoints S.toGrp (CommAlgCat.of F K))
    (y' a' : affinePoints S'.toGrp (CommAlgCat.of F K))
    (z : affinePoints C (CommAlgCat.of F K)) (hz : z ∈ Subgroup.center _)
    (hy : affinePointsTarget _ j (CommAlgCat.of F K) y =
      z * affinePointsTarget _ j (CommAlgCat.of F K) (pts K f x * a))
    (hy' : affinePointsTarget _ j' (CommAlgCat.of F K) y' =
      z * affinePointsTarget _ j' (CommAlgCat.of F K) (pts K g x' * a')) :
    (pts K p y)⁻¹ * pts K q y' = pts K m ((pts K l x)⁻¹ * pts K r x') *
      pts K q a' * (pts K p a)⁻¹ := by
  have he : pts K p ((pts K f x * a) * y⁻¹) * pts K q (y' * (pts K g x' * a')⁻¹) = 1 := by
    refine (hv.kernel _ _).mpr ⟨⟨z, hz⟩, ?_, ?_⟩
    · rw [map_mul _ _ (y⁻¹), map_inv, hy, mul_inv_rev, mul_inv_cancel_left]
    · rw [map_mul _ y', map_inv, hy', mul_inv_cancel_right]
  rw [map_mul, map_inv, ← pts_comp, ← pts_comp, hl, hr, pts_comp, pts_comp]
  apply mul_left_cancel (a := pts K p (pts K f x * a) * (pts K q (pts K g x' * a'))⁻¹)
  have haux {A : Type u} [CommGroup A] (b c d e : A) :
      b * c⁻¹ * (d⁻¹ * e) = b * d⁻¹ * (e * c⁻¹) := by ac_rfl
  rw [haux]
  rw [map_mul _ _ (y⁻¹), map_inv, map_mul _ y', map_inv] at he
  rw [he, map_mul (pts K p), map_mul (pts K q)]
  simp only [mul_inv_rev]
  conv_rhs =>
    arg 2
    rw [show (pts K p (pts K f x))⁻¹ * pts K q (pts K g x') * pts K q a' * (pts K p a)⁻¹ =
      ((pts K p (pts K f x) * pts K p a) * ((pts K q a')⁻¹ * (pts K q (pts K g x'))⁻¹))⁻¹ by
      simp only [mul_inv_rev, inv_inv]; ac_rfl]
  rw [mul_inv_cancel]

end Quotient

section Comparison

variable {G : GroupScheme (Spec (CommRingCat.of F))}
    {T S : CommGroupScheme (Spec (CommRingCat.of F))}
    {i : T.toGrp ⟶ G} {j : S.toGrp ⟶ G}
    (a₀ : AlgebraicFundamentalGroup.Choice F G)

/-- The change of conjugator transports the old twisted coordinate to
the new one up to a central factor and an ordinary cocycle. -/
theorem change_coordinate (hi : IsMaximalTorus i) (hj : IsMaximalTorus j)
    (f : (choiceWithTorus a₀ i hi).scTorus ⟶ (choiceWithTorus a₀ j hj).scTorus)
    (h b u u' : affinePoints a₀.cover (CommAlgCat.of F K)) (σ : K ≃ₐ[F] K)
    (x : affinePoints (choiceWithTorus a₀ i hi).scTorus.toGrp (CommAlgCat.of F K))
    (y a : affinePoints (choiceWithTorus a₀ j hj).scTorus.toGrp (CommAlgCat.of F K))
    (hz : u' * u⁻¹ ∈ Subgroup.center (affinePoints a₀.cover (CommAlgCat.of F K)))
    (hf : ∀ t, scTorusPoints F K (choiceWithTorus a₀ j hj) (pts K f t) =
      b * h⁻¹ * scTorusPoints F K (choiceWithTorus a₀ i hi) t * (b * h⁻¹)⁻¹)
    (hx : scTorusPoints F K (choiceWithTorus a₀ i hi) x = h * u * (σ • h)⁻¹)
    (hy : scTorusPoints F K (choiceWithTorus a₀ j hj) y = b * u' * (σ • b)⁻¹)
    (ha : scTorusPoints F K (choiceWithTorus a₀ j hj) a = b * h⁻¹ * (σ • (b * h⁻¹))⁻¹) :
    scTorusPoints F K (choiceWithTorus a₀ j hj) y =
      u' * u⁻¹ * scTorusPoints F K (choiceWithTorus a₀ j hj) (pts K f x * a) := by
  rw [hy, map_mul, hf, ha, hx, smul_mul', smul_inv']
  calc b * u' * (σ • b)⁻¹ = b * (u' * u⁻¹) * (u * (σ • b)⁻¹) := by group
    _ = _ := by rw [Subgroup.mem_center_iff.mp hz b]; group

variable [IsSepClosure F K] [IsAffineHom a₀.cover.X.hom]

/-- If two conjugators carry a geometric point to regular rational images,
their ratio conjugates the two preimage tori by an isomorphism over `F`. -/
theorem compare_tori (hi : IsMaximalTorus i) (hj : IsMaximalTorus j)
    (γG : affinePoints G (CommAlgCat.of F F))
    (t : affinePoints T.toGrp (CommAlgCat.of F F)) (s : affinePoints S.toGrp (CommAlgCat.of F F))
    (ht : CentralizerLeTorus F K (choiceWithTorus a₀ i hi) t)
    (hs : CentralizerLeTorus F K (choiceWithTorus a₀ j hj) s)
    (k : affinePoints a₀.cover (CommAlgCat.of F K))
    (he : GaloisPoint.extend F K G γG =
      torusPoints F K (choiceWithTorus a₀ i hi) (GaloisPoint.extend F K T.toGrp t))
    (hk : coverPoints F K a₀ k * GaloisPoint.extend F K G γG * (coverPoints F K a₀ k)⁻¹ =
      torusPoints F K (choiceWithTorus a₀ j hj) (GaloisPoint.extend F K S.toGrp s)) :
    ∃ f : (choiceWithTorus a₀ i hi).scTorus ≅ (choiceWithTorus a₀ j hj).scTorus,
      ∀ x, scTorusPoints F K (choiceWithTorus a₀ j hj) (pts K f.hom x) =
        k * scTorusPoints F K (choiceWithTorus a₀ i hi) x * k⁻¹ := by
  have h1 : (1 : affinePoints G (CommAlgCat.of F K)) * GaloisPoint.extend F K G γG * 1⁻¹ =
      torusPoints F K (choiceWithTorus a₀ i hi) (GaloisPoint.extend F K T.toGrp t) := by
    rwa [one_mul, inv_one, mul_one]
  apply exists_scTorusIso_of_conj a₀ i hi j hj k
  · simpa only [inv_one, mul_one] using exists_conj_eq_of_centralizer i j
      (GaloisPoint.extend F K G γG) 1 (coverPoints F K a₀ k)
      (GaloisPoint.extend F K T.toGrp t) (GaloisPoint.extend F K S.toGrp s) h1 hk ht
  · simpa only [inv_one, mul_one] using conj_inv_conjugate_mem_range i j γG 1
      (coverPoints F K a₀ k) t s h1 hk ht hs

end Comparison

section Assemble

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

/-- The fundamental group data with the maximal torus of a quasi-split choice. -/
abbrev sc (a₀ : AlgebraicFundamentalGroup.Choice F G) (c : QuasiSplitChoice F K L G H) :=
  choiceWithTorus a₀ c.inclusion c.isMaximal

/-- A comparison on one side of a relative factor. The isomorphism of tori
and the ordinary cocycle have the same specified conjugator. -/
theorem one_side (v : AbsoluteValue F ℝ)
    (hd : IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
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
      HasTorusValue F K (sc a₀ b).scTorus κ (lcClass z hz) w ∧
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
theorem independence_of_pullback [CharZero F] (v : AbsoluteValue F ℝ)
    (hd : IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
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
  obtain ⟨m, hl, hr⟩ := descend hc.quotient hb.quotient (sc a₀ c).scPreimage_isTorus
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
  have hval := Rigid.hasTorusValue_lcClass_of_eq_mul_mul_inv hc.quotient.isTorus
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
  have he := (existsUnique_hasTorusValue F K V hb.quotient.isTorus κV (lcClass t ht)).unique
    hv' hval
  rw [hQ, hQ', he]
  exact cancel_pairings _ _ _ _ _

end Assemble

end Langlands.Endoscopy.TransferFactor.Weil.Inner
