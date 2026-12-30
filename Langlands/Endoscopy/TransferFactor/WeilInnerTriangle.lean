import Langlands.Endoscopy.TransferFactor.WeilInnerCommon

/-! # Telescoping dual elements in the three relative quotients -/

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

namespace Triangle

/-- In pinned coordinates the cocharacter is `y + n d`. Record the value
of the chosen dual element on the divided displacement `d`. -/
private def Coord (a₀ : AlgebraicFundamentalGroup.Choice F G)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
    (c : QuasiSplitChoice F K L G H) (e : dG.toSplitPinning.torus ≅ (B).obj c.torus)
    (ν : (sc a₀ c).scLattice K) (y : cocharacterLattice dH.toSplitPinning.torus)
    (n : ℕ+) (v : ℂˣ) : Prop :=
  ∃ d, (sc a₀ c).corootMap K ν = ℓ (y + (n : ℤ) • d) ≫ e.hom ∧
    c.sT (ofAdd (ℓ d ≫ e.hom)) = v

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [TopologicalSpace W]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [IsAffineHom a₀.cover.X.hom]
  [LocallyOfFiniteType a₀.cover.X.hom] in
private theorem unique {e : dG.toSplitPinning.torus ≅ (B).obj c.torus}
    {ν : (sc a₀ c).scLattice K} {y : cocharacterLattice dH.toSplitPinning.torus}
    {n : ℕ+} {v w : ℂˣ}
    (hv : Coord a₀ ℓ c e ν y n v) (hw : Coord a₀ ℓ c e ν y n w) : v = w := by
  obtain ⟨d, h, rfl⟩ := hv
  obtain ⟨d', h', rfl⟩ := hw
  have he := h.symm.trans h'
  simp only [map_add, map_zsmul, Preadditive.add_comp, Preadditive.zsmul_comp,
    add_right_inj] at he
  have hn : (n : ℤ) ≠ 0 := by exact_mod_cast n.ne_zero
  exact congrArg (fun m => c.sT (ofAdd m))
    (ylat_smul_injective (K := K) c.isMaximal.1 hn he)

private theorem same_value
    {hH hH' : affinePoints H (CommAlgCat.of F K)}
    {eH : dH.toSplitPinning.torus ≅ (B).obj c.torusH}
    {eH' : dH.toSplitPinning.torus ≅ (B).obj c'.torusH}
    {e : dG.toSplitPinning.torus ≅ (B).obj c.torus}
    {e' : dG.toSplitPinning.torus ≅ (B).obj c'.torus}
    (hd : IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH c.imageInG c)
    (hc' : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH' c'.imageInG c')
    (heH : IsConjugatingIso dH c.inclusionH hH eH)
    (heH' : IsConjugatingIso dH c'.inclusionH hH' eH')
    (hℓ : ∀ y : cocharacterLattice dH.toSplitPinning.torus,
      y ≫ eH.hom ≫ (B).map c.embedding = ℓ y ≫ e.hom)
    (hℓ' : ∀ y : cocharacterLattice dH.toSplitPinning.torus,
      y ≫ eH'.hom ≫ (B).map c'.embedding = ℓ y ≫ e'.hom)
    (d : cocharacterLattice dH.toSplitPinning.torus) :
    c.sT (ofAdd (ℓ d ≫ e.hom)) = c'.sT (ofAdd (ℓ d ≫ e'.hom)) := by
  obtain ⟨_, -, -, -, -, -, hL⟩ := hd.dualH
  have hcomp := hL.1.injective ((dualTorus_transport_eq_of_isConjugatingIso hd hc heH).trans
    (dualTorus_transport_eq_of_isConjugatingIso hd hc' heH').symm)
  rw [← hℓ, ← hℓ']
  exact DFunLike.congr_fun hcomp (ofAdd d)

private theorem move
    {hH hHb : affinePoints H (CommAlgCat.of F K)}
    {eH : dH.toSplitPinning.torus ≅ (B).obj c.torusH}
    {eHb : dH.toSplitPinning.torus ≅ (B).obj b.torusH}
    {e : dG.toSplitPinning.torus ≅ (B).obj c.torus}
    {eb : dG.toSplitPinning.torus ≅ (B).obj b.torus}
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
      k * scTorusPoints F K (sc a₀ c) t * k⁻¹)
    (heH : IsConjugatingIso dH c.inclusionH hH eH)
    (heHb : IsConjugatingIso dH b.inclusionH hHb eHb)
    (hℓ : ∀ y : cocharacterLattice dH.toSplitPinning.torus,
      y ≫ eH.hom ≫ (B).map c.embedding = ℓ y ≫ e.hom)
    (hℓb : ∀ y : cocharacterLattice dH.toSplitPinning.torus,
      y ≫ eHb.hom ≫ (B).map b.embedding = ℓ y ≫ eb.hom)
    {ν : (sc a₀ c).scLattice K} {y : cocharacterLattice dH.toSplitPinning.torus}
    {n : ℕ+} {v : ℂˣ}
    (hdvd : ∀ j, (n : ℤ) ∣ dH.toSplitPinning.rootDatum.toLinearMap
      (dH.toSplitPinning.rootDatum.root j) y)
    (hv : Coord a₀ ℓ c e ν y n v) : Coord a₀ ℓ b eb (latticeMap f.hom ν) y n v := by
  obtain ⟨d, h, rfl⟩ := hv
  obtain ⟨a, t, ha, ht', hf'⟩ := compare_admissible hd hc hb ht hs k hk f hf
  obtain ⟨d', hd', he⟩ := transport_coordinate heH heHb hℓ hℓb f a t ha ht' hf' ν _ h (n : ℤ)
    (by
      intro j
      rw [map_add, map_zsmul, zsmul_eq_mul]
      exact dvd_add (hdvd j) (dvd_mul_right _ _))
  refine ⟨d + d', ?_, ?_⟩
  · rwa [smul_add, ← add_assoc]
  · rw [map_add, Preadditive.add_comp, ofAdd_add, map_mul, pinned_trivial hd hb heHb hℓb d' hd',
      mul_one]
    exact (same_value hd hc hb heH heHb hℓ hℓb d).symm

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [TopologicalSpace W]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [IsAffineHom a₀.cover.X.hom]
  [LocallyOfFiniteType a₀.cover.X.hom] in
private theorem refl_lift [CharZero F]
    {l : (sc a₀ c).scTorus ⟶ U} {r : (sc a₀ c').scTorus ⟶ U}
    (hq : IsInvariantQuotient F K (sc a₀ c).scInclusion (sc a₀ c').scInclusion l r)
    (φ : (sc a₀ c).scLattice K →+ (sc a₀ c').scLattice K)
    (x : affinePoints a₀.cover (CommAlgCat.of F K))
    (hx : ∀ ν (z : Kˣ), scTorusPoints F K (sc a₀ c') (cocharacterEval (φ ν) z) =
      x * scTorusPoints F K (sc a₀ c) (cocharacterEval ν z) * x⁻¹)
    {ν : (sc a₀ c).scLattice K} {ν' : (sc a₀ c').scLattice K}
    {n : ℕ+} {m : Ylat F K U}
    (hm : (n : ℤ) • m = latticeMap r ν' - latticeMap l ν) :
    (∀ ζ : Kˣ, ζ ^ (n : ℕ) = 1 → scTorusPoints F K (sc a₀ c) (cocharacterEval ν ζ) ∈
      Subgroup.center (affinePoints a₀.cover (CommAlgCat.of F K))) ∧
    ∃ δ : (sc a₀ c').scLattice K, ν' - φ ν = (n : ℤ) • δ := by
  obtain ⟨hz, δ, hδ⟩ := divisible_lift (c := c) (c' := c') (b := c) (b' := c') hq 1 1
    (Iso.refl _) (Iso.refl _)
    (by intro t; rw [Iso.refl_hom, show pts K (𝟙 _) t = t by
          change t ≫ 𝟙 _ = _; rw [Category.comp_id], one_mul, inv_one, mul_one])
    (by intro t; rw [Iso.refl_hom, show pts K (𝟙 _) t = t by
          change t ≫ 𝟙 _ = _; rw [Category.comp_id], one_mul, inv_one, mul_one])
    φ x hx m ν ν' n hm
  refine ⟨hz, δ, ?_⟩
  simpa only [Iso.refl_hom, latticeMap_apply, CategoryTheory.Functor.map_id, Category.comp_id]
    using hδ

private theorem step [CharZero F]
    {hH hH' : affinePoints H (CommAlgCat.of F K)}
    {eH : dH.toSplitPinning.torus ≅ (B).obj c.torusH}
    {eH' : dH.toSplitPinning.torus ≅ (B).obj c'.torusH}
    {e : dG.toSplitPinning.torus ≅ (B).obj c.torus}
    {e' : dG.toSplitPinning.torus ≅ (B).obj c'.torus}
    {l : (sc a₀ c).scTorus ⟶ U} {r : (sc a₀ c').scTorus ⟶ U}
    {κ : fixedDual (torusAction F K U)}
    (hd : IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH c.imageInG c)
    (hc' : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH' c'.imageInG c')
    (hq : IsInvariantQuotient F K (sc a₀ c).scInclusion (sc a₀ c').scInclusion l r)
    (heH : IsConjugatingIso dH c.inclusionH hH eH)
    (heH' : IsConjugatingIso dH c'.inclusionH hH' eH')
    (hℓ : ∀ y : cocharacterLattice dH.toSplitPinning.torus,
      y ≫ eH.hom ≫ (B).map c.embedding = ℓ y ≫ e.hom)
    (hℓ' : ∀ y : cocharacterLattice dH.toSplitPinning.torus,
      y ≫ eH'.hom ≫ (B).map c'.embedding = ℓ y ≫ e'.hom)
    (φ : (sc a₀ c).scLattice K →+ (sc a₀ c').scLattice K)
    (hφ : ∀ ν, (sc a₀ c').corootMap K (φ ν) = (sc a₀ c).corootMap K ν ≫ e.inv ≫ e'.hom)
    (x : affinePoints a₀.cover (CommAlgCat.of F K))
    (hx : ∀ ν (z : Kˣ), scTorusPoints F K (sc a₀ c') (cocharacterEval (φ ν) z) =
      x * scTorusPoints F K (sc a₀ c) (cocharacterEval ν z) * x⁻¹)
    (hr : ∀ ν', κ.val (ofAdd (latticeMap r ν')) = c'.sT (ofAdd ((sc a₀ c').corootMap K ν')))
    (hsat : ∀ (m : Ylat F K U) (ν : (sc a₀ c).scLattice K) (n : ℤ), n ≠ 0 →
      n • m = latticeMap r (φ ν) - latticeMap l ν → κ.val (ofAdd m) = 1)
    {ν : (sc a₀ c).scLattice K} {ν' : (sc a₀ c').scLattice K}
    {y : cocharacterLattice dH.toSplitPinning.torus} {n : ℕ+} {v : ℂˣ} {m : Ylat F K U}
    (hm : (n : ℤ) • m = latticeMap r ν' - latticeMap l ν)
    (hv : Coord a₀ ℓ c e ν y n v) :
    Coord a₀ ℓ c' e' ν' y n (v * κ.val (ofAdd m)) := by
  obtain ⟨d, h, rfl⟩ := hv
  obtain ⟨-, δ, hδ⟩ := refl_lift (c := c) (c' := c') hq φ x hx hm
  have hn : (n : ℤ) ≠ 0 := by exact_mod_cast n.ne_zero
  have he : κ.val (ofAdd m) = κ.val (ofAdd (latticeMap r δ)) := by
    have hs := hsat (m - latticeMap r δ) ν _ hn (by
      rw [smul_sub, hm, ← map_zsmul, ← hδ, map_sub]
      abel)
    rw [sub_eq_add_neg, ofAdd_add, ofAdd_neg, map_mul, map_inv, mul_inv_eq_one] at hs
    exact hs
  obtain ⟨d', hd'⟩ := surjective_pinned hd ((sc a₀ c').corootMap K δ ≫ e'.inv)
  have hdδ : (sc a₀ c').corootMap K δ = ℓ d' ≫ e'.hom := by
    rw [hd', Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine ⟨d + d', ?_, ?_⟩
  · rw [show ν' = (n : ℤ) • δ + φ ν from sub_eq_iff_eq_add.mp hδ, map_add, map_zsmul,
      hdδ, hφ, h, Category.assoc, Iso.hom_inv_id_assoc, smul_add, ← add_assoc,
      add_comm]
    simp only [map_add, map_zsmul, Preadditive.add_comp, Preadditive.zsmul_comp]
  · rw [map_add, Preadditive.add_comp, ofAdd_add, map_mul, he, hr, hdδ,
      same_value hd hc hc' heH heH' hℓ hℓ' d]

omit [IsAffineHom G'.X.hom] in
/-- After passing to common coordinates at the three points, evaluation
on any three compatible cocharacters satisfies the product law. -/
theorem dual [CharZero F]
    {H₁ H₂ H₃ : affinePoints H (CommAlgCat.of F F)}
    {G₁ G₂ G₃ : affinePoints G' (CommAlgCat.of F F)}
    {c₁ c₂ c₃ b₁ b₂ b₃ : QuasiSplitChoice F K L G H}
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {l : (sc a₀ c₁).scTorus ⟶ T} {r : (sc a₀ c₂).scTorus ⟶ T}
    {p : (sc a₀ b₂).scTorus ⟶ U} {p' : (sc a₀ c₃).scTorus ⟶ U}
    {s : (sc a₀ b₁).scTorus ⟶ V} {s' : (sc a₀ b₃).scTorus ⟶ V}
    {κ : fixedDual (torusAction F K T)} {κ' : fixedDual (torusAction F K U)}
    {ρ : fixedDual (torusAction F K V)}
    (hd : IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    (h₁₂ : IsInnerFormChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH ψ u H₁ H₂ G₁ G₂ c₁ c₂ l r)
    (h₂₃ : IsInnerFormChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH ψ u H₂ H₃ G₂ G₃ b₂ c₃ p p')
    (h₁₃ : IsInnerFormChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH ψ u H₁ H₃ G₁ G₃ b₁ b₃ s s')
    (k₁ : affinePoints a₀.cover (CommAlgCat.of F K))
    (f₁ : (sc a₀ c₁).scTorus ≅ (sc a₀ b₁).scTorus)
    (ht₁ : CentralizerLeTorus F K (sc a₀ c₁) c₁.image)
    (hs₁ : CentralizerLeTorus F K (sc a₀ b₁) b₁.image)
    (hk₁ : coverPoints F K a₀ k₁ * GaloisPoint.extend F K G c₁.imageInG * (coverPoints F K a₀ k₁)⁻¹ =
      GaloisPoint.extend F K G b₁.imageInG)
    (hf₁ : ∀ t, scTorusPoints F K (sc a₀ b₁) (pts K f₁.hom t) =
      k₁ * scTorusPoints F K (sc a₀ c₁) t * k₁⁻¹)
    (k₂ : affinePoints a₀.cover (CommAlgCat.of F K))
    (f₂ : (sc a₀ c₂).scTorus ≅ (sc a₀ b₂).scTorus)
    (ht₂ : CentralizerLeTorus F K (sc a₀ c₂) c₂.image)
    (hs₂ : CentralizerLeTorus F K (sc a₀ b₂) b₂.image)
    (hk₂ : coverPoints F K a₀ k₂ * GaloisPoint.extend F K G c₂.imageInG * (coverPoints F K a₀ k₂)⁻¹ =
      GaloisPoint.extend F K G b₂.imageInG)
    (hf₂ : ∀ t, scTorusPoints F K (sc a₀ b₂) (pts K f₂.hom t) =
      k₂ * scTorusPoints F K (sc a₀ c₂) t * k₂⁻¹)
    (k₃ : affinePoints a₀.cover (CommAlgCat.of F K))
    (f₃ : (sc a₀ c₃).scTorus ≅ (sc a₀ b₃).scTorus)
    (ht₃ : CentralizerLeTorus F K (sc a₀ c₃) c₃.image)
    (hs₃ : CentralizerLeTorus F K (sc a₀ b₃) b₃.image)
    (hk₃ : coverPoints F K a₀ k₃ * GaloisPoint.extend F K G c₃.imageInG * (coverPoints F K a₀ k₃)⁻¹ =
      GaloisPoint.extend F K G b₃.imageInG)
    (hf₃ : ∀ t, scTorusPoints F K (sc a₀ b₃) (pts K f₃.hom t) =
      k₃ * scTorusPoints F K (sc a₀ c₃) t * k₃⁻¹)
    (hκ₁₂ : IsSUElement a₀ dG dH ℓ c₁.inclusion c₁.isMaximal c₂.inclusion c₂.isMaximal
      c₁.inclusionH c₂.inclusionH c₁.embedding c₂.embedding l r c₁.sT c₂.sT κ.val)
    (hκ₂₃ : IsSUElement a₀ dG dH ℓ b₂.inclusion b₂.isMaximal c₃.inclusion c₃.isMaximal
      b₂.inclusionH c₃.inclusionH b₂.embedding c₃.embedding p p' b₂.sT c₃.sT κ'.val)
    (hκ₁₃ : IsSUElement a₀ dG dH ℓ b₁.inclusion b₁.isMaximal b₃.inclusion b₃.isMaximal
      b₁.inclusionH b₃.inclusionH b₁.embedding b₃.embedding s s' b₁.sT b₃.sT ρ.val)
    (n : ℕ+) (ν₁ : Ylat F K (sc a₀ c₁).scTorus) (ν₂ : Ylat F K (sc a₀ c₂).scTorus)
    (ν₃ : Ylat F K (sc a₀ c₃).scTorus) (m : Ylat F K T) (m' : Ylat F K U) (m'' : Ylat F K V)
    (hm : (n : ℤ) • m = latticeMap r ν₂ - latticeMap l ν₁)
    (hm' : (n : ℤ) • m' = latticeMap p' ν₃ - latticeMap (f₂.hom ≫ p) ν₂)
    (hm'' : (n : ℤ) • m'' = latticeMap (f₃.hom ≫ s') ν₃ - latticeMap (f₁.hom ≫ s) ν₁) :
    κ.val (ofAdd m) * κ'.val (ofAdd m') = ρ.val (ofAdd m'') := by
  obtain ⟨_, _, e₁, e₂, _, _, _, _, φ₁₂, he₁, he₂, hH₁, hH₂, hℓ₁, hℓ₂,
    hφ₁₂, -, hr₁₂, hsat₁₂⟩ := hκ₁₂
  obtain ⟨x₁₂, hx₁₂⟩ := exists_scTorusPoints_cocharacterEval_conj a₀ dG c₁.inclusion c₁.isMaximal
    c₂.inclusion c₂.isMaximal he₁ he₂ φ₁₂ hφ₁₂
  obtain ⟨_, _, e₂b, e₃, _, _, _, _, φ₂₃, he₂b, he₃, hH₂b, hH₃, hℓ₂b, hℓ₃,
    hφ₂₃, -, hr₂₃, hsat₂₃⟩ := hκ₂₃
  obtain ⟨x₂₃, hx₂₃⟩ := exists_scTorusPoints_cocharacterEval_conj a₀ dG b₂.inclusion b₂.isMaximal
    c₃.inclusion c₃.isMaximal he₂b he₃ φ₂₃ hφ₂₃
  obtain ⟨_, _, e₁b, e₃b, _, _, _, _, φ₁₃, he₁b, he₃b, hH₁b, hH₃b, hℓ₁b, hℓ₃b,
    hφ₁₃, -, hr₁₃, hsat₁₃⟩ := hκ₁₃
  obtain ⟨x₁₃, hx₁₃⟩ := exists_scTorusPoints_cocharacterEval_conj a₀ dG b₁.inclusion b₁.isMaximal
    b₃.inclusion b₃.isMaximal he₁b he₃b φ₁₃ hφ₁₃
  obtain ⟨y, hy⟩ := surjective_pinned hd ((sc a₀ c₁).corootMap K ν₁ ≫ e₁.inv)
  have hy₁ : (sc a₀ c₁).corootMap K ν₁ = ℓ y ≫ e₁.hom := by
    rw [hy, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hz := (refl_lift (c := c₁) (c' := c₂) h₁₂.quotient φ₁₂ x₁₂ hx₁₂ hm).1
  have hdvd := dvd_of_central hd h₁₂.choice hH₁ hℓ₁ ν₁ y hy₁ n hz
  have v₁ : Coord a₀ ℓ c₁ e₁ ν₁ y n 1 := ⟨0, by simpa using hy₁, by simp⟩
  have v₂ := step hd h₁₂.choice h₁₂.choice' h₁₂.quotient hH₁ hH₂ hℓ₁ hℓ₂
    φ₁₂ hφ₁₂ x₁₂ hx₁₂ hr₁₂ hsat₁₂ hm v₁
  have v₂b := move hd h₁₂.choice' h₂₃.choice ht₂ hs₂ k₂ hk₂ f₂ hf₂ hH₂ hH₂b hℓ₂ hℓ₂b hdvd v₂
  have hm₂₃ : (n : ℤ) • m' = latticeMap p' ν₃ - latticeMap p (latticeMap f₂.hom ν₂) := by
    simpa only [latticeMap_apply, CategoryTheory.Functor.map_comp, Category.assoc] using hm'
  have v₃ := step hd h₂₃.choice h₂₃.choice' h₂₃.quotient hH₂b hH₃ hℓ₂b hℓ₃
    φ₂₃ hφ₂₃ x₂₃ hx₂₃ hr₂₃ hsat₂₃ hm₂₃ v₂b
  have v₃b := move hd h₂₃.choice' h₁₃.choice' ht₃ hs₃ k₃ hk₃ f₃ hf₃ hH₃ hH₃b hℓ₃ hℓ₃b hdvd v₃
  have v₁b := move hd h₁₂.choice h₁₃.choice ht₁ hs₁ k₁ hk₁ f₁ hf₁ hH₁ hH₁b hℓ₁ hℓ₁b hdvd v₁
  have hm₁₃ : (n : ℤ) • m'' =
      latticeMap s' (latticeMap f₃.hom ν₃) - latticeMap s (latticeMap f₁.hom ν₁) := by
    simpa only [latticeMap_apply, CategoryTheory.Functor.map_comp, Category.assoc] using hm''
  have v₁₃ := step hd h₁₃.choice h₁₃.choice' h₁₃.quotient hH₁b hH₃b hℓ₁b hℓ₃b
    φ₁₃ hφ₁₃ x₁₃ hx₁₃ hr₁₃ hsat₁₃ hm₁₃ v₁b
  simpa only [one_mul] using unique v₃b v₁₃

end Triangle

end Langlands.Endoscopy.TransferFactor.Weil.Inner
