import Langlands.Endoscopy.TransferFactor.InnerForm
import Langlands.Endoscopy.TransferFactor.WeilRelativeIndependence
import Langlands.Endoscopy.TransferFactor.ChoicePointNormalization
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Absolute.ParabolicTransport
import Langlands.GroupScheme.Torus.MaximalBaseChangeForwardReduction
import Langlands.GroupScheme.Rational.TorusNormalizer
import Langlands.GroupScheme.Rational.CentralPointRoots
import Langlands.GroupScheme.Reductive.CenterBaseChangeProof
import Langlands.GroupScheme.Reductive.CentralDerivedProductProof
import Langlands.GroupScheme.Adjoint.SecondCenterReductive

/-! # Strong regularity and transport for the inner-form factor -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Weil.Inner

universe u

section Centralizer

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {G G' : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

/-- A geometric point commuting with the geometric points of a maximal torus
belongs to it. Density on the smooth torus upgrades pointwise commutation to
the functorial centralizer condition. -/
theorem mem_torusPoints_of_commute (hG : IsConnectedReductive G)
    (a : AlgebraicFundamentalGroup.Choice F G) (g : affinePoints G (CommAlgCat.of F K))
    (h : ∀ t, g * torusPoints F K a t = torusPoints F K a t * g) :
    g ∈ (torusPoints F K a).range := by
  have : IsSepClosed K := IsSepClosure.sep_closed F
  have : Smooth ((GroupScheme.baseChange (algebraBaseMap F K)).obj a.torus.toGrp).X.hom :=
    smooth_baseChange_of_isTorus a.isMaximal.1
  let i := (GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion
  have hn : (basePoints F K G).symm g ∈ centralizerPoints
      (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus) i := by
    rw [mem_centralizerPoints]
    apply Grp.hom_ext
    apply baseChange_hom_ext_of_basePoints
    intro t
    dsimp only [i]
    rw [basePoints_comp_baseChange_innerIso, basePoints_comp_baseChange]
    exact mul_inv_eq_iff_eq_mul.mpr (h _)
  have hm := centralizerPoints_le_torusCentralizer _ hn
  dsimp only [i] at hm
  rw [torusCentralizer_baseChange, maximalTorusCentralizer F G hG a.torus a.inclusion a.isMaximal,
    SubgroupFunctor.range_baseChange, SubgroupFunctor.mem_range] at hm
  obtain ⟨t, ht⟩ := hm
  refine ⟨basePoints F K a.torus.toGrp t, ?_⟩
  have he := congrArg (basePoints F K G) ht
  rw [basePoints_comp_baseChange, MulEquiv.apply_symm_apply] at he
  exact he

/-- The image of a strongly regular point under the inner twist, after
conjugating it into a maximal torus, has centralizer contained in that torus. -/
theorem centralizerLeTorus_of_inner [IsAffineHom G'.X.hom] (hG : IsConnectedReductive G)
    (a : AlgebraicFundamentalGroup.Choice F G)
    (ψ : affinePoints G' (CommAlgCat.of F K) ≃* affinePoints G (CommAlgCat.of F K))
    {γG : affinePoints G' (CommAlgCat.of F F)} (hreg : IsStronglyRegularPoint F K γG)
    (t : affinePoints a.torus.toGrp (CommAlgCat.of F F))
    (h : affinePoints a.cover (CommAlgCat.of F K))
    (hy : coverPoints F K a h * ψ (GaloisPoint.extend F K G' γG) * (coverPoints F K a h)⁻¹ =
      torusPoints F K a (GaloisPoint.extend F K a.torus.toGrp t)) :
    CentralizerLeTorus F K a t := by
  obtain ⟨S, i, _, hcent⟩ := hreg
  let e := ψ.trans (MulAut.conj (coverPoints F K a h))
  have he : e (GaloisPoint.extend F K G' γG) =
      torusPoints F K a (GaloisPoint.extend F K a.torus.toGrp t) := hy
  have hmem (x : affinePoints G (CommAlgCat.of F K))
      (hx : x * torusPoints F K a (GaloisPoint.extend F K a.torus.toGrp t) =
        torusPoints F K a (GaloisPoint.extend F K a.torus.toGrp t) * x) :
      e.symm x ∈ (affinePointsTarget S.toGrp i (CommAlgCat.of F K)).range := by
    apply (hcent _).mp
    apply e.injective
    rwa [map_mul, map_mul, MulEquiv.apply_symm_apply, he]
  intro g hg
  apply mem_torusPoints_of_commute hG a g
  intro y
  obtain ⟨x₁, hx₁⟩ := hmem g hg
  obtain ⟨x₂, hx₂⟩ := hmem (torusPoints F K a y) (by rw [← map_mul, ← map_mul, mul_comm])
  apply e.symm.injective
  rw [map_mul, map_mul, ← hx₁, ← hx₂, ← map_mul, ← map_mul, mul_comm]

end Centralizer

section Center

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {G G' : GroupScheme (Spec (CommRingCat.of F))}

/-- Centrality on geometric points can be tested after passing to the group
from the simply connected cover of its derived group. -/
theorem central_of_coverPoints (hG : IsConnectedReductive G)
    (a : AlgebraicFundamentalGroup.Choice F G) (x : affinePoints a.cover (CommAlgCat.of F K))
    (hx : ∀ y, coverPoints F K a x * y = y * coverPoints F K a x) :
    x ∈ Subgroup.center (affinePoints a.cover (CommAlgCat.of F K)) := by
  have : Smooth G.X.hom := hG.smooth
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : IsSepClosed K := IsSepClosure.sep_closed F
  have : Smooth ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := by
    change Smooth (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap F K))
    infer_instance
  have : IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := by
    change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap F K))
    infer_instance
  have hz : coverPoints F K a x ∈ (GroupScheme.center G).carrier _ := by
    let z := (basePoints F K G).symm (coverPoints F K a x)
    have hz := mem_center_of_commute_rationalPoints
      (G := (GroupScheme.baseChange (algebraBaseMap F K)).obj G) z (by
        intro y
        apply (basePoints F K G).injective
        rw [map_mul, map_mul, show basePoints F K G z = _ from MulEquiv.apply_symm_apply _ _]
        exact hx _)
    have hz' := (GroupScheme.center _).comp_mem
      (Langlands.AlgebraicGeometry.PointTopology.ringTestSelfIso K).hom hz
    rw [center_baseChange, SubgroupFunctor.mem_baseChange] at hz'
    rw [← (basePoints F K G).apply_symm_apply (coverPoints F K a x), basePoints_apply]
    exact (GroupScheme.center G).comp_mem (Lie.affineBaseTestIso F K K).inv hz'
  have hsc : x ∈ (GroupScheme.center a.cover).carrier _ := by
    apply SecondCenter.secondCenterTrivial_of_centralDerivedProduct reductiveCentralDerivedProduct
      F a.cover a.isCover.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
    intro T b y
    apply a.isCover.isSimplyConnectedCover.isCentralIsogeny.mem_center_of_comp_eq_one
    rw [← a.isCover.comp_eq_one_iff]
    have hc := hz T b (y ≫ (a.covering ≫ a.derivedInclusion).hom.hom)
    change Commute (b ≫ x ≫ _) _ at hc
    rw [← Category.assoc] at hc
    simp only [MonObj.mul_comp, GrpObj.inv_comp]
    rw [hc.eq, mul_inv_cancel_right, mul_inv_cancel]
  apply Subgroup.mem_center_iff.mpr
  intro y
  simpa only [Category.id_comp] using (hsc _ (𝟙 _) y).symm.eq

/-- Two cochains inducing the same inner twist differ pointwise by a central
element of the simply connected group. -/
theorem cochain_difference (hG : IsConnectedReductive G)
    (a : AlgebraicFundamentalGroup.Choice F G)
    {ψ : affinePoints G' (CommAlgCat.of F K) ≃* affinePoints G (CommAlgCat.of F K)}
    {u u' : (K ≃ₐ[F] K) → affinePoints a.cover (CommAlgCat.of F K)}
    (hu : IsInnerTwistCochain F K a ψ u) (hu' : IsInnerTwistCochain F K a ψ u')
    (σ : K ≃ₐ[F] K) :
    u' σ * (u σ)⁻¹ ∈ Subgroup.center (affinePoints a.cover (CommAlgCat.of F K)) := by
  apply central_of_coverPoints hG a
  intro y
  let p := coverPoints F K a (u σ)
  let q := coverPoints F K a (u' σ)
  have h : q * (p⁻¹ * y * p) * q⁻¹ = p * (p⁻¹ * y * p) * p⁻¹ :=
    (hu' σ _).symm.trans (hu σ _)
  rw [map_mul, map_inv]
  change q * p⁻¹ * y = y * (q * p⁻¹)
  calc q * p⁻¹ * y = q * (p⁻¹ * y * p) * q⁻¹ * (q * p⁻¹) := by group
    _ = _ := by rw [h]; group

end Center

section Transport

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {G : GroupScheme (Spec (CommRingCat.of F))}

/-- The ordinary invariant with the prescribed conjugator `k` can be evaluated
using the character of the simply connected torus supplied by a choice. -/
theorem invariant_of_conjugator (a : AlgebraicFundamentalGroup.Choice F G)
    [IsAffineHom a.cover.X.hom] [LocallyOfFiniteType a.cover.X.hom]
    (γG : affinePoints G (CommAlgCat.of F F))
    (t : affinePoints a.torus.toGrp (CommAlgCat.of F F))
    (hcent : CentralizerLeTorus F K a t)
    (k : affinePoints a.cover (CommAlgCat.of F K))
    (hk : coverPoints F K a k * GaloisPoint.extend F K G γG * (coverPoints F K a k)⁻¹ =
      torusPoints F K a (GaloisPoint.extend F K a.torus.toGrp t)) :
    ∃ (z : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints a.scTorus.toGrp (CommAlgCat.of F K)))
      (_ : IsLocallyConstant z.val), ∀ σ, scTorusPoints F K a (z.val σ) = k * (σ • k)⁻¹ := by
  have hex : ∀ σ : K ≃ₐ[F] K, ∃ s, scTorusPoints F K a s = k * (σ • k)⁻¹ := by
    intro σ
    have hcov : coverPoints F K a (σ • k) = σ • coverPoints F K a k := by
      change (_ ≫ k) ≫ _ = _ ≫ k ≫ _
      rw [Category.assoc]
    have hγ : σ • GaloisPoint.extend F K G γG = GaloisPoint.extend F K G γG :=
      GaloisPoint.conjugate_extend F K G σ γG
    have ht : σ • torusPoints F K a (GaloisPoint.extend F K a.torus.toGrp t) =
        torusPoints F K a (GaloisPoint.extend F K a.torus.toGrp t) := by
      have hsmul (y : affinePoints a.torus.toGrp (CommAlgCat.of F K)) :
          σ • torusPoints F K a y = torusPoints F K a (σ • y) := by
        change _ ≫ y ≫ _ = (_ ≫ y) ≫ _
        rw [Category.assoc]
      rw [hsmul, show σ • GaloisPoint.extend F K a.torus.toGrp t =
        GaloisPoint.extend F K a.torus.toGrp t from GaloisPoint.conjugate_extend F K _ σ t]
    refine exists_scTorusPoints_eq_mul_inv a γG t hcent ?_ hk
    rw [hcov, ← hγ, ← smul_inv', ← smul_mul', ← smul_mul', hk, ht]
  choose x hx using hex
  let z : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints a.scTorus.toGrp (CommAlgCat.of F K)) :=
    ⟨x, fun σ τ => by
      apply scTorusPoints_injective F K a
      rw [map_mul, scTorusPoints_smul, hx, hx, hx, smul_mul', smul_inv', mul_smul]
      group⟩
  refine ⟨z, ?_, hx⟩
  refine IsLocallyConstant.desc _ (scTorusPoints F K a) ?_ (scTorusPoints_injective F K a)
  have he : scTorusPoints F K a ∘ z.val =
      (fun y => k * y⁻¹) ∘ (fun σ : K ≃ₐ[F] K => σ • k) := funext hx
  rw [he]
  exact (LocalDuality.InnerFormGalois.isLocallyConstant_smul k).comp _

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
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
    (hd : IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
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
      HasTorusValue F K (choiceWithTorus a₀ b.inclusion b.isMaximal).scTorus κ (lcClass z hz) w ∧
      deltaQuasiSplitPart D q a₀ dsc pair s₀ sH v b =
        deltaQuasiSplitPart D q a₀ dsc pair s₀ sH v c * (w : ℂ) := by
  let a := choiceWithTorus a₀ b.inclusion b.isMaximal
  obtain ⟨z, hz, hx⟩ := invariant_of_conjugator a c.imageInG b.image hs k hk
  obtain ⟨-, -, κ, -, hκ, -⟩ := hb.deltaIIIOne
  obtain ⟨w, hw, -⟩ := existsUnique_hasTorusValue F K a.scTorus a.scPreimage_isTorus κ (lcClass z hz)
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

end Langlands.Endoscopy.TransferFactor.Weil.Inner
