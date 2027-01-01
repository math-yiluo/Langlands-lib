import Langlands.Endoscopy.TransferFactor.RationalSplittingChange
import Langlands.Endoscopy.TransferFactor.DeltaIDeltaIIIOneTransportProof
import Langlands.Endoscopy.LocalDuality.InnerFormH1FiniteGalois
import Langlands.GroupScheme.AlgebraicFundamentalGroupStructureProof

/-! # Change of the splitting cocycle under rational conjugation -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.RationalChange
universe u
variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {C : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom C.X.hom]
  [LocallyOfFiniteType C.X.hom]

/-- With the same conjugator for all tori, multiplication by a lift of its
central defect transports splitting cocycles as in Langlands–Shelstad (2.3.1). -/
theorem change {d d' : GaloisPinningData F K C} (hc : IsSplittingConjugation d d') :
    ∃ g : affinePoints C (CommAlgCat.of F K),
      (∀ σ : K ≃ₐ[F] K, g * (σ • g)⁻¹ ∈ Subgroup.center (affinePoints C (CommAlgCat.of F K))) ∧
      ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ C)
        (a : splitCharacters F K T → Kˣ)
        (z y : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints T.toGrp (CommAlgCat.of F K))),
        IsSplittingCocycle d i a z →
        (∀ σ, affinePointsTarget T.toGrp i (CommAlgCat.of F K) (y.val σ) = g * (σ • g)⁻¹) →
        IsSplittingCocycle d' i a (mulCocycle z y) := by
  obtain ⟨_, _, g, e, j, hcen, hg, hpos, hroot, hcoroot, htits⟩ := hc
  refine ⟨g, hcen, ?_⟩
  rintro T i a z y ⟨h, b, hb, hz⟩ hy
  have hb' : IsConjugatingIso d' i (h * g) (e ≪≫ b) := by
    intro t
    have ha := hb (t ≫ (CommGroupScheme.groupHom e.hom).hom.hom)
    rw [Category.assoc] at ha
    have he : CommGroupScheme.groupHom (e ≪≫ b).hom =
        CommGroupScheme.groupHom e.hom ≫ CommGroupScheme.groupHom b.hom := rfl
    rw [he, Category.assoc, Grp.comp_hom_hom, ha, Category.assoc, hg]
    group
  refine ⟨h * g, e ≪≫ b, hb', fun σ => ?_⟩
  have hr (x) : transportedRoot d' (e ≪≫ b) x = transportedRoot d b (j x) := by
    rw [transportedRoot, transportedRoot, Iso.trans_inv, Category.assoc, hroot]
  have hpart : splittingTorusPart d' a (e ≪≫ b) σ = splittingTorusPart d a b σ := by
    unfold splittingTorusPart
    rw [← finprod_comp_equiv j]
    refine finprod_congr fun x => ?_
    rw [Iso.trans_hom, ← Category.assoc, hcoroot, hr]
    refine finprod_congr_Prop ?_ ?_
    · apply propext
      rw [hpos, j.surjective.forall]
      simp only [hr, hpos]
    · intros; rfl
  obtain ⟨w, n, t, hn, hh, hzσ⟩ := hz σ
  obtain ⟨w', n', hn', heqn⟩ := htits _ _ hn
  have hcom := Subgroup.mem_center_iff.mp (hcen σ)
  let t₀ := t ≫ (CommGroupScheme.groupHom e.inv).hom.hom
  have ht₀ : basePoints F K C (t₀ ≫ d'.toSplitPinning.inclusion.hom.hom) =
      g⁻¹ * basePoints F K C (t ≫ d.toSplitPinning.inclusion.hom.hom) * g := by
    have h₀ : t₀ ≫ (CommGroupScheme.groupHom e.hom).hom.hom = t := by
      dsimp only [t₀]
      rw [Category.assoc, ← Grp.comp_hom_hom]
      change _ ≫ (CommGroupScheme.groupHom (e.inv ≫ e.hom)).hom.hom = _
      rw [Iso.inv_hom_id]
      exact (congrArg (t ≫ ·) (Grp.id_hom_hom _)).trans (Category.comp_id _)
    have h₁ := hg t₀
    rw [← Category.assoc, h₀] at h₁
    rw [h₁]
    group
  let b' := e ≪≫ b
  let tr := (basePoints F K T.toGrp).symm (y.val σ) ≫ (CommGroupScheme.groupHom b'.inv).hom.hom
  have htr : basePoints F K C (tr ≫ d'.toSplitPinning.inclusion.hom.hom) = g * (σ • g)⁻¹ := by
    have h₀ : tr ≫ (CommGroupScheme.groupHom b'.hom).hom.hom =
        (basePoints F K T.toGrp).symm (y.val σ) := by
      dsimp only [tr]
      rw [Category.assoc, ← Grp.comp_hom_hom]
      change _ ≫ (CommGroupScheme.groupHom (b'.inv ≫ b'.hom)).hom.hom = _
      rw [Iso.inv_hom_id]
      exact (congrArg ((basePoints F K T.toGrp).symm (y.val σ) ≫ ·)
        (Grp.id_hom_hom _)).trans (Category.comp_id _)
    have h₁ := hb' tr
    rw [basePoints_groupHom_comp, h₀, MulEquiv.apply_symm_apply, hy] at h₁
    have h₂ := hcom (h * g)
    apply mul_left_cancel (a := h * g)
    rw [h₂, h₁]
    group
  refine ⟨w', n', t₀ * tr⁻¹, hn', ?_, ?_⟩
  · have hgc : g * (g * (σ • g)⁻¹)⁻¹ = σ • g := by
      symm
      apply eq_mul_inv_iff_mul_eq.mpr
      rw [hcom]
      group
    rw [MonObj.mul_comp, GrpObj.inv_comp, map_mul, map_inv, ht₀, htr, heqn,
      mul_inv_rev, smul_mul', mul_assoc _ g (g * (σ • g)⁻¹)⁻¹, hgc]
    rw [mul_assoc g⁻¹ h⁻¹, ← mul_assoc h⁻¹, hh]
    group
  · change affinePointsTarget T.toGrp i (CommAlgCat.of F K) (z.val σ * y.val σ) = _
    rw [map_mul, hzσ, hy, hpart, heqn, smul_mul', mul_assoc _ (σ • h)⁻¹, hcom]
    group

omit [IsAffineHom C.X.hom] [LocallyOfFiniteType C.X.hom] in
/-- The two images of a common central defect agree on the quotient torus. -/
theorem images_eq {T T' U : CommGroupScheme (Spec (CommRingCat.of F))}
    {i : T.toGrp ⟶ C} {j : T'.toGrp ⟶ C} {l : T ⟶ U} {m : T' ⟶ U}
    (hq : IsInvariantQuotient F K i j l m) {k : affinePoints C (CommAlgCat.of F K)}
    (hk : ∀ σ : K ≃ₐ[F] K, k * (σ • k)⁻¹ ∈ Subgroup.center (affinePoints C (CommAlgCat.of F K)))
    {y : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints T.toGrp (CommAlgCat.of F K))}
    {y' : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints T'.toGrp (CommAlgCat.of F K))}
    (hy : IsLocallyConstant y.val) (hy' : IsLocallyConstant y'.val)
    (hx : ∀ σ, affinePointsTarget _ i (CommAlgCat.of F K) (y.val σ) = k * (σ • k)⁻¹)
    (hx' : ∀ σ, affinePointsTarget _ j (CommAlgCat.of F K) (y'.val σ) = k * (σ • k)⁻¹) :
    torusH1Map F K l (lcClass y hy) = torusH1Map F K m (lcClass y' hy') := by
  apply Subtype.ext
  apply Quotient.sound
  refine ⟨1, fun σ => ?_⟩
  change affinePointsTarget _ (CommGroupScheme.groupHom m) (CommAlgCat.of F K) (y'.val σ) =
    (1 : affinePoints U.toGrp (CommAlgCat.of F K))⁻¹ *
      affinePointsTarget _ (CommGroupScheme.groupHom l) (CommAlgCat.of F K) (y.val σ) * σ • 1
  rw [inv_one, one_mul, smul_one, mul_one]
  symm
  apply inv_mul_eq_one.mp
  rw [← map_inv]
  refine (hq.kernel _ _).mpr ⟨⟨_, hk σ⟩, ?_, hx' σ⟩
  rw [map_inv, hx]

variable [IsSepClosure F K] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- The central defect lifts to a locally constant cocycle in the maximal
preimage torus of the simply connected cover. -/
theorem defect (a : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a.cover.X.hom]
    [LocallyOfFiniteType a.cover.X.hom] (k : affinePoints a.cover (CommAlgCat.of F K))
    (hk : ∀ σ : K ≃ₐ[F] K, k * (σ • k)⁻¹ ∈ Subgroup.center (affinePoints a.cover (CommAlgCat.of F K))) :
    ∃ z : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints a.scTorus.toGrp (CommAlgCat.of F K)),
      IsLocallyConstant z.val ∧ ∀ σ, scTorusPoints F K a (z.val σ) = k * (σ • k)⁻¹ := by
  have hG := a.isCover.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
  have hex : ∀ σ : K ≃ₐ[F] K, ∃ x, scTorusPoints F K a x = k * (σ • k)⁻¹ := by
    intro σ
    let g := k * (σ • k)⁻¹
    have h : ∀ t, g * scTorusPoints F K a t = scTorusPoints F K a t * g :=
      fun t => (Subgroup.mem_center_iff.mp (hk σ) _).symm
    have : IsSepClosed K := IsSepClosure.sep_closed F
    have : Smooth ((GroupScheme.baseChange (algebraBaseMap F K)).obj a.scTorus.toGrp).X.hom :=
      smooth_baseChange_of_isTorus a.scInclusion_isMaximalTorus.1
    let i := (GroupScheme.baseChange (algebraBaseMap F K)).map a.scInclusion
    have hn : (basePoints F K a.cover).symm g ∈ centralizerPoints
        (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.scTorus) i := by
      rw [mem_centralizerPoints]
      apply Grp.hom_ext
      apply baseChange_hom_ext_of_basePoints
      intro t
      dsimp only [i]
      rw [basePoints_comp_baseChange_innerIso, basePoints_comp_baseChange]
      exact mul_inv_eq_iff_eq_mul.mpr (h _)
    have hm := centralizerPoints_le_torusCentralizer _ hn
    dsimp only [i] at hm
    rw [torusCentralizer_baseChange,
      maximalTorusCentralizer F a.cover hG a.scTorus a.scInclusion a.scInclusion_isMaximalTorus,
      SubgroupFunctor.range_baseChange, SubgroupFunctor.mem_range] at hm
    obtain ⟨t, ht⟩ := hm
    refine ⟨basePoints F K a.scTorus.toGrp t, ?_⟩
    have he := congrArg (basePoints F K a.cover) ht
    rw [basePoints_comp_baseChange, MulEquiv.apply_symm_apply] at he
    exact he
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

end Langlands.Endoscopy.TransferFactor.RationalChange
