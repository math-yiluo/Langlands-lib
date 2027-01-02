import Langlands.Endoscopy.MW.PinnedLevi
import Langlands.Endoscopy.MW.EndoscopicDescentProof
import Langlands.Endoscopy.Weighted.DiagramForwardEllipticLeviProof
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof
import Langlands.GroupScheme.Rational.AffineGeometricUnipotentRadical
import Langlands.GroupScheme.Dynamic.GeometricUnipotentRadicalProof

/-! # Realizing a standard dual face by a rational Levi pair -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open Weighted LocalDuality TransferFactor Nonstandard SimultaneousTransfer
open Langlands.LinearAlgebra.DominantTriangular Langlands.LinearAlgebra.WeylCharacter

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

namespace PinnedLevi

/-- Integral polarization preserves the zero set on all roots. -/
theorem polarize (P : BasedDatum.{0,0,0}) (x : P.X)
    (hx : ∀ i ∈ P.simple, 0 ≤ P.datum.coroot' i x) :
    ∃ y : P.Y, (∀ i ∈ P.simple, 0 ≤ P.datum.root' i y) ∧
      (∀ i, P.datum.coroot' i x = 0 ↔ P.datum.root' i y = 0) ∧
      ∀ g : P.datum.Aut, g.weightEquiv x = x → g.coweightEquiv y = y := by
  classical
  let := Fintype.ofFinite P.I
  let y := P.datum.Polarization x
  have h (i : P.I) : P.datum.RootForm (P.datum.root i) (P.datum.root i) *
      P.datum.coroot' i x = 2 * P.datum.root' i y := by
    change _ = 2 * P.datum.toLinearMap (P.datum.root i) (P.datum.Polarization x)
    have hs : P.datum.RootForm x (P.datum.root i) = P.datum.RootForm (P.datum.root i) x :=
      P.datum.rootForm_symmetric.eq x (P.datum.root i)
    rw [RootPairing.toLinearMap_apply_apply_Polarization, hs]
    exact rootForm_root_mul_pairing (P := P.datum) i x
  refine ⟨y, ?_, ?_, ?_⟩
  · intro i hi
    apply nonneg_of_mul_nonneg_right _ (show (0 : ℤ) < 2 by decide)
    rw [← h]
    exact mul_nonneg (rootForm_root_self_pos (P := P.datum) i).le (hx i hi)
  · intro i
    simpa only [mul_eq_zero, (rootForm_root_self_pos (P := P.datum) i).ne',
      false_or, OfNat.ofNat_ne_zero] using eq_iff_iff.mp (congrArg (· = (0 : ℤ)) (h i))
  · intro g hg
    rw [show y = P.datum.Polarization x from rfl, RootPairing.Polarization_apply, map_sum]
    refine (Equiv.sum_comp g.indexEquiv _).symm.trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcor : g.coweightEquiv (P.datum.coroot (g.indexEquiv i)) = P.datum.coroot i := by
      simp [RootPairing.Hom.coroot_coweightMap_apply]
    have he := g.coroot'_weightEquiv i x
    rw [hg] at he
    rw [map_smul, hcor, he]

variable {F K : Type} [Field F] [Field K] [Algebra F K]

/-- Fit a specified model of the centralizer into the dynamic parabolic. -/
theorem pair {G M : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (hM : IsConnectedReductive M)
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) (j : M ⟶ G)
    (hj : (Dynamic.centralizer χ).IsRepresentedBy j) :
    ∃ (P : GroupScheme (Spec (CommRingCat.of F))) (i : P ⟶ G) (l : M ⟶ P),
      IsParabolicSubgroup i ∧ IsRationalLeviSubgroup l ∧ l ≫ i = j ∧
      (Dynamic.parabolic χ).IsRepresentedBy i := by
  have := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let d := Dynamic.affineDecompositionModel χ
  have hp := (parabolicDynamic F G hG d.parabolic d.parabolicHom d.parabolic_closed).mpr
    ⟨χ, d.parabolic_rep.2⟩
  have hle : SubgroupFunctor.range j ≤ Dynamic.parabolic χ := by
    rw [hj.2]
    exact Dynamic.centralizer_le_parabolic χ
  let l := d.parabolic_rep.liftOfLE j hle
  have hl : l ≫ d.parabolicHom = j := d.parabolic_rep.liftOfLE_comp _ _
  have hu := dynamicGeometricUnipotentRadical F G hG χ d.parabolic d.unipotent
    d.parabolicHom d.unipotentHom d.parabolic_rep d.unipotent_rep
  exact ⟨_, _, l, hp, Dynamic.isRationalLeviSubgroup_of_geometricUnipotentRadical
    d.parabolic_rep hj d.unipotent_rep l d.unipotentHom hl rfl hM hu, hl, d.parabolic_rep⟩

attribute [local instance] GaloisPinningData.baseChangeIsAffineHom

theorem repin [CharZero F] [IsAlgClosure F K] (p r : DiagramPinned F K) {ν : p.datum.Y}
    (f : DiagramStandardFace p r ν) :
    ∃ q : GaloisPinningData F K r.group, IsRationalSplitting q ∧
      ∃ g : DiagramStandardFace p { group := r.group, pin := q } ν,
        g.incl = f.incl ∧ g.cochar = f.cochar := by
  let : IsGalois F K := IsAlgClosure.isGalois F K
  have hd : ∀ σ, r.pin.galoisAction σ ∈ r.pin.toSplitPinning.basedRootDatumAut := by
    intro σ
    rw [f.chamber σ]
    exact (pinningStar r.pin σ).property
  obtain ⟨v, hv⟩ := QuasiSplitPinnedRealization.exists_compatibleVectors r.pin hd
  let q := { r.pin with pinning := v }
  exact ⟨q, EndoscopicDescent.rational_of_vectors q hd hv,
    ⟨f.cochar, f.lift, f.incl, f.centralizer, f.split, f.chamber, f.push, f.torus,
    f.pull, f.pairing, f.index, f.image, f.simple, f.roots, f.coroots, f.star⟩, rfl, rfl⟩

end PinnedLevi

theorem pinnedLevi : PinnedLeviStatement := by
  intro F K _ _ _ _ _ p hp x hx hf
  obtain ⟨ν, hν, hz, he⟩ := PinnedLevi.polarize p.datum x hx
  have hfix := fun σ => he (pinningStar p.pin σ).val (hf σ)
  refine ⟨ν, hν, hfix, hz, ?_⟩
  obtain ⟨r, ⟨f⟩⟩ := diagramStandardLevi p ν hp hν hfix
  have hG := (quasiSplit_of_rationalChamber diagramStandardLevi p hp).isConnectedReductive
  have hM := quasiSplit_of_rationalChamber diagramStandardLevi r f.chamber
  obtain ⟨P, i, l, hi, hl, hj, hP⟩ := PinnedLevi.pair hG hM.isConnectedReductive _ _ f.centralizer
  let B : ParabolicPair p.group := ⟨hG, P, r.group, i, l, hi, hl⟩
  let o : B.Origin (Iso.refl p.group) :=
    ⟨1, Iso.refl B.P, Iso.refl B.M, by simp [adjointAt, p.group.innerIso_one_hom], by simp⟩
  obtain ⟨q, hq, g, hg, hc⟩ := PinnedLevi.repin p r f
  refine ⟨⟨B, o⟩, rfl, hM, r.affine, r.finiteType, q, hq, g, hg.trans hj.symm, ?_⟩
  rw [hc]
  exact hP

end Langlands.Endoscopy.MW
