import Langlands.Stabilization.Geometric.Descent.ParameterInner
import Langlands.Stabilization.Elliptic.DualRealization.Transport

/-! # The coroot test on the common torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.Galois
open Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

namespace Langlands.Stabilization.Geometric.Descent.Parameter

open GroupScheme GroupScheme.AlgebraicFundamentalGroup Singular Coefficient Elliptic
open Elliptic.KottwitzBoundaryProof Elliptic.DualRealization

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {L : MatrixLGroup Gal(AlgebraicClosure F/F)}
  {a : Choice F G} {M : DualModel F G L}
local notation "K" => AlgebraicClosure F

private theorem curve_continuous {n : ℕ} {u : ℂ → ComplexGL n}
    (hadd : ∀ r t, u (r + t) = u r * u t)
    (hpoly : ∀ i k, ∃ p : Polynomial ℂ, ∀ r, (u r).val i k = p.eval r) : Continuous u := by
  have hval : Continuous (fun r => (u r).val) := by
    refine continuous_matrix fun i k => ?_
    obtain ⟨p, hp⟩ := hpoly i k
    simp_rw [hp]
    exact p.continuous
  have hzero : u 0 = 1 := by simpa using (hadd 0 0).symm
  have hinv (r : ℂ) : (u r)⁻¹ = u (-r) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← hadd, add_neg_cancel, hzero]
  refine Units.continuous_iff.mpr ⟨hval, ?_⟩
  simp only [hinv]
  exact hval.comp continuous_neg

private theorem eval_one {u : ℂ → ComplexGL L.n} {ν : a.lattice K}
    (hi : Function.Injective u)
    (he : ∀ z r, M.embed a z * u r * (M.embed a z)⁻¹ = u ((z (Multiplicative.ofAdd ν) : ℂ) * r))
    (z : TorusDualPoints a) (hc : M.embed a z * u 1 = u 1 * M.embed a z) :
    z (Multiplicative.ofAdd ν) = 1 := by
  have h := he z 1
  rw [hc, mul_inv_cancel_right, mul_one] at h
  exact Units.ext (hi h.symm)

variable [NumberField F] {A : GaloisEllipticTriple F L}
  {t : centreRep (Elliptic.torusAction a)}

/-- Roots in the matrix group of the datum are exactly ambient roots
 trivial on the parameter. The identity component suffices. -/
theorem Realizes.root_iff (h : Realizes a M t A.toGaloisEllipticDatum) (ν : a.lattice K) :
    IsDualRoot a A.galoisL (M.embed a) ν ↔
      IsDualRoot a L (M.embed a) ν ∧ mulPoint a t (Multiplicative.ofAdd ν) = 1 := by
  constructor
  · rintro ⟨hn, u, hi, hadd, hu, hp, he⟩
    have hm (r : ℂ) : u r ∈ A.D.dual := by rw [← A.dual_eq]; exact hu r
    refine ⟨⟨hn, u, hi, hadd, fun r => A.D.le (hm r), hp, he⟩,
      eval_one (M := M) (a := a) (ν := ν) hi he (mulPoint a t) ?_⟩
    have hc : u 1 ∈ connectedComponentIn {g | g ∈ L.dual ∧ A.D.s * g = g * A.D.s} 1 := by
      rw [← A.D.dual_eq]
      exact hm 1
    have hs : A.D.s = M.embed a (mulPoint a t) := h.1
    rw [← hs]
    exact (connectedComponentIn_subset _ _ hc).2
  · rintro ⟨⟨hn, u, hi, hadd, hu, hp, he⟩, hz⟩
    refine ⟨hn, u, hi, hadd, fun r => ?_, hp, he⟩
    rw [A.dual_eq]
    suffices u r ∈ connectedComponentIn {g | g ∈ L.dual ∧ A.D.s * g = g * A.D.s} 1 by
      rw [← A.D.dual_eq] at this
      exact this
    refine (isConnected_range (curve_continuous hadd hp)).isPreconnected.subset_connectedComponentIn
      ⟨0, by simpa using (hadd 0 0).symm⟩ ?_ ⟨r, rfl⟩
    rintro _ ⟨v, rfl⟩
    refine ⟨hu v, ?_⟩
    have hs : A.D.s = M.embed a (mulPoint a t) := h.1
    rw [hs, ← mul_inv_eq_iff_eq_mul, he, hz, Units.val_one, one_mul]

/-- Internal comparison identifies the endoscopic coroots on the original
 cocharacter lattice by the same root test. -/
theorem TorusMatch.root_iff (m : TorusMatch M a A)
    (h : Realizes a M t A.toGaloisEllipticDatum) (ν : a.lattice K) :
    IsDualRoot m.torus A.galoisL (A.model.embed m.torus) ((cocharacterLattice.congr m.e).symm ν) ↔
      IsDualRoot a L (M.embed a) ν ∧ mulPoint a t (Multiplicative.ofAdd ν) = 1 := by
  have hg (g : ComplexGL L.n) : g ∈ A.galoisL.dual ↔ m.u * g * m.u⁻¹ ∈ A.galoisL.dual := by
    rw [A.dual_eq]
    exact Subgroup.mem_normalizer_iff.mp (Subgroup.le_normalizer m.mem) g
  have hh := isDualRoot_conj_iff (n := L.n) (𝒢 := A.galoisGroup) (𝒢' := A.galoisGroup)
    (c := A.connected) (c' := A.connected) m.torus a (A.model.embed m.torus) (M.embed a) m.u hg
    (cocharacterLattice.congr m.e) (fun z => m.via.2 z) ((cocharacterLattice.congr m.e).symm ν)
  rw [AddEquiv.apply_symm_apply] at hh
  exact hh.trans (h.root_iff ν)

theorem root_vanishes_on_centre (hG : IsConnectedReductive G) (ν : a.lattice K)
    (hν : IsDualRoot a L (M.embed a) ν) (z : dualCentreRep hG) :
    mulPoint a ((centreInTorus hG a).hom z) (Multiplicative.ofAdd ν) = 1 := by
  obtain ⟨_, u, hi, _, hu, _, he⟩ := hν
  exact eval_one hi he _ (Subgroup.mem_centralizer_iff.mp (centreMatrix_mem hG a M z).2 _ (hu 1)).symm

namespace TorusMatch

/-- The endoscopic coroots transported onto the common cocharacter lattice,
 using the dual root test in the endoscopic model. -/
def coroots (m : TorusMatch M a A) : Set (a.lattice K) :=
  {ν | IsDualRoot m.torus A.galoisL (A.model.embed m.torus)
    ((cocharacterLattice.congr m.e).symm ν)}

variable {I : GroupScheme (Spec (CommRingCat.of F))} {i : I ⟶ G}
  {R : MatrixLGroup Gal(AlgebraicClosure F/F)}
  {x : rationalPoints G} {E : EllipticPresentation x}
  {hi : (G.pointCentralizer x).IsRepresentedBy i} {hI : IsConnectedReductive I}
  [IsSeparated G.X.hom] {N : DualModel F I R}
  {B : GaloisEllipticTriple F R} {s : centreRep (Elliptic.torusAction E.choice)}
local notation "bI" => EllipticPresentation.centralizerChoice E hi hI

/-- In common coordinates the parameter shift disappears on all coroots
 of the connected centralizer. -/
theorem coroot_iff (m : TorusMatch M E.choice A) (n : TorusMatch N (bI) B)
    (hs : Realizes (bI) N s B.toGaloisEllipticDatum)
    {u : centreRep (Elliptic.torusAction E.choice)}
    (hu : Realizes E.choice M u A.toGaloisEllipticDatum)
    (hz : ∃ z, u = s + (E.descendantInTorus hi hI).hom z)
    (ν : E.choice.lattice K) (hν : IsDualRoot (bI) R (N.embed (bI)) ν)
    (hGν : IsDualRoot E.choice L (M.embed E.choice) ν) :
    ν ∈ n.coroots ↔ ν ∈ m.coroots := by
  unfold coroots
  simp only [Set.mem_ofPred_eq]
  rw [n.root_iff hs, m.root_iff hu, and_iff_right hν, and_iff_right hGν]
  obtain ⟨z, hz⟩ := hz
  rw [hz]
  have he : mulPoint E.choice (s + (E.descendantInTorus hi hI).hom z) =
      mulPoint E.choice s * mulPoint (bI) ((centreInTorus hI (bI)).hom z) := rfl
  rw [he, MonoidHom.mul_apply, root_vanishes_on_centre (M := N) (a := bI) hI ν hν z, mul_one]
  rfl

/-- The coroot intersection for the two triples only requires the root
 inclusion for the original groups, before any endoscopic comparison. -/
theorem coroots_inter (m : TorusMatch M E.choice A) (n : TorusMatch N (bI) B)
    (hs : Realizes (bI) N s B.toGaloisEllipticDatum)
    {u : centreRep (Elliptic.torusAction E.choice)}
    (hu : Realizes E.choice M u A.toGaloisEllipticDatum)
    (hz : ∃ z, u = s + (E.descendantInTorus hi hI).hom z)
    (hle : ∀ ν, IsDualRoot (bI) R (N.embed (bI)) ν → IsDualRoot E.choice L (M.embed E.choice) ν) :
    n.coroots = m.coroots ∩ {ν | IsDualRoot (bI) R (N.embed (bI)) ν} := by
  ext ν
  constructor
  · intro hν
    have hr := ((n.root_iff hs ν).mp hν).1
    exact ⟨(m.coroot_iff n hs hu hz ν hr (hle ν hr)).mp hν, hr⟩
  · rintro ⟨hν, hr⟩
    exact (m.coroot_iff n hs hu hz ν hr (hle ν hr)).mpr hν

end TorusMatch

end Langlands.Stabilization.Geometric.Descent.Parameter
