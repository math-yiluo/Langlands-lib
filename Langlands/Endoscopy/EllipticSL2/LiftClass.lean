import Langlands.Endoscopy.EllipticSL2.RootBoundary

/-! # The cohomology coordinate of the root cover -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Endoscopy.EllipticSL2

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality LocalClassField
open scoped _root_.CategoryTheory.MonObj MatrixGroups QuadraticAlgebra

variable {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [IsSepClosure F K]
  {d : F} [Fact (¬ IsSquare d)]

local notation "H" => WeilGm.normOneCommGroupScheme (CommRingCat.of F) (Extension d)
local notation "Y" => NormOneH1 F (Extension d) K
local notation "deg" => Algebra.IsQuadraticExtension.finrank_eq_two F (Extension d)

/-- The norm boundary in the coordinates of the root cover. -/
def scalarBoundaryEquiv (d : F) [Fact (¬ IsSquare d)] :
    letI := (WeilGm.normOneCommGroupScheme (CommRingCat.of F) (Extension d)).comm
    (Fˣ ⧸ normSubgroup d) ≃* NormOneH1 F (Extension d) K := by
  letI := (WeilGm.normOneCommGroupScheme (CommRingCat.of F) (Extension d)).comm
  exact (normBoundary F (Extension d) K).exists.choose

theorem scalarBoundaryEquiv_spec (u : Fˣ) (c : Y) :
    scalarBoundaryEquiv d (QuotientGroup.mk u) = c ↔ IsNormBoundary F (Extension d) K u c := by
  let := (H).comm
  exact (normBoundary F (Extension d) K).exists.choose_spec u c

/-- Split the cover by its tautological section and the connecting map on scalar classes. -/
def rootClassEquiv (d : F) [Fact (¬ IsSquare d)] :
    letI := (WeilGm.normOneCommGroupScheme (CommRingCat.of F) (Extension d)).comm
    rootCover d ≃* Torus d × NormOneH1 F (Extension d) K := by
  letI := (WeilGm.normOneCommGroupScheme (CommRingCat.of F) (Extension d)).comm
  exact (rootEquiv d).symm.trans
    ((MulEquiv.refl _).prodCongr (scalarBoundaryEquiv (K := K) d))

/-- The lift relative to the tautological section, valued in the first cohomology
of the norm-one torus. -/
def liftClass (p : rootCover d) : Y := (rootClassEquiv (K := K) d p).2

theorem rootClassEquiv_apply (z : Torus d) (u : Fˣ) :
    rootClassEquiv (K := K) d (rootSection d z * rootKernel d u) =
      (z, scalarBoundaryEquiv d (QuotientGroup.mk u)) := by
  let := (H).comm
  change rootClassEquiv (K := K) d (rootEquiv d (z, QuotientGroup.mk u)) = _
  rw [rootClassEquiv, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  rfl

theorem rootClassEquiv_fst (p : rootCover d) :
    (rootClassEquiv (K := K) d p).1 = rootProjection d p := by
  obtain ⟨z, u, rfl⟩ := rootCover_cases p
  simp [rootClassEquiv_apply]

theorem liftClass_eq (z : Torus d) (u : Fˣ) :
    liftClass (K := K) (rootSection d z * rootKernel d u) =
      scalarBoundaryEquiv d (QuotientGroup.mk u) := by
  rw [liftClass, rootClassEquiv_apply]

theorem liftClass_mul (p q : rootCover d) :
    letI := (H).comm
    liftClass (K := K) (p * q) = liftClass p * liftClass q := by
  let := (H).comm
  rw [liftClass, map_mul, Prod.snd_mul]
  rfl

variable (τ : Extension d →ₐ[F] K) (hl : LocalClasses d) (t : Fˣ)
  {p : rootCover d} {x : (Extension d)ˣ} {δ : SL(2, F)}

/-- The signed entry used for the pinned factor on the tautological section. -/
def signedEntry {z : Torus d} (h : Matches z δ) : Fˣ :=
  Units.mk0 (-(δ.val 0 1) * t.val)
    (mul_ne_zero (neg_ne_zero.mpr (((hl.2 z h.1).1 ⟨δ, h.2⟩).1)) t.ne_zero)

omit [IsSepClosure F K] in
private theorem entry_ratio_norm {z : Torus d} (h : Matches z δ)
    (u s : Fˣ) (hs : s.val = z.val.val.im * u.val) :
    splittingUnit d (s * t) / orbitalUnit hl z δ h / (signedEntry hl t h * u) ∈
      normSubgroup d := by
  have hb : δ.val 0 1 ≠ 0 := ((hl.2 z h.1).1 ⟨δ, h.2⟩).1
  let r := 2 * z.val.val.im / δ.val 0 1
  have hr : r ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) h.1) hb
  let w : Extension d := ⟨0, r⟩
  have hw : w ≠ 0 := fun he => hr (congrArg QuadraticAlgebra.im he)
  refine ⟨Units.mk0 w hw, Units.ext ?_⟩
  rw [Units.val_div_eq_div_val, Units.val_div_eq_div_val]
  change Algebra.norm F w = (4 * d * (s.val * t.val)) / (δ.val 0 1 / z.val.val.im) /
    (-(δ.val 0 1) * t.val * u.val)
  rw [norm_eq, hs]
  simp [w, r, QuadraticAlgebra.norm_def]
  field_simp [h.1, t.ne_zero, u.ne_zero]
  ring

/-- Before pairing, the class of the pinned factor is the boundary of the signed
matrix entry times the cohomology coordinate of the lift. -/
theorem rootBoundary_entry (hx : QuotientGroup.mk x = p.val.2)
    (h : Matches (rootProjection d p) δ) :
    letI := (H).comm
    rootBoundary τ hl t hx h =
      scalarBoundaryEquiv d (QuotientGroup.mk (signedEntry hl t h)) * liftClass p := by
  let := (H).comm
  obtain ⟨u, hu, hp⟩ := rootRepresentative hx
  have he : liftClass (K := K) p = scalarBoundaryEquiv d (QuotientGroup.mk u) :=
    (congrArg (liftClass (K := K)) hp.symm).trans (liftClass_eq _ _)
  have hs : (rootScale hx h.1).val = (rootProjection d p).val.val.im * u.val := by
    change x.val.im = _
    rw [hu, im_mul_scalar]
  rw [rootBoundary, ← (scalarBoundaryEquiv_spec _ _).mpr (splittingBoundaryClass_spec τ _),
    ← (scalarBoundaryEquiv_spec _ _).mpr (quadraticBoundaryClass_spec _ _ K (deg) τ _), he,
    ← map_div, ← map_mul]
  apply congrArg (scalarBoundaryEquiv (K := K) d)
  exact QuotientGroup.eq_iff_div_mem.mpr (entry_ratio_norm hl t h u _ hs)

/-- The class attached to a matched lift, with no choice of representative or embedding. -/
def pinnedClass (h : Matches (rootProjection d p) δ) : Y :=
  letI := (H).comm
  scalarBoundaryEquiv d (QuotientGroup.mk (signedEntry hl t h)) * liftClass p

theorem rootBoundary_eq_pinnedClass (hx : QuotientGroup.mk x = p.val.2)
    (h : Matches (rootProjection d p) δ) :
    rootBoundary τ hl t hx h = pinnedClass hl t h :=
  rootBoundary_entry τ hl t hx h

theorem pinnedClass_scale (a : Fˣ) (h : Matches (rootProjection d p) δ) :
    letI := (H).comm
    pinnedClass (K := K) hl (t * a) h =
      pinnedClass hl t h * scalarBoundaryEquiv d (QuotientGroup.mk a) := by
  let := (H).comm
  have hs : signedEntry hl (t * a) h = signedEntry hl t h * a := by
    apply Units.ext
    exact (mul_assoc _ _ _).symm
  rw [pinnedClass, pinnedClass, hs, QuotientGroup.mk_mul, map_mul, mul_right_comm]

theorem pinnedClass_kernel (u : Fˣ) (h : Matches (rootProjection d p) δ)
    (h' : Matches (rootProjection d (p * rootKernel d u)) δ) :
    letI := (H).comm
    pinnedClass (K := K) hl t h' =
      pinnedClass hl t h * scalarBoundaryEquiv d (QuotientGroup.mk u) := by
  let := (H).comm
  have hu : liftClass (K := K) (rootKernel d u) = scalarBoundaryEquiv d (QuotientGroup.mk u) := by
    simpa using liftClass_eq (K := K) (1 : Torus d) u
  have hs : signedEntry hl t h' = signedEntry hl t h := Units.ext rfl
  rw [pinnedClass, pinnedClass, hs, liftClass_mul, hu, mul_assoc]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem liftClass_pairing (p : rootCover d) (v : ℂˣ) :
    HasTorusValue F K H (quadraticKappa F (Extension d) K (deg) τ) (liftClass p) v ↔
      v = liftSign hl p := by
  let := (H).comm
  obtain ⟨z, u, rfl⟩ := rootCover_cases p
  have h₁ : IsNormBoundary F (Extension d) K 1 1 :=
    (scalarBoundaryEquiv_spec _ _).mp (map_one (scalarBoundaryEquiv d))
  have hval := Data.SL2EllipticTorus.quadraticKappa_boundary_pairing_div F (Extension d) K (deg) τ
    ((scalarBoundaryEquiv_spec _ _).mp (liftClass_eq z u).symm) h₁ v
  rw [div_one, div_one, ← normWeight_unit, ← liftSign_section_mul hl z] at hval
  exact hval.trans Units.ext_iff.symm

theorem pinnedClass_pairing (h : Matches (rootProjection d p) δ) (v : ℂˣ) :
    HasTorusValue F K H (quadraticKappa F (Extension d) K (deg) τ) (pinnedClass hl t h) v ↔
      (v : ℂ) = pinnedRoot t p δ := by
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective p.val.2
  rw [← rootBoundary_eq_pinnedClass τ hl t hx h, rootBoundary_pairing]

end Langlands.Endoscopy.EllipticSL2
