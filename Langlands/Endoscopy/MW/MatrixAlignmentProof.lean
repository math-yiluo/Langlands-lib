import Langlands.Endoscopy.MW.MatrixAlignment
import Langlands.Endoscopy.MW.PinnedMatrixCosetProof
import Langlands.Endoscopy.MW.MatrixFixedTorusProof
import Langlands.Endoscopy.Data.Out
import Langlands.Endoscopy.Weighted.DiagramPinnedNormalizerProof
import Langlands.GroupScheme.Absolute.KernelMaximalTorusUnipotent
import Langlands.GroupScheme.Dynamic.UnipotentFixedConjugate

/-! # Inner alignment using a regular cocharacter fixed by the twist -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open private Langlands.Endoscopy.MW.MatrixFixedTorus.mem_dual
  Langlands.Endoscopy.MW.MatrixFixedTorus.std from Langlands.Endoscopy.MW.MatrixFixedTorusProof

namespace Langlands.Endoscopy.MW
open Parameter Data
universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace MatrixAlignment
variable {G H : GroupScheme (Spec (CommRingCat.of ℂ))}
  {T : CommGroupScheme (Spec (CommRingCat.of ℂ))} {n : ℕ}

private theorem sub (R : MatrixRepresentation G (Fin n)) (i : H ⟶ G) :
    (R.restrict i).rationalMatrix.range ≤ R.rationalMatrix.range := by
  rintro _ ⟨x, rfl⟩
  exact ⟨_, (R.rationalMatrix_restrict i x).symm⟩

private theorem abelian (A : MatrixRepresentation T.toGrp (Fin n)) :
    A.rationalMatrix.range ≤ Subgroup.centralizer (A.rationalMatrix.range : Set _) := by
  rintro _ ⟨x, rfl⟩
  apply Subgroup.mem_centralizer_iff.mpr
  rintro _ ⟨y, rfl⟩
  rw [← map_mul, ← map_mul, mul_comm x y]

private theorem conjugate (R : MatrixRepresentation G (Fin n)) (x p : rationalPoints G) :
    (R.restrict (G.innerIso x).hom).rationalMatrix p =
      R.rationalMatrix x * R.rationalMatrix p * (R.rationalMatrix x)⁻¹ := by
  rw [MatrixRepresentation.rationalMatrix_restrict, comp_innerIso_hom, constantPoint_self,
    map_mul, map_mul, map_inv]

private theorem range_inner (R : MatrixRepresentation G (Fin n)) (x : rationalPoints G) :
    (R.restrict (G.innerIso x).hom).rationalMatrix.range = R.rationalMatrix.range := by
  refine le_antisymm (sub _ _) ?_
  rintro _ ⟨y, rfl⟩
  refine ⟨x⁻¹ * y * x, ?_⟩
  rw [conjugate, map_mul, map_mul, map_inv]
  group

variable [IsAffineHom G.X.hom]

private theorem scheme_centralizes (R : MatrixRepresentation G (Fin n))
    (hR : IsClosedSubgroup R) (hT : IsSplitTorus T.toGrp) (i : T.toGrp ⟶ G)
    (x : rationalPoints G)
    (hx : R.rationalMatrix x ∈ Subgroup.centralizer ((R.restrict i).rationalMatrix.range : Set _)) :
    i ≫ (G.innerIso x).hom = i := by
  have : Mono R.hom.hom := hR.mono_overHom
  have : Smooth T.toGrp.X.hom := hT.smooth
  have : IsReduced T.toGrp.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field ℂ _ T.toGrp.X.hom
  apply Grp.hom_ext
  apply hom_ext_rationalPoints
  intro t
  apply R.rationalMatrix_injective
  rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, constantPoint_self,
    map_mul, map_mul, map_inv]
  apply mul_inv_eq_iff_eq_mul.mpr
  exact (Subgroup.mem_centralizer_iff.mp hx _ ⟨t, R.rationalMatrix_restrict i t⟩).symm

private theorem maximal (P : SplitPinning G) (R : MatrixRepresentation G (Fin n))
    (hR : IsClosedSubgroup R) :
    R.rationalMatrix.range ⊓ Subgroup.centralizer ((R.restrict P.inclusion).rationalMatrix.range :
      Set _) ≤ (R.restrict P.inclusion).rationalMatrix.range := by
  rintro _ ⟨⟨x, rfl⟩, hx⟩
  have hc := (mem_torusCentralizer_base_iff P.inclusion x).mpr
    (scheme_centralizes R hR P.isSplitTorus P.inclusion x hx)
  rw [maximalTorusCentralizer ℂ G P.isConnectedReductive P.torus P.inclusion P.isMaximalTorus] at hc
  obtain ⟨t, ht⟩ := SubgroupFunctor.mem_range.mp hc
  refine ⟨t, ?_⟩
  rw [MatrixRepresentation.rationalMatrix_restrict, ht]

private theorem regular (P : SplitPinning G) (R : MatrixRepresentation G (Fin n))
    (hR : IsClosedSubgroup R) (ν : cocharacterLattice P.torus)
    (hν : IsRegularCocharacter P.inclusion ν) :
    R.rationalMatrix.range ⊓ Subgroup.centralizer
        (((R.restrict P.inclusion).restrict (CommGroupScheme.groupHom ν)).rationalMatrix.range :
          Set _) ≤ (R.restrict P.inclusion).rationalMatrix.range := by
  rw [MatrixRepresentation.restrict_comp]
  rintro _ ⟨⟨x, rfl⟩, hx⟩
  have hc := Dynamic.mem_centralizer_of_comp_innerIso_hom_eq _
    (scheme_centralizes R hR isSplitTorus_gm _ x hx)
  rw [centralizer_comp_eq_range_of_isRegular P.isConnectedReductive P.isSplitTorus
    P.inclusion P.isMaximalTorus ν hν] at hc
  obtain ⟨t, ht⟩ := SubgroupFunctor.mem_range.mp hc
  refine ⟨t, ?_⟩
  rw [MatrixRepresentation.rationalMatrix_restrict, ht]

private theorem equalities {M : Type} [Group M] (A B U V Z : Subgroup M)
    (hA : A ≤ Subgroup.centralizer (A : Set M)) (hB : B ≤ Subgroup.centralizer (B : Set M))
    (hAU : A ≤ U) (hBV : B ≤ V) (hVU : V ≤ U) (hZB : Z ≤ B)
    (hreg : U ⊓ Subgroup.centralizer (Z : Set M) ≤ A)
    (hmax : V ⊓ Subgroup.centralizer (B : Set M) ≤ B) :
    B = A ⊓ V ∧ A = U ⊓ Subgroup.centralizer (B : Set M) := by
  have hc : U ⊓ Subgroup.centralizer (B : Set M) ≤ A :=
    (inf_le_inf_left U (Subgroup.centralizer_le hZB)).trans hreg
  have hBA : B ≤ A := (le_inf (hBV.trans hVU) hB).trans hc
  have hAB := hA.trans (Subgroup.centralizer_le hBA)
  exact ⟨le_antisymm (le_inf hBA hBV) ((le_inf inf_le_right (inf_le_left.trans hAB)).trans hmax),
    le_antisymm (le_inf hAU hAB) hc⟩

private abbrev C₁ := (Gm (Spec (CommRingCat.of ℂ))).toGrp

private theorem factor (A : MatrixRepresentation C₁ (Fin n)) (S : MatrixRepresentation H (Fin n))
    (hS : IsClosedSubgroup S) (h : A.rationalMatrix.range ≤ S.rationalMatrix.range) :
    ∃ i : C₁ ⟶ H, S.restrict i = A := by
  have : Smooth C₁.X.hom := isSplitTorus_gm.smooth
  have : IsReduced C₁.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field ℂ _ C₁.X.hom
  refine SubgroupFunctor.exists_factor_of_algClosed_points (i := A) (j := S) hS ?_
  intro z hz
  obtain ⟨x, rfl⟩ := SubgroupFunctor.mem_range.mp hz
  obtain ⟨y, hy⟩ := h (show A.rationalMatrix x ∈ A.rationalMatrix.range from ⟨x, rfl⟩)
  refine SubgroupFunctor.mem_range.mpr ⟨y, ?_⟩
  let R := MatrixRepresentation.standard (Fin n) (CommRingCat.of ℂ)
  have : Mono R.hom.hom := inferInstanceAs (Mono (𝟙 _))
  apply R.rationalMatrix_injective
  have he : R.restrict S = S := Category.comp_id S
  rw [← MatrixRepresentation.rationalMatrix_restrict, he, hy]
  exact (Langlands.Endoscopy.MW.MatrixFixedTorus.std A x).symm

variable [IsAffineHom H.X.hom]

private theorem move (Q : SplitPinning H) (A : MatrixRepresentation C₁ (Fin n))
    (S : MatrixRepresentation H (Fin n)) (hS : IsClosedSubgroup S)
    (h : A.rationalMatrix.range ≤ S.rationalMatrix.range) :
    ∃ y : rationalPoints H, ∀ z, S.rationalMatrix y * A.rationalMatrix z * (S.rationalMatrix y)⁻¹ ∈
      (S.restrict Q.inclusion).rationalMatrix.range := by
  have := Q.isConnectedReductive.smooth
  have := Q.isConnectedReductive.connectedSpace
  obtain ⟨i, hi⟩ := factor A S hS h
  obtain ⟨w, y, hy⟩ := exists_homConjugate_of_isMaximalTorus Q.isMaximalTorus i
  refine ⟨y, fun z => ⟨z ≫ w.hom.hom, ?_⟩⟩
  rw [← hi, MatrixRepresentation.rationalMatrix_restrict,
    Category.assoc, ← Grp.comp_hom_hom, ← hy, Grp.comp_hom_hom, ← Category.assoc,
    comp_innerIso_hom, constantPoint_self, map_mul, map_mul, map_inv,
    MatrixRepresentation.rationalMatrix_restrict]

omit [IsAffineHom G.X.hom] in
private theorem adjust (R : MatrixRepresentation G (Fin n)) (i : T.toGrp ⟶ G)
    (x u : rationalPoints G) (t : rationalPoints T.toGrp) :
    ((R.restrict (G.innerIso (u * x)).hom).restrict i).rationalMatrix t =
      R.rationalMatrix u * ((R.restrict (G.innerIso x).hom).restrict i).rationalMatrix t *
        (R.rationalMatrix u)⁻¹ := by
  rw [MatrixRepresentation.rationalMatrix_restrict, conjugate,
    MatrixRepresentation.rationalMatrix_restrict, conjugate, map_mul]
  group

variable {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n}

private theorem first_position (D : EndoscopicDatum L a) (P : SplitPinning G)
    (R : MatrixRepresentation G (Fin L.n)) (b : P.Iso P) (hR : IsClosedSubgroup R)
    (hr : R.rationalMatrix.range = L.dual) (hf : ∃ m : ℕ, 0 < m ∧ L.twist ^ m = 1)
    (hz : ∀ p, L.twist * R.rationalMatrix p * L.twist⁻¹ =
      R.rationalMatrix (rationalPoints.map b.groupIso.hom p)) :
    ∃ x : rationalPoints G, let A := (R.restrict (G.innerIso x).hom).restrict P.inclusion
      ∀ t, D.s * A.rationalMatrix t * D.s⁻¹ =
        A.rationalMatrix (rationalPoints.map (CommGroupScheme.groupHom b.torusIso.hom) t) := by
  obtain ⟨x, r, h⟩ := (pinnedMatrixCoset R hR).2 P b L.twist hf hz D.s
    (hr.symm ▸ D.s_mem) D.semisimple
  let A := R.restrict P.inclusion
  change R.rationalMatrix x * D.s * (R.rationalMatrix x)⁻¹ = A.rationalMatrix r * L.twist at h
  refine ⟨x⁻¹, ?_⟩
  intro B t
  let t' := rationalPoints.map (CommGroupScheme.groupHom b.torusIso.hom) t
  have hact : L.twist * A.rationalMatrix t * L.twist⁻¹ = A.rationalMatrix t' := by
    dsimp only [A, t']
    rw [MatrixRepresentation.rationalMatrix_restrict, hz, MatrixRepresentation.rationalMatrix_restrict,
      rationalPoints.map_apply, rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom,
      b.square, Grp.comp_hom_hom, ← Category.assoc]
  have hcomm : A.rationalMatrix r * A.rationalMatrix t' * (A.rationalMatrix r)⁻¹ =
      A.rationalMatrix t' := by
    apply mul_inv_eq_iff_eq_mul.mpr
    rw [← map_mul, ← map_mul, mul_comm r t']
  have h' : ∀ v, B.rationalMatrix v =
      (R.rationalMatrix x)⁻¹ * A.rationalMatrix v * R.rationalMatrix x := by
    intro v
    dsimp only [B, A]
    rw [MatrixRepresentation.rationalMatrix_restrict, conjugate, map_inv, inv_inv,
      MatrixRepresentation.rationalMatrix_restrict]
  rw [h', h']
  calc
    _ = (R.rationalMatrix x)⁻¹ * ((R.rationalMatrix x * D.s * (R.rationalMatrix x)⁻¹) *
        A.rationalMatrix t * (R.rationalMatrix x * D.s * (R.rationalMatrix x)⁻¹)⁻¹) *
          R.rationalMatrix x := by group
    _ = (R.rationalMatrix x)⁻¹ * (A.rationalMatrix r * (L.twist * A.rationalMatrix t *
        L.twist⁻¹) * (A.rationalMatrix r)⁻¹) * R.rationalMatrix x := by rw [h]; group
    _ = _ := by rw [hact, hcomm]

end MatrixAlignment

open MatrixAlignment Weighted.DiagramPinnedNormalizerProof in
theorem matrixAlignment : MatrixAlignmentStatement.{u} := by
  intro W _ _ L a D G H _ _ P Q R S b hR hS hr hs hf hz
  obtain ⟨x, hx⟩ := first_position D P R b hR hr hf hz
  let R₀ := R.restrict (G.innerIso x).hom
  let A₀ := R₀.restrict P.inclusion
  obtain ⟨ν, hreg, hν, -⟩ := exists_regular_fixed_dominant P b
  let V := A₀.restrict (CommGroupScheme.groupHom ν)
  have hA₀ : A₀.rationalMatrix.range ≤ L.dual := by
    rw [← hr]
    exact (sub R₀ P.inclusion).trans (sub R _)
  have hV : V.rationalMatrix.range ≤ S.rationalMatrix.range := by
    rw [hs]
    exact Langlands.Endoscopy.MW.MatrixFixedTorus.mem_dual D A₀ b.torusIso hx hA₀ ν hν
  obtain ⟨y, hy⟩ := move Q V S hS hV
  have hyD : S.rationalMatrix y ∈ D.dual := hs ▸ (show S.rationalMatrix y ∈
      S.rationalMatrix.range from ⟨y, rfl⟩)
  obtain ⟨u, hu⟩ := (show S.rationalMatrix y ∈ R.rationalMatrix.range by
    rw [hr]; exact D.dual_le hyD)
  refine ⟨u * x, ?_⟩
  intro R' A B
  have hR' : IsClosedSubgroup R' := IsClosedSubgroup.iso_comp _ hR
  have hr' : R'.rationalMatrix.range = L.dual := (range_inner R _).trans hr
  have had : ∀ t, A.rationalMatrix t = S.rationalMatrix y * A₀.rationalMatrix t *
      (S.rationalMatrix y)⁻¹ := by
    intro t
    exact (adjust R P.inclusion x u t).trans (by rw [hu])
  have hZ : (A.restrict (CommGroupScheme.groupHom ν)).rationalMatrix.range ≤
      B.rationalMatrix.range := by
    rintro _ ⟨z, rfl⟩
    rw [MatrixRepresentation.rationalMatrix_restrict, had,
      ← MatrixRepresentation.rationalMatrix_restrict]
    exact hy z
  have hb : B.rationalMatrix.range ≤ D.dual := (sub S Q.inclusion).trans_eq hs
  have ha : A.rationalMatrix.range ≤ L.dual := (sub R' P.inclusion).trans_eq hr'
  have hreg' := regular P R' hR' ν hreg
  have hmax := maximal Q S hS
  rw [hr'] at hreg'
  rw [hs] at hmax
  obtain ⟨he, hc⟩ := equalities _ _ _ _ _ (abelian A) (abelian B) ha hb D.dual_le hZ hreg' hmax
  refine ⟨hR', hr', JordanComponents.isClosedSubgroup_restrict _ hR' _ P.isMaximalTorus.2.1,
    JordanComponents.isClosedSubgroup_restrict _ hS _ Q.isMaximalTorus.2.1, he, hc, ?_⟩
  intro t
  have hc' := D.commute_s_of_mem_dual hyD
  dsimp only at hx
  rw [had, had, ← hx]
  calc
    _ = (D.s * S.rationalMatrix y) * A₀.rationalMatrix t * (D.s * S.rationalMatrix y)⁻¹ := by group
    _ = _ := by rw [hc']; group; rfl

end Langlands.Endoscopy.MW
