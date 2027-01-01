import Langlands.Stabilization.Descent.UnitaryFrame
import Langlands.Stabilization.Descent.UnitaryTransportProof
import Langlands.Stabilization.TwistedElliptic.SpecialPrenormUpper
import Langlands.Stabilization.TwistedElliptic.MWFrame
import Langlands.Stabilization.TwistedElliptic.AmbientToriProof
import Langlands.GroupScheme.Rational.MaximalTorusParameterExistenceProof
import Langlands.GroupScheme.Torus.MaximalDescent
import Langlands.GroupScheme.Absolute.SmoothSubgroupPointComparison

/-! # The diagonal frame of the rational unitary chart -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Matrix hiding J

namespace Langlands.Stabilization.Descent
open GroupScheme TwistedElliptic TwistedElliptic.Centralizer
open SpecialPrenormRealization (model coord coord_injective model_reductive upper_borel)

namespace UnitaryOrbit
namespace FrameProof

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

local notation "k₀" => CommRingCat.of K
local notation "pt" => Over.mk (𝟙 (Spec k₀))
private abbrev Diag (X : Mat) : Prop := ∀ i j, i ≠ j → X i j = 0
private abbrev Upper (X : Mat) : Prop := ∀ i j, j < i → X i j = 0

private theorem diag_eq {X : Mat} (h : Diag X) : X = diagonal (fun i => X i i) := by
  ext i j
  by_cases he : i = j
  · subst j; simp
  · rw [h i j he, diagonal_apply_ne _ he]

open SpecialLinear.FinSucc in
private theorem torus_mem (x : rationalPoints (model K)) :
    x ∈ (SubgroupFunctor.range (diagonalTorus 3 k₀)).carrier pt ↔ Diag (coord x) := by
  have hdiag (y : rationalPoints (model K))
      (hy : y ∈ (SubgroupFunctor.range (diagonalTorus 3 k₀)).carrier pt) : Diag (coord y) := by
    obtain ⟨z, rfl⟩ := hy
    intro i j hij
    change (Scheme.ΓSpecIso k₀).hom (SpecialLinear.pointsEquiv (Fin 4) k₀ pt
      (z ≫ (diagonalTorus 3 k₀).hom.hom) i j) = 0
    rw [pointsEquiv_diagonalTorus, coe_torusMatrix, diagonal_apply_ne _ hij, map_zero]
  refine ⟨hdiag x, fun hx => ?_⟩
  have hm := isMaximalTorus_diagonalTorus 3 K
  rw [← maximalTorusCentralizer K _ (model_reductive K) _ _ hm,
    torusCentralizer_carrier_base,
    (normalizerPointsInfiniteField K _ (model_reductive K) _ _
      (hm.isMaximalSplitTorus (isSplitTorus_diagonalTorus 3 K)).1).2]
  apply Subgroup.mem_centralizer_iff.mpr
  intro y hy
  apply coord_injective
  rw [map_mul, map_mul, diag_eq hx, diag_eq (hdiag y hy), diagonal_mul_diagonal,
    diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

variable (C : Chart)

private theorem m_inj : Function.Injective C.m :=
  C.injective.comp (geomIso C.D.groupIso).symm.injective

private theorem m_det (x : Geom C.L.group) : (C.m x).det = 1 := C.det _

private theorem m_surj {X : Mat} (hx : X.det = 1) : ∃ x, C.m x = X := by
  obtain ⟨y, hy⟩ := C.onto X hx
  obtain ⟨x, rfl⟩ := (geomIso C.D.groupIso).symm.surjective y
  exact ⟨x, hy⟩

private theorem matrix_chart (x : rationalPoints (overClosure C.L.group)) :
    C.m (geomEquiv C.L.group x) =
      coord (rationalPoints.map (C.D.groupIso.symm ≪≫ C.e).hom x) := by
  change C.ρ ((geomIso C.D.groupIso).symm _) = _
  rw [C.matrix, SpecialPrenormRealization.map_composite]
  change coord (rationalPoints.map C.e.hom ((geomEquiv C.G).symm (geomEquiv C.G
    (rationalPoints.map C.D.groupIso.inv ((geomEquiv C.L.group).symm
      (geomEquiv C.L.group x)))))) = _
  rw [MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]
  rfl

private theorem J_explicit : J = !![(0 : K), 0, 0, 1; 0, 0, -1, 0; 0, 1, 0, 0; -1, 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J, d, S, diagonal_mul]

private theorem J_neg : J * -J = 1 := by
  rw [J_explicit]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]

private theorem J_skew : Jᵀ = -J := by
  rw [J_explicit]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem reverse_dual {X Y : Mat} (h : Y * J * Xᵀ = J) : X * J * Yᵀ = J := by
  have he := congrArg Matrix.transpose h
  rwa [transpose_mul, transpose_mul, transpose_transpose, ← mul_assoc, J_skew,
    mul_neg, neg_mul, neg_inj] at he

private theorem dual_unique (x : Geom C.L.group) {Y : Mat} (hy : Y * J * (C.m x)ᵀ = J) :
    Y = J * (C.m x⁻¹)ᵀ * -J := by
  have he := congrArg (fun W : Mat => W * (C.m x⁻¹)ᵀ * -J) hy
  rwa [mul_assoc (Y * J), ← transpose_mul, ← map_mul, inv_mul_cancel, map_one,
    transpose_one, mul_one, mul_assoc, J_neg, mul_one] at he

private theorem pinned (x : Geom C.L.group) : C.m (geomAut C.L.twist x) * J * (C.m x)ᵀ = J :=
  C.pinned x

private theorem vanish_dual (X : Mat) (i j : Fin 4) (h : X j.rev i.rev = 0) :
    (J * Xᵀ * -J) i j = 0 := by
  rw [J_explicit]
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> simp [Fin.rev] at h ⊢ <;> exact h

private theorem twist_stable (p : Mat → Prop) (hinv : ∀ x, p (C.m x) → p (C.m x⁻¹))
    (hdual : ∀ X, p X → p (J * Xᵀ * -J)) (x : Geom C.L.group) :
    p (C.m (geomAut C.L.twist x)) ↔ p (C.m x) := by
  constructor
  · intro h
    rw [dual_unique C _ (reverse_dual (pinned C x))]
    exact hdual _ (hinv _ h)
  · intro h
    rw [dual_unique C x (pinned C x)]
    exact hdual _ (hinv _ h)

private theorem gal_outer (ht : UnitaryTransportStatement) (σ : Gal ℚ) (hσ : outer C.a σ)
    (x : Geom C.L.group) : C.m (geomAut C.L.twist (σ • x)) = (C.m x).map σ := by
  rw [dual_unique C _ (pinned C _), ← dual_unique C (σ • x)
    (reverse_dual ((((ht.2 C).2 σ).1 x).2 hσ))]

/-- A matrix zero pattern stable under antidiagonal reflection gives both
geometric preservation and Galois stability for the corresponding subgroup. -/
private theorem stable (ht : UnitaryTransportStatement)
    {H : GroupScheme (Spec k₀)} [Smooth H.X.hom] (i : H ⟶ overClosure C.L.group)
    (hi : IsClosedSubgroup i) (r : Fin 4 → Fin 4 → Prop)
    (hr : ∀ a b, r a b → r b.rev a.rev)
    (hm : ∀ y : rationalPoints (overClosure C.L.group),
      y ∈ (SubgroupFunctor.range i).carrier pt ↔
        ∀ a b, r a b → C.m (geomEquiv C.L.group y) a b = 0) :
    SubgroupFunctor.range (i ≫ (C.L.actionAt 1).hom) = SubgroupFunctor.range i ∧
    ∀ (σ : Gal ℚ) x, (∀ a b, r a b → C.m (σ • x) a b = 0) ↔
      ∀ a b, r a b → C.m x a b = 0 := by
  let p : Mat → Prop := fun X => ∀ a b, r a b → X a b = 0
  have hinv (x : Geom C.L.group) (hx : p (C.m x)) : p (C.m x⁻¹) := by
    obtain ⟨y, rfl⟩ := (geomEquiv C.L.group).surjective x
    rw [← map_inv]
    exact (hm _).mp (Subgroup.inv_mem _ ((hm _).mpr hx))
  have hs := twist_stable C p hinv
    (fun X hx a b hab => vanish_dual X a b (hx _ _ (hr a b hab)))
  constructor
  · let e := C.L.actionAt 1
    have he : e.hom = C.L.twistClosure.hom := by
      simp only [e, QuasiSplitChart.actionAt, Endoscopy.SimultaneousTransfer.adjointAt,
        Iso.trans_hom, map_one, innerIso_one_hom, Category.comp_id]
    have h₁ : (SubgroupFunctor.range (i ≫ e.hom)).IsRepresentedBy (i ≫ e.hom) :=
      ⟨(hi.comp_iso e).mono_overHom, rfl⟩
    have h₂ : (SubgroupFunctor.range i).IsRepresentedBy i := ⟨hi.mono_overHom, rfl⟩
    apply (h₁.eq_iff_algClosed_points_of_smooth h₂ (hi.comp_iso e) hi).mpr
    apply Subgroup.ext
    intro y
    rw [MaximalTorusParameterExistence.mem_range_comp_iso_iff i e, hm, hm]
    have heq : geomAut C.L.twist (geomEquiv C.L.group (y ≫ e.inv.hom.hom)) =
        geomEquiv C.L.group y := by
      change geomEquiv C.L.group (rationalPoints.map C.L.twistClosure.hom
        ((geomEquiv C.L.group).symm _)) = _
      rw [MulEquiv.symm_apply_apply, ← he]
      exact congrArg (geomEquiv C.L.group) ((rationalPoints.mapEquiv e).apply_symm_apply y)
    exact (hs _).symm.trans (by rw [heq])
  · intro σ x
    have hmap : p ((C.m x).map σ) ↔ p (C.m x) := by
      simp only [p, Matrix.map_apply, map_eq_zero_iff σ σ.injective]
    change p (C.m (σ • x)) ↔ p (C.m x)
    by_cases h : outer C.a σ
    · rw [← hs (σ • x), gal_outer C ht σ h, hmap]
    · rw [((((ht.2 C).2 σ).1 x).1 h), hmap]

open SpecialLinear.FinSucc in
private theorem pair (ht : UnitaryTransportStatement) :
    ∃ Q : C.L.PreservedPair 1,
      (∀ y : rationalPoints (overClosure C.L.group),
        y ∈ (SubgroupFunctor.range Q.t).carrier pt ↔ Diag (C.m (geomEquiv C.L.group y))) ∧
      (∀ y : rationalPoints (overClosure C.L.group),
        y ∈ (SubgroupFunctor.range Q.b).carrier pt ↔ Upper (C.m (geomEquiv C.L.group y))) ∧
      (∀ (σ : Gal ℚ) x, Diag (C.m (σ • x)) ↔ Diag (C.m x)) ∧
      ∀ (σ : Gal ℚ) x, Upper (C.m (σ • x)) ↔ Upper (C.m x) := by
  let e := C.D.groupIso.symm ≪≫ C.e
  let t := diagonalTorus 3 k₀ ≫ e.inv
  have hm := (isMaximalTorus_diagonalTorus 3 K).comp_iso e.symm
  have := hm.1.smooth
  have hdiag (y : rationalPoints (overClosure C.L.group)) :
      y ∈ (SubgroupFunctor.range t).carrier pt ↔ Diag (C.m (geomEquiv C.L.group y)) := by
    rw [matrix_chart, ← torus_mem]
    exact MaximalTorusParameterExistence.mem_range_comp_iso_iff _ e.symm y
  obtain ⟨B, b, hb, hup⟩ := upper_borel K
  have := hb.smooth
  have hupper (y : rationalPoints (overClosure C.L.group)) :
      y ∈ (SubgroupFunctor.range (b ≫ e.inv)).carrier pt ↔ Upper (C.m (geomEquiv C.L.group y)) := by
    rw [matrix_chart, Upper, ← hup]
    exact MaximalTorusParameterExistence.mem_range_comp_iso_iff _ e.symm y
  have hbc := (hb.comp_iso e.symm).isClosedSubgroup
  have : Mono (b ≫ e.inv).hom.hom := hbc.mono_overHom
  have hp : IsBorelPair (b ≫ e.inv) t := by
    refine ⟨hb.comp_iso e.symm, hm, EndoscopicTorus.exists_lift_of_range_le _ _ ?_⟩
    have ht' : (SubgroupFunctor.range t).IsRepresentedBy t := ⟨hm.2.1.mono_overHom, rfl⟩
    have hb' : (SubgroupFunctor.range (b ≫ e.inv)).IsRepresentedBy (b ≫ e.inv) :=
      ⟨hbc.mono_overHom, rfl⟩
    apply (ht'.le_iff_algClosed_points_of_smooth hb' hbc).mpr
    exact fun y hy => (hupper y).mpr (fun i j hij => (hdiag y).mp hy i j hij.ne')
  obtain ⟨hbθ, hbσ⟩ := stable C ht _ hbc (fun i j => j < i)
    (fun _ _ h => Fin.rev_lt_rev.mpr h) hupper
  obtain ⟨htθ, htσ⟩ := stable C ht t hm.2.1 (fun i j => i ≠ j)
    (fun _ _ h => Fin.rev_injective.ne h.symm) hdiag
  exact ⟨⟨B, _, b ≫ e.inv, t, hp, hbθ, htθ⟩, hdiag, hupper, htσ, hbσ⟩

/-- Descend the torus in the preserved pair, keeping the given geometric Borel. -/
private theorem frame (ht : UnitaryTransportStatement) :
    ∃ A : MW.Frame C.L, (∀ x, x ∈ A.T.incl.range ↔ Diag (C.m x)) ∧
      ∀ x, x ∈ MW.borel A.P ↔ Upper (C.m x) := by
  obtain ⟨Q, hdiag, hup, htσ, hbσ⟩ := pair C ht
  have hm := Q.pair.2.1
  have := C.L.quasiSplit.isConnectedReductive.isAffineHom
  have := hm.1.smooth
  have : IsReduced Q.torus.toGrp.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _ Q.torus.toGrp.X.hom
  have h (σ : Gal ℚ) (x : rationalPoints (overClosure C.L.group))
      (hx : x ∈ (SubgroupFunctor.range Q.t).carrier pt) :
      GaloisPointComparison.rationalConjugate ℚ K C.L.group σ x ∈
        (SubgroupFunctor.range Q.t).carrier pt := by
    have he : geomEquiv C.L.group (GaloisPointComparison.rationalConjugate ℚ K C.L.group σ x) =
        σ • geomEquiv C.L.group x :=
      GaloisPointComparison.baseChangeCoeffEquiv_rationalConjugate ℚ K C.L.group σ x
    rw [hdiag, he, htσ]
    exact (hdiag x).mp hx
  have hd := GroupScheme.Descent.GaloisInvariantClosedSubgroup.overlap_range_eq hm.2.1
    (GroupScheme.Descent.GaloisInvariantClosedSubgroup.range_radicalGaloisHom_eq_of_points hm.2.1 h)
  obtain ⟨U, i, e, hi, _, he⟩ := hm.exists_descent_of_overlap_range_eq hd
  have eq : SubgroupFunctor.range ((GroupScheme.baseChange (toAlgebraicClosure ℚ)).map i) =
      SubgroupFunctor.range Q.t := by
    change (GroupScheme.baseChange (toAlgebraicClosure ℚ)).map i = e.hom ≫ Q.t at he
    rw [he, SubgroupFunctor.range_iso_comp]
  obtain ⟨T, hT⟩ := endoscopicTorusModel C.L U i ⟨hi, Q, eq⟩
  have hr : T.incl.range = C.L.pairTorus 1 Q := by
    apply MW.Splitting.range_eq
    rw [EndoscopicTorus.geomT, ← SubgroupFunctor.range_baseChange, hT,
      SubgroupFunctor.range_baseChange]
    exact eq
  have hB (x : Geom C.L.group) : x ∈ MW.borel Q ↔ Upper (C.m x) := by
    obtain ⟨y, rfl⟩ := (geomEquiv C.L.group).surjective x
    rw [MW.Splitting.borel_mem, hup]
  obtain ⟨g'⟩ := T.nonempty_geom
  have hw := T.weylProperties T.geometric g'.orbitProperties
  have hl (w : MulAut T.Target) (hw' : w ∈ T.weyl) :
      ∃ n, T.Carries T n w ∧ geomAut C.L.twist n = n := by
    obtain ⟨x, hx⟩ := hw'
    obtain ⟨b, hb⟩ := AmbientTori.fixed_transporter T.geometric T.geometric x w hx
    exact ⟨_, hx.trans ((hw.2 _).mpr ⟨b, rfl⟩), hb⟩
  refine ⟨⟨T, T.geometric, hw, Q, hr, fun σ x => by rw [hB, hB, hbσ], hl⟩, ?_, hB⟩
  intro x
  obtain ⟨y, rfl⟩ := (geomEquiv C.L.group).surjective x
  change geomEquiv C.L.group y ∈ T.incl.range ↔ _
  rw [hr, ← hdiag]
  constructor
  · rintro ⟨z, hz, he'⟩
    exact (geomEquiv C.L.group).injective he' ▸ hz
  · exact fun hy => ⟨y, hy, rfl⟩

section Products

variable (A : MW.Frame C.L) (H : ∀ x, x ∈ A.T.incl.range ↔ Diag (C.m x))

include H in
private theorem exists_diag (u : Fin 4 → Kˣ) (hu : ∏ i, u i = 1) :
    ∃ t, C.m (A.T.incl t) = diagonal (fun i => (u i : K)) := by
  obtain ⟨x, hx⟩ := m_surj C (X := diagonal (fun i => (u i : K))) (by
    rw [det_diagonal, ← Units.coe_prod, hu, Units.val_one])
  have hm : x ∈ A.T.incl.range := by
    rw [H, hx]
    exact fun _ _ hij => diagonal_apply_ne _ hij
  obtain ⟨t, rfl⟩ := hm
  exact ⟨t, hx⟩

private def entry (i : Fin 4) : A.T.Points →* Kˣ :=
  MonoidHom.toHomUnits {
    toFun := fun t => C.m (A.T.incl t) i i
    map_one' := by simp
    map_mul' := by
      intro t s
      have hd := (H _).mp (show A.T.incl t ∈ A.T.incl.range from ⟨_, rfl⟩)
      rw [map_mul, map_mul, diag_eq hd, diagonal_mul, diagonal_apply_eq] }

local notation "χ" => entry C A H

private theorem entries (t : A.T.Points) :
    C.m (A.T.incl t) = diagonal (fun i => (χ i t : K)) :=
  diag_eq ((H _).mp ⟨t, rfl⟩)

private theorem det_entries (t : A.T.Points) :
    χ 0 t * (χ 1 t * (χ 2 t * χ 3 t)) = 1 := by
  have hd := m_det C (A.T.incl t)
  rw [entries C A H, det_diagonal, ← Units.coe_prod] at hd
  have he : ∏ i, χ i t = 1 := Units.ext hd
  simp only [Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.prod_empty, mul_one] at he
  exact he

private theorem twist_entry (t : A.T.Points) (i : Fin 4) :
    χ i (A.T.twist t) = (χ i.rev t)⁻¹ := by
  have he := pinned C (A.T.incl t)
  rw [← A.geometric.2.2.1, entries C A H, entries C A H, diagonal_transpose] at he
  have hi := congrFun (congrFun he i) i.rev
  rw [mul_diagonal, diagonal_mul] at hi
  have hj : J i i.rev ≠ 0 := by
    rw [J_explicit]
    fin_cases i <;> simp [Fin.rev]
  apply eq_inv_of_mul_eq_one_left
  apply Units.ext
  rw [Units.val_mul, Units.val_one]
  apply mul_right_cancel₀ hj
  rw [one_mul, mul_assoc, mul_comm _ (J i i.rev), ← mul_assoc]
  exact hi

private theorem entries_ext {t s : A.T.Points} (h : ∀ i, χ i t = χ i s) : t = s := by
  apply A.geometric.1
  apply m_inj C
  rw [entries C A H, entries C A H]
  exact congrArg diagonal (funext fun i => congrArg Units.val (h i))

private theorem realize (u : Fin 4 → Kˣ) (hu : ∏ i, u i = 1) :
    ∃ t, ∀ i, χ i t = u i := by
  obtain ⟨t, ht⟩ := exists_diag C A H u hu
  rw [entries C A H] at ht
  exact ⟨t, fun i => Units.ext (congrFun (diagonal_injective ht) i)⟩

private def products : A.T.Points →* Kˣ × Kˣ :=
  (χ 0 * χ 1).prod (χ 0 * χ 2)

private theorem onto : Function.Surjective (products C A H) := by
  rintro ⟨a, b⟩
  obtain ⟨t, ht⟩ := realize C A H ![1, a, b, (a*b)⁻¹] (by
    simp [Fin.prod_univ_succ, ← mul_assoc])
  refine ⟨t, ?_⟩
  change (χ 0 t * χ 1 t, χ 0 t * χ 2 t) = _
  simp [ht]

private theorem products_twist (t : A.T.Points) :
    products C A H (A.T.twist t) = products C A H t := by
  have hd := det_entries C A H t
  apply Prod.ext
  · change χ 0 (A.T.twist t) * χ 1 (A.T.twist t) = χ 0 t * χ 1 t
    rw [twist_entry, twist_entry]
    change (χ 3 t)⁻¹ * (χ 2 t)⁻¹ = _
    rw [← _root_.mul_inv_rev]
    exact (eq_inv_of_mul_eq_one_left (by rw [mul_assoc]; exact hd)).symm
  · change χ 0 (A.T.twist t) * χ 2 (A.T.twist t) = χ 0 t * χ 2 t
    rw [twist_entry, twist_entry]
    change (χ 3 t)⁻¹ * (χ 1 t)⁻¹ = _
    rw [← _root_.mul_inv_rev]
    exact (eq_inv_of_mul_eq_one_left (by rw [mul_assoc, mul_left_comm (χ 2 t)]; exact hd)).symm

private theorem ker : A.T.conorm.ker = (products C A H).ker := by
  apply Subgroup.ext
  intro t
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, A.T.conorm_one_iff A.geometric]
  constructor
  · rintro ⟨s, rfl⟩
    rw [map_mul, map_inv, products_twist, mul_inv_cancel]
  · intro h
    have h₁ : χ 1 t = (χ 0 t)⁻¹ := eq_inv_of_mul_eq_one_right (congrArg Prod.fst h)
    have h₂ : χ 2 t = (χ 0 t)⁻¹ := eq_inv_of_mul_eq_one_right (congrArg Prod.snd h)
    have h₃ := det_entries C A H t
    rw [h₁, mul_inv_cancel_left, h₂, inv_mul_eq_one] at h₃
    obtain ⟨s, hs⟩ := realize C A H ![χ 0 t, (χ 0 t)⁻¹, 1, 1] (by simp [Fin.prod_univ_succ])
    refine ⟨s, entries_ext C A H (fun i => ?_)⟩
    rw [map_mul, map_inv, twist_entry, inv_inv, hs, hs]
    fin_cases i <;> simp [Fin.rev, h₁, h₂, ← h₃]

private theorem diagonal_frame (ht : UnitaryTransportStatement) : Nonempty (Diagonal C) := by
  obtain ⟨A, hT, hB⟩ := frame C ht
  let e := (QuotientGroup.quotientMulEquivOfEq (ker C A hT)).trans
    (QuotientGroup.quotientKerEquivOfSurjective (products C A hT) (onto C A hT))
  let f := A.T.conormEquiv A.geometric
  refine ⟨⟨A, hT, hB, f.symm.trans e, fun t => ?_⟩⟩
  have he : (f.symm.trans e) (A.T.conorm t) = products C A hT t := by
    change e (f.symm (f (QuotientGroup.mk t))) = _
    rw [MulEquiv.symm_apply_apply]
    rfl
  rw [he]
  exact ⟨rfl, rfl⟩

end Products
end FrameProof

namespace Diagonal
open FrameProof
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {C : Chart} (F : Diagonal C)

/-- Every determinant-one diagonal matrix comes from the framed torus. -/
theorem exists_t (u : Fin 4 → Kˣ) (h : ∏ i, u i = 1) :
    ∃ t, C.m (F.A.T.incl t) = diagonal (fun i => (u i : K)) :=
  exists_diag C F.A F.torus u h

/-- Evaluate the conorm on diagonal entries given as units. -/
theorem ab_of_diag (u : Fin 4 → Kˣ) {t : F.A.T.Points}
    (ht : C.m (F.A.T.incl t) = diagonal (fun i => (u i : K))) :
    F.ab (F.A.T.conorm t) = (u 0 * u 1, u 0 * u 2) := by
  obtain ⟨h₁, h₂⟩ := F.products t
  rw [ht, diagonal_apply_eq, diagonal_apply_eq] at h₁ h₂
  exact Prod.ext (Units.ext h₁) (Units.ext h₂)

/-- On the fixed torus the product coordinates become product and ratio. -/
theorem exists_fixed (t u : Kˣ) :
    ∃ x, F.A.T.twist x = x ∧
      C.m (F.A.T.incl x) = diagonal ![(t : K), (u : K), ↑(u⁻¹), ↑(t⁻¹)] ∧
      F.ab (F.A.T.conorm x) = (t * u, t / u) := by
  let v := ![t, u, u⁻¹, t⁻¹]
  obtain ⟨x, hx⟩ := F.exists_t v (by simp [v, Fin.prod_univ_succ])
  refine ⟨x, ?_, ?_, ?_⟩
  · rw [entries C F.A F.torus] at hx
    have h (i : Fin 4) : entry C F.A F.torus i x = v i :=
      Units.ext (congrFun (diagonal_injective hx) i)
    apply entries_ext C F.A F.torus
    intro i
    rw [twist_entry, h, h]
    fin_cases i <;> simp [v, Fin.rev]
  · rw [hx]
    congr 1
    funext i
    fin_cases i <;> rfl
  · rw [F.ab_of_diag v hx, div_eq_mul_inv]
    rfl

private theorem represents_mu (ht : UnitaryTransportStatement)
    (x : Geom C.L.group) (hx : C.m x = g C.a) : F.A.T.Represents (C.q x) F.mu := by
  obtain ⟨y, hy, hq⟩ := (ht.2 C).1
  obtain rfl := m_inj C (hy.trans hx.symm)
  have hm : C.q y ∈ F.A.T.incl.range := by
    rw [F.torus, hq]
    exact fun _ _ hij => diagonal_apply_ne _ hij
  obtain ⟨t, h⟩ := hm
  refine ⟨t, h, F.ab.injective ?_⟩
  rw [mu, MulEquiv.apply_symm_apply]
  have hp := F.products t
  rw [h, hq] at hp
  apply Prod.ext
  · apply Units.ext
    simpa [d] using hp.1
  · apply Units.ext
    simpa [d] using hp.2

private theorem linear (ht : UnitaryTransportStatement) (σ : Gal ℚ) (y : F.A.T.Target) :
    F.ab (σ • y) = (onUnit σ (F.ab y).1, onUnit σ (F.ab y).2) := by
  obtain ⟨t, rfl⟩ := F.A.geometric.2.2.2.2.1 y
  obtain ⟨s, hs, hm⟩ : ∃ s, F.A.T.conorm s = σ • F.A.T.conorm t ∧
      C.m (F.A.T.incl s) = (C.m (F.A.T.incl t)).map σ := by
    by_cases h : outer C.a σ
    · refine ⟨F.A.T.twist (σ • t), ?_, ?_⟩
      · rw [F.A.T.conorm_twist F.A.geometric, F.A.T.conorm_smul]
      · rw [F.A.geometric.2.2.1, F.A.T.incl_smul, gal_outer C ht σ h]
    · refine ⟨σ • t, F.A.T.conorm_smul σ t, ?_⟩
      rw [F.A.T.incl_smul]
      exact ((((ht.2 C).2 σ).1 _).1 h)
  rw [← hs]
  obtain ⟨hs₁, hs₂⟩ := F.products s
  obtain ⟨ht₁, ht₂⟩ := F.products t
  apply Prod.ext
  · apply Units.ext
    change _ = σ ((F.ab (F.A.T.conorm t)).1 : K)
    rw [hs₁, ht₁, hm, map_mul, Matrix.map_apply, Matrix.map_apply]
  · apply Units.ext
    change _ = σ ((F.ab (F.A.T.conorm t)).2 : K)
    rw [hs₂, ht₂, hm, map_mul, Matrix.map_apply, Matrix.map_apply]

open Classical in
private theorem central (ht : UnitaryTransportStatement) (σ : Gal ℚ) :
    F.ab (F.A.T.centralTwist C.D σ) = if outer C.a σ then (-1, -1) else 1 := by
  obtain ⟨x, hx, he⟩ := F.A.T.centralTwist_represents C.D F.A.geometric σ
  rw [← he]
  obtain ⟨hz, hsq⟩ := (((ht.2 C).2 σ).2)
  obtain ⟨h₁, h₂⟩ := F.products x
  simp only [hx, hz, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    ← sq, hsq] at h₁ h₂
  split_ifs at h₁ h₂ ⊢ <;> exact Prod.ext (Units.ext h₁) (Units.ext h₂)

end Diagonal
end UnitaryOrbit

open UnitaryOrbit

/-- The pinned diagonal frame exists, and in every such frame the two products
describe the transported point, the Galois action and the central translation. -/
theorem unitaryFrame : UnitaryFrameStatement := by
  have ht : UnitaryTransportStatement := unitaryTransport
  intro C
  refine ⟨FrameProof.diagonal_frame C ht, fun F => ⟨F.represents_mu ht, fun σ => ?_⟩⟩
  exact ⟨F.linear ht σ, F.central ht σ⟩

end Langlands.Stabilization.Descent
