import Langlands.BaseChange.Unitary.UnramifiedSimilitude
import Langlands.Group.GL.DiagonalLevi
import Langlands.Group.GL.OppositeBlocks
import Langlands.Group.GL.ParabolicQuotient
import Langlands.Group.GL.ReverseBlocks
import Langlands.Group.GL.TriangularParabolic
import Langlands.Representation.Hecke.TestFunction
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar

/-! # The normalized Satake transform in similitude coordinates -/

noncomputable section

set_option autoImplicit false

open Langlands.Shimura Topology MeasureTheory
open Langlands.HarmonicAnalysis (SchwartzBruhat)
open scoped NNReal

namespace Langlands.BaseChange.Unitary

open GeneralLinear (BlockShape)

/-- A standard Levi in antidiagonal coordinates uses consecutive blocks in each coefficient
factor. The shape on the conjugate factor is the reversed shape. -/
structure StandardLeviShape {n : ℕ} (D : UnramifiedUnitaryDatum n) where
  blocks : D.W → BlockShape n
  reverseBlocks (w : D.W) : blocks (D.bar w) = (blocks w).reverse

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

/-- The ambient matrix with entries in the coefficient product. -/
def linearMatrix : C.G →* GeneralLinear n C.M :=
  (Units.map C.unitary.matrixCoordinates.symm.toMonoidHom).comp C.matrixUnit

@[simp] theorem linearMatrix_apply (x : C.G) (i j : Fin n) (k : C.unitary.W) :
    C.linearMatrix x i j k = (C.matrixUnit x).val k i j := rfl

@[fun_prop] theorem continuous_linearMatrix : Continuous C.linearMatrix :=
  (C.unitary.matrixCoordinatesHomeomorph.symm.continuous.units_map _).comp C.continuous_matrixUnit

/-- The upper triangular Borel of the similitude group. -/
def B : Subgroup C.G := (GeneralLinear.upperTriangularSubgroup n C.M).comap C.linearMatrix

/-- The upper unitriangular radical of the Borel. -/
def N : Subgroup C.G := (GeneralLinear.upperUnipotent n C.M).comap C.linearMatrix

/-- The group of diagonal similitudes. -/
def T : Subgroup C.G := ((BlockShape.singletons n).leviSubgroup C.M).comap C.linearMatrix

/-- The standard Levi is the subgroup of similitudes that are block diagonal in each factor. -/
def standardLevi (P : StandardLeviShape C.unitary) : Subgroup C.G :=
  (Subgroup.pi Set.univ (fun w => (P.blocks w).leviSubgroup (C.unitary.B w))).comap
    (MulEquiv.piUnits.toMonoidHom.comp C.matrixUnit)

theorem mem_standardLevi_iff (P : StandardLeviShape C.unitary) (g : C.G) :
    g ∈ C.standardLevi P ↔
      ∀ w, MulEquiv.piUnits (C.matrixUnit g) w ∈ (P.blocks w).leviSubgroup (C.unitary.B w) := by
  simp [standardLevi, Subgroup.mem_pi]

private theorem diag_mem_levi (g : GeneralLinear n C.M) :
    g ∈ (BlockShape.singletons n).leviSubgroup C.M ↔
      Matrix.IsDiag (g : Matrix (Fin n) (Fin n) C.M) := by
  constructor
  · rintro ⟨m, rfl⟩
    intro i j hij
    have h := (BlockShape.singletons n).leviEmbedding_apply_ne C.M m (i := i) (j := j) 0 0 hij
    rwa [BlockShape.singletons_index, BlockShape.singletons_index] at h
  · intro hg
    have hunit (i : Fin n) : IsUnit (g i i) := by
      refine ⟨⟨g i i, (g⁻¹) i i, ?_, ?_⟩, rfl⟩
      · have he := congrArg (fun A : Matrix (Fin n) (Fin n) C.M => A i i) g.val_inv
        rwa [← hg.diagonal_diag, Matrix.diagonal_mul, Matrix.one_apply_eq] at he
      · have he := congrArg (fun A : Matrix (Fin n) (Fin n) C.M => A i i) g.inv_val
        rwa [← hg.diagonal_diag, Matrix.mul_diagonal, Matrix.one_apply_eq] at he
    choose a ha using hunit
    refine ⟨BlockShape.singletonLevi C.M a, Units.ext ?_⟩
    rw [BlockShape.leviEmbedding_singletonLevi_val, ← hg.diagonal_diag]
    exact congrArg Matrix.diagonal (funext ha)

theorem mem_T_iff (g : C.G) :
    g ∈ C.T ↔ Matrix.IsDiag (C.linearMatrix g : Matrix (Fin n) (Fin n) C.M) :=
  C.diag_mem_levi _

private theorem adjoint_apply (A : C.unitary.R) (w : C.unitary.W) (i j : Fin n) :
    C.adjoint A w i j = C.unitary.c w (A (C.unitary.bar w) j.rev i.rev) := by
  let J := C.unitary.form w
  have hJ (a b : Fin n) : J.val a b = if a.rev = b then 1 else 0 := C.standardForm w a b
  have hleft (X : Matrix (Fin n) (Fin n) (C.unitary.B w)) (a b : Fin n) :
      (J.val * X) a b = X a.rev b := by
    rw [Matrix.mul_apply, Fintype.sum_eq_single a.rev]
    · rw [hJ, ite_eq_left rfl, one_mul]
    · intro k hk
      rw [hJ, ite_eq_right (Ne.symm hk), zero_mul]
  have hright (X : Matrix (Fin n) (Fin n) (C.unitary.B w)) (a b : Fin n) :
      (X * J.val) a b = X a b.rev := by
    rw [Matrix.mul_apply, Fintype.sum_eq_single b.rev]
    · rw [hJ, Fin.rev_rev, ite_eq_left rfl, mul_one]
    · intro k hk
      have hkb : k.rev ≠ b := fun he => hk (by rw [← he, Fin.rev_rev])
      rw [hJ, ite_eq_right hkb, mul_zero]
  have hsq : J * J = 1 := by
    apply Units.ext
    ext a b
    change (J.val * J.val) a b = (1 : Matrix _ _ (C.unitary.B w)) a b
    rw [hleft, hJ, Fin.rev_rev, Matrix.one_apply]
  have hinv : (J⁻¹).val = J.val := by
    have he : J⁻¹ = J := by
      calc
        J⁻¹ = J⁻¹ * (J * J) := by rw [hsq, mul_one]
        _ = J := by rw [← mul_assoc, inv_mul_cancel, one_mul]
    exact congrArg Units.val he
  change ((J.val * C.unitary.conjugateTranspose A w) * (J⁻¹).val) i j = _
  rw [hinv, hright, hleft, C.unitary.conjugateTranspose_apply]

private theorem upper_mul_diag {R : Type*} [CommRing R] {A E : Matrix (Fin n) (Fin n) R}
    (hA : A.IsUpperTriangular) (hE : E.IsUpperTriangular) (i : Fin n) :
    (A * E) i i = A i i * E i i := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single i]
  intro j hj
  rcases lt_or_gt_of_ne hj with hj | hj
  · rw [hA hj, zero_mul]
  · rw [hE hj, mul_zero]

/-- An upper triangular similitude is a diagonal similitude times an upper unitriangular one. -/
theorem mem_B_iff (g : C.G) : g ∈ C.B ↔ ∃ t : C.T, ∃ u : C.N, t.val * u.val = g := by
  constructor
  · intro hg
    let P := BlockShape.singletons n
    let p : P.parabolic C.M := ⟨C.linearMatrix g, (P.upperTriangularSubgroup_le_parabolic C.M) hg⟩
    let m := P.leviProjection C.M p
    let d := P.leviInParabolic C.M m
    let y : C.H := Units.map C.unitary.matrixCoordinates.toMonoidHom d.val
    have hdiag : Matrix.IsDiag (d.val : Matrix (Fin n) (Fin n) C.M) :=
      (C.diag_mem_levi d.val).mp ⟨m, rfl⟩
    have hy (w : C.unitary.W) (i j : Fin n) : y.val w i j = d.val i j w := rfl
    have hd (i : Fin n) : d.val i i = C.linearMatrix g i i := by
      have he := P.leviEmbedding_apply_same C.M m i 0 0
      change (BlockShape.singletons n).leviEmbedding C.M m
        ((BlockShape.singletons n).index i 0) ((BlockShape.singletons n).index i 0) = _ at he
      rw [BlockShape.singletons_index] at he
      change d.val i i = _
      rw [show d.val i i = m i 0 0 from he]
      change (BlockShape.singletons n).leviProjection C.M p i 0 0 = _
      rw [BlockShape.leviProjection_apply, BlockShape.singletons_index]
    have hyDiag (w : C.unitary.W) : Matrix.IsDiag (y.val w) := by
      intro i j hij
      rw [hy, hdiag hij]
      rfl
    have hyAdj (w : C.unitary.W) : Matrix.IsDiag (C.adjoint y.val w) := by
      intro i j hij
      rw [C.adjoint_apply, hyDiag _ (fun h => hij (Fin.rev_injective h.symm)), map_zero]
    have hgTri (w : C.unitary.W) : Matrix.IsUpperTriangular ((C.matrixUnit g).val w) := by
      intro i j hij
      exact congrFun (hg hij) w
    have hgAdj (w : C.unitary.W) : Matrix.IsUpperTriangular (C.adjoint (C.matrixUnit g).val w) := by
      intro i j hij
      have hrev : (C.matrixUnit g).val (C.unitary.bar w) j.rev i.rev = 0 :=
        hgTri _ (Fin.rev_lt_rev.mpr (show j < i from hij))
      rw [C.adjoint_apply, hrev, map_zero]
    have hν :
        (C.matrixUnit g).val * C.adjoint (C.matrixUnit g).val = C.scalarMatrix (C.multiplier g) :=
      (C.adjoint.mem_similitudes_iff g.val).mp g.property
    have hyν : y.val * C.adjoint y.val = C.scalarMatrix (C.multiplier g) := by
      funext w
      ext i j
      change (y.val w * C.adjoint y.val w) i j = C.scalarMatrix (C.multiplier g) w i j
      rw [← (hyDiag w).diagonal_diag, ← (hyAdj w).diagonal_diag, Matrix.diagonal_mul_diagonal]
      by_cases hij : i = j
      · subst j
        rw [Matrix.diagonal_apply_eq]
        change y.val w i i * C.adjoint y.val w i i = _
        rw [C.adjoint_apply, hy w, hd, hy (C.unitary.bar w), hd]
        have he := congrArg (fun A : C.unitary.R => A w i i) hν
        change ((C.matrixUnit g).val w * C.adjoint (C.matrixUnit g).val w) i i = _ at he
        rw [upper_mul_diag (hgTri w) (hgAdj w), C.adjoint_apply] at he
        exact he
      · rw [Matrix.diagonal_apply_ne _ hij, C.scalarMatrix_apply, ite_eq_right hij]
    let t : C.G := ⟨(y, C.multiplier g), (C.adjoint.mem_similitudes_iff _).mpr hyν⟩
    have ht : C.linearMatrix t = d.val := by
      apply Units.ext
      ext i j w
      exact hy w i j
    have htT : t ∈ C.T := by
      change C.linearMatrix t ∈ (BlockShape.singletons n).leviSubgroup C.M
      rw [ht]
      exact ⟨m, rfl⟩
    have hrad : d⁻¹ * p ∈ P.unipotentRadical C.M := by
      change P.leviProjection C.M (d⁻¹ * p) = 1
      rw [map_mul, map_inv, P.leviProjection_section, inv_mul_cancel]
    have hu : t⁻¹ * g ∈ C.N := by
      change C.linearMatrix (t⁻¹ * g) ∈ GeneralLinear.upperUnipotent n C.M
      rw [map_mul, map_inv, ht]
      exact (BlockShape.singletons_mem_unipotentRadical_iff (n := n) C.M _).mp hrad
    exact ⟨⟨t, htT⟩, ⟨t⁻¹ * g, hu⟩, mul_inv_cancel_left t g⟩
  · rintro ⟨t, u, rfl⟩
    have ht := (C.mem_T_iff _).mp t.property
    have hu : (C.linearMatrix u.val : Matrix (Fin n) (Fin n) C.M).IsUpperTriangular :=
      (show C.linearMatrix u.val ∈ GeneralLinear.upperUnipotent n C.M from u.property).1
    change (C.linearMatrix (t.val * u.val) : Matrix (Fin n) (Fin n) C.M).IsUpperTriangular
    rw [map_mul]
    exact (show Matrix.IsUpperTriangular _ from fun _ _ h => ht (Ne.symm h.ne)).mul hu

private theorem isClosed_T : IsClosed (C.T : Set C.G) :=
  ((BlockShape.singletons n).isClosed_leviSubgroup C.M).preimage C.continuous_linearMatrix

private theorem isClosed_N : IsClosed (C.N : Set C.G) :=
  GeneralLinear.UpperUnipotent.isClosed.preimage C.continuous_linearMatrix

private theorem conj_mem_N (t : C.T) {u : C.G} (hu : u ∈ C.N) :
    t.val * u * t.val⁻¹ ∈ C.N := by
  let P := BlockShape.singletons n
  obtain ⟨m, hm⟩ : C.linearMatrix t.val ∈ P.leviSubgroup C.M := t.property
  change C.linearMatrix u ∈ GeneralLinear.upperUnipotent n C.M at hu
  change C.linearMatrix (t.val * u * t.val⁻¹) ∈ GeneralLinear.upperUnipotent n C.M
  rw [← BlockShape.singletons_unipotentSubgroup (n := n) C.M, map_mul, map_mul, map_inv, ← hm]
  apply P.levi_conj_mem_unipotentSubgroup C.M m
  change C.linearMatrix u ∈ (BlockShape.singletons n).unipotentSubgroup C.M
  rwa [BlockShape.singletons_unipotentSubgroup]

open TopologicalSpace in
private def positiveCompactOfLevel {G : Type*} [Group G] [TopologicalSpace G]
    (K : CompactOpenLevel G) : PositiveCompacts G where
  carrier := K.subgroup
  isCompact' := K.isCompact
  interior_nonempty' := by
    change (interior (K.openSubgroup : Set G)).Nonempty
    rw [K.openSubgroup.isOpen.interior_eq]
    exact ⟨1, K.subgroup.one_mem⟩

private def restrictLevel {G : Type*} [Group G] [TopologicalSpace G]
    (K : CompactOpenLevel G) (H : Subgroup G) (hc : IsClosed (H : Set G)) : CompactOpenLevel H where
  openSubgroup := K.openSubgroup.comap H.subtype continuous_subtype_val
  isCompact := (show IsClosedEmbedding (Subtype.val : H → G) from
    ⟨IsEmbedding.subtypeVal, by simpa using hc⟩).isCompact_preimage K.isCompact

/-- The Borel measurable space on the topological similitude group. -/
abbrev borelMeasurableSpace : MeasurableSpace C.G := borel C.G

theorem borelSpace : @BorelSpace C.G _ C.borelMeasurableSpace :=
  @BorelSpace.mk _ _ C.borelMeasurableSpace rfl

attribute [local instance high] borelMeasurableSpace
attribute [local instance] borelSpace

variable [IsTopologicalRing S] [T2Space S] [NeZero n]

theorem linearMatrix_injective : Function.Injective C.linearMatrix := by
  intro x y he
  apply C.matrixUnit_injective
  apply Units.ext
  funext w
  ext i j
  exact congrArg (fun A : GeneralLinear n C.M => A i j w) he

/-- Diagonal similitudes commute. -/
theorem torus_commute (x y : C.T) : Commute x.val y.val := by
  show x.val * y.val = y.val * x.val
  apply C.linearMatrix_injective
  rw [map_mul, map_mul]
  apply Units.ext
  have hx := (C.mem_T_iff _).mp x.property
  have hy := (C.mem_T_iff _).mp y.property
  change (C.linearMatrix x.val).val * (C.linearMatrix y.val).val =
    (C.linearMatrix y.val).val * (C.linearMatrix x.val).val
  rw [← hx.diagonal_diag, ← hy.diagonal_diag]
  simp only [Matrix.diagonal_mul_diagonal, mul_comm]

/-- The volume-one Haar measure on the similitude group. -/
def normalizedHaar : Measure C.G := Measure.haarMeasure (positiveCompactOfLevel C.K)

@[simp] theorem normalizedHaar_K : C.normalizedHaar (C.K.subgroup : Set C.G) = 1 :=
  Measure.haarMeasure_self

/-- The intersection of the torus with the hyperspecial group. -/
def torusLevel : CompactOpenLevel C.T := restrictLevel C.K C.T C.isClosed_T

/-- The intersection of the radical with the hyperspecial group. -/
def radicalLevel : CompactOpenLevel C.N := restrictLevel C.K C.N C.isClosed_N

/-- Torus Haar measure giving the torus-level subgroup volume one. -/
def torusHaar : Measure C.T := Measure.haarMeasure (positiveCompactOfLevel C.torusLevel)

/-- Radical Haar measure giving the radical-level subgroup volume one. -/
def radicalHaar : Measure C.N := Measure.haarMeasure (positiveCompactOfLevel C.radicalLevel)

@[simp] theorem torusHaar_level : C.torusHaar (C.torusLevel.subgroup : Set C.T) = 1 :=
  Measure.haarMeasure_self

@[simp] theorem radicalHaar_level : C.radicalHaar (C.radicalLevel.subgroup : Set C.N) = 1 :=
  Measure.haarMeasure_self

/-- Conjugation by a torus element on the radical. -/
def torusConj (t : C.T) : C.N ≃ₜ* C.N := by
  have hinv (u : C.N) : t.val⁻¹ * u.val * t.val ∈ C.N := by
    simpa only [Subgroup.coe_inv, inv_inv] using C.conj_mem_N (t⁻¹) u.property
  let e : C.N ≃* C.N :=
    { toFun := fun u => ⟨t.val * u.val * t.val⁻¹, C.conj_mem_N t u.property⟩
      invFun := fun u => ⟨t.val⁻¹ * u.val * t.val, hinv u⟩
      left_inv := fun u => Subtype.ext (by
        change t.val⁻¹ * (t.val * u.val * t.val⁻¹) * t.val = _
        group)
      right_inv := fun u => Subtype.ext (by
        change t.val * (t.val⁻¹ * u.val * t.val) * t.val⁻¹ = _
        group)
      map_mul' := fun u v => Subtype.ext (by
        change t.val * (u.val * v.val) * t.val⁻¹ =
          (t.val * u.val * t.val⁻¹) * (t.val * v.val * t.val⁻¹)
        group) }
  refine ⟨e, ?_, ?_⟩
  · exact ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  · exact ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _

/-- The modulus in the Satake integral, given by conjugating the radical. -/
def borelModulus (t : C.T) : ℝ≥0 :=
  let : LocallyCompactSpace C.N := C.isClosed_N.locallyCompactSpace
  mulEquivHaarChar (C.torusConj t)

/-- An unramified character is trivial on the torus of the hyperspecial group. -/
def UnramifiedCharacter := {χ : C.T →* ℂˣ // ∀ t ∈ C.torusLevel.subgroup, χ t = 1}

/-- The normalized Satake integral with the positive square root of the modulus. -/
def satakeTransform (f : SchwartzBruhat C.G) (χ : C.T →* ℂˣ) : ℂ :=
  ∫ t : C.T, (∫ u : C.N, f (t.val * u.val) ∂C.radicalHaar) *
    (χ t : ℂ) * (Real.sqrt (C.borelModulus t) : ℝ) ∂C.torusHaar

/-- The hyperspecial unit of the spherical Hecke space. -/
def sphericalUnit : SchwartzBruhat C.G :=
  Hecke.TestFunction.subgroupIndicator C.K.openSubgroup C.K.isCompact

theorem sphericalUnit_mem :
    C.sphericalUnit ∈ Hecke.TestFunction.biInvariant C.K.subgroup C.K.subgroup :=
  Hecke.TestFunction.subgroupIndicator_mem _ _

end SimilitudeModel

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (D : UnramifiedSimilitudeDatum F n)

omit [NeZero n] in
private theorem linearMatrix_baseChange_apply (g : D.base.G) (i j : Fin n) :
    D.upper.linearMatrix (D.baseChange g) i j = D.coefficientExtend (D.base.linearMatrix g i j) :=
  rfl

omit [NeZero n] in
private theorem mem_T_of_baseChange {g : D.base.G} (hg : D.baseChange g ∈ D.upper.T) :
    g ∈ D.base.T := by
  apply (D.base.mem_T_iff g).mpr
  intro i j hij
  have h : D.upper.linearMatrix (D.baseChange g) i j = 0 := (D.upper.mem_T_iff _).mp hg hij
  rw [D.linearMatrix_baseChange_apply, ← map_zero D.coefficientExtend] at h
  exact D.coefficientExtend_closed.injective h

private theorem linearMatrix_pow_action_apply (d : ℕ) (g : D.upper.G) (i j : Fin n) :
    D.upper.linearMatrix ((D.action ^ d) g) i j =
      (D.coefficientAction ^ d) (D.upper.linearMatrix g i j) := by
  funext w
  rw [D.upper.linearMatrix_apply, D.action_pow_matrixUnit, D.ambientAction_pow_apply]
  rfl

private theorem pow_action_mem_T (t : D.upper.T) (d : ℕ) : (D.action ^ d) t.val ∈ D.upper.T := by
  apply (D.upper.mem_T_iff _).mpr
  intro i j hij
  rw [D.linearMatrix_pow_action_apply, (D.upper.mem_T_iff _).mp t.property hij, map_zero]

private theorem orderedNorm_mem_T (t : D.upper.T) (d : ℕ) :
    orderedNorm D.action d t.val ∈ D.upper.T := by
  induction d with
  | zero => exact D.upper.T.one_mem
  | succ d ih =>
    rw [orderedNorm_succ]
    exact D.upper.T.mul_mem ih (D.pow_action_mem_T t d)

private theorem orderedNorm_mul_T (s t : D.upper.T) (d : ℕ) :
    orderedNorm D.action d (s.val * t.val) =
      orderedNorm D.action d s.val * orderedNorm D.action d t.val := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [orderedNorm_succ, ih, map_mul, orderedNorm_succ, orderedNorm_succ]
    have hc := D.upper.torus_commute ⟨_, D.orderedNorm_mem_T t d⟩ ⟨_, D.pow_action_mem_T s d⟩
    exact hc.mul_mul_mul_comm _ _

private theorem torusNorm_exists (x : D.upper.T) : ∃ t : D.base.T, D.baseChange t.val = D.norm x.val := by
  have hT : D.norm x.val ∈ D.upper.T := D.orderedNorm_mem_T x D.degree
  have hcomm : Commute x.val (D.norm x.val) := D.upper.torus_commute x ⟨_, hT⟩
  have hfix : D.action (D.norm x.val) = D.norm x.val := by
    change D.action (orderedNorm D.action D.degree x.val) = D.norm x.val
    rw [apply_orderedNorm, D.action_period]
    change x.val⁻¹ * D.norm x.val * x.val = D.norm x.val
    rw [mul_assoc, ← hcomm.eq, inv_mul_cancel_left]
  obtain ⟨t, ht⟩ := (D.action_fixed _).mp hfix
  exact ⟨⟨t, D.mem_T_of_baseChange (ht ▸ hT)⟩, ht⟩

/-- The norm on the diagonal torus, obtained by descending the ordered cyclic norm. -/
def torusNorm : D.upper.T →* D.base.T where
  toFun t := (D.torusNorm_exists t).choose
  map_one' := by
    apply Subtype.ext
    apply D.isClosedEmbedding_baseChange.injective
    rw [(D.torusNorm_exists 1).choose_spec]
    change orderedNorm D.action D.degree 1 = D.baseChange 1
    rw [D.baseChange.map_one]
    induction D.degree with
    | zero => rfl
    | succ d ih => rw [orderedNorm_succ, ih, (D.action ^ d).map_one, mul_one]
  map_mul' s t := by
    apply Subtype.ext
    apply D.isClosedEmbedding_baseChange.injective
    change D.baseChange ((D.torusNorm_exists (s * t)).choose).val =
      D.baseChange (((D.torusNorm_exists s).choose).val * ((D.torusNorm_exists t).choose).val)
    rw [(D.torusNorm_exists (s * t)).choose_spec, D.baseChange.map_mul, (D.torusNorm_exists s).choose_spec,
      (D.torusNorm_exists t).choose_spec]
    exact D.orderedNorm_mul_T s t D.degree

@[simp] theorem baseChange_torusNorm (t : D.upper.T) :
    D.baseChange (D.torusNorm t).val = D.norm t.val :=
  (D.torusNorm_exists t).choose_spec

end UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (D : UnramifiedSimilitudeDatum F n)

/-- Spherical functions form a norm pair when their normalized Satake transforms agree
under pullback of characters by the torus norm. -/
def IsNormPair (f : SchwartzBruhat D.base.G) (φ : SchwartzBruhat D.upper.G) : Prop :=
  f ∈ Hecke.TestFunction.biInvariant D.base.K.subgroup D.base.K.subgroup ∧
    φ ∈ Hecke.TestFunction.biInvariant D.upper.K.subgroup D.upper.K.subgroup ∧
    ∀ χ : D.base.UnramifiedCharacter,
      D.base.satakeTransform f χ.val = D.upper.satakeTransform φ (χ.val.comp D.torusNorm)

/-- The two spherical units form a Satake norm pair. -/
def IsUnitNormPair : Prop := IsNormPair D D.base.sphericalUnit D.upper.sphericalUnit

end Langlands.BaseChange.Unitary
