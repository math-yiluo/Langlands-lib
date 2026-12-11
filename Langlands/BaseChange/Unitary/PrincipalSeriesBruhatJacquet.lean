import Langlands.BaseChange.Unitary.SimilitudePrincipalSeries
import Langlands.Group.GL.UpperCorrectionHaar
import Langlands.Representation.Induction.SplitKernelCompactCover
import Langlands.Representation.Induction.ClosedSemidirectDecomposition
import Langlands.Representation.Aubert.General.RationalGeometricOrbitSource
import Langlands.Representation.Aubert.General.RestrictedLeviTopology
import Langlands.Representation.Filtration.ObjectTransport
import Langlands.Representation.Filtration.TwistGraded
import Langlands.Representation.CuspidalSupport.JacquetVanishingHelpers
import Langlands.Representation.Geometric.OrbitRepresentatives
import Langlands.Covering.KazhdanPatterson.CoverBorelOrbit

/-!
# The Weyl filtration of the Jacquet module of a principal series from Bruhat data

For Borel data `B` of a locally compact, Hausdorff, nonarchimedean and σ-compact group `G`,
suppose that `B\G` is compact, that the unipotent radical `U` is a limit of compact subgroups,
that the Levi projection `P → M` is continuous, and that Weyl representatives in the normalizer
of `M` index the double cosets `P\G/P` and satisfy the Haar modulus identity of the cells. Then
`B.JacquetStatement` holds: the Jacquet module of every unramified principal series has a
filtration with one graded line `δ_B^{1/2} χ^w` for each Weyl element `w`.
-/

noncomputable section

open CategoryTheory MeasureTheory
open scoped NNReal Pointwise

namespace Langlands.BaseChange.Unitary.PrincipalSeries

open Langlands.Group.RelativeWeyl
open Langlands.ClosedSemidirect
open Aubert.General (IsSemidirectDecomposition geometricTargetIntersection
  geometricCoefficientProjection)

universe u v

namespace BorelData

section Algebra

variable {G : Type u} [Group G] [TopologicalSpace G] (B : BorelData G)

/-- The closed Levi decomposition of the Borel, as a semidirect decomposition. -/
theorem decomposition : IsSemidirectDecomposition B.borel.P B.borel.M B.borel.U := by
  refine ⟨B.borel.M_le_P, B.borel.U_le_P, ?_, ?_⟩
  · apply Subgroup.le_normalizer_iff.mpr
    intro p hp x hx
    have hp' : p ∈ (B.borel.M : Set G) * (B.borel.U : Set G) := by
      rw [← B.borel.product_eq]
      exact hp
    obtain ⟨m, hm, v, hv, rfl⟩ := hp'
    have h1 : v * x * v⁻¹ ∈ B.borel.U :=
      B.borel.U.mul_mem (B.borel.U.mul_mem hv hx) (B.borel.U.inv_mem hv)
    have h2 := Subgroup.le_normalizer_iff.mp B.borel.normalizes m hm _ h1
    simpa only [mul_inv_rev, mul_assoc] using h2
  · apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
    · rw [disjoint_iff_inf_le]
      intro g hg
      have hmem : (g : G) ∈ B.borel.M ⊓ B.borel.U := hg
      rw [B.borel.intersection] at hmem
      exact Subtype.ext hmem
    · apply Set.eq_univ_iff_forall.mpr
      intro g
      have hg : (g : G) ∈ (B.borel.M : Set G) * (B.borel.U : Set G) := by
        rw [← B.borel.product_eq]
        exact g.2
      obtain ⟨m, hm, v, hv, heq⟩ := hg
      exact ⟨⟨m, B.borel.M_le_P hm⟩, hm, ⟨v, B.borel.U_le_P hv⟩, hv, Subtype.ext heq⟩

/-- Conjugation `l ↦ x⁻¹ l x` of `M` by a normalizer element. -/
def leviConj (x : normalizer B.borel.M) : B.borel.M →* B.borel.M where
  toFun l := ⟨(x : G)⁻¹ * l * x, by
    have hx : (x : G)⁻¹ ∈ normalizer B.borel.M := (normalizer B.borel.M).inv_mem x.2
    have h := (Subgroup.mem_normalizer_iff.mp hx (l : G)).mp l.2
    simpa only [inv_inv] using h⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp only [Subgroup.coe_mul]; group)

@[simp] theorem leviConj_apply (x : normalizer B.borel.M) (l : B.borel.M) :
    ((B.leviConj x l : B.borel.M) : G) = (x : G)⁻¹ * l * x := rfl

theorem leviConj_surjective (x : normalizer B.borel.M) : Function.Surjective (B.leviConj x) := by
  intro l
  refine ⟨⟨(x : G) * l * (x : G)⁻¹, (Subgroup.mem_normalizer_iff.mp x.2 (l : G)).mp l.2⟩, ?_⟩
  apply Subtype.ext
  change (x : G)⁻¹ * ((x : G) * l * (x : G)⁻¹) * x = l
  group

/-- The weight character of a Weyl class is the inducing character composed with
conjugation by the inverse of a representative. -/
theorem weylCharacter_mk (χ : B.UnramifiedCharacter) (x : normalizer B.borel.M) :
    χ.weylCharacter (QuotientGroup.mk x) = χ.toMonoidHom.comp (B.leviConj x) := by
  ext l
  change (χ.toMonoidHom (torusAction B.borel.M (QuotientGroup.mk x)⁻¹ l) : ℂ) =
    χ.toMonoidHom (B.leviConj x l)
  congr 2
  apply Subtype.ext
  rw [← QuotientGroup.mk_inv, torusAction_mk_apply]
  simp

/-- The radical of a cell: `U ∩ x U x⁻¹`. -/
def cellRadical (x : G) : Subgroup G :=
  B.borel.U ⊓ B.borel.U.map (MulAut.conj x).toMonoidHom

theorem mem_cellRadical (x h : G) :
    h ∈ B.cellRadical x ↔ h ∈ B.borel.U ∧ x⁻¹ * h * x ∈ B.borel.U := by
  change (h ∈ B.borel.U ∧ h ∈ B.borel.U.map (MulAut.conj x).toMonoidHom) ↔ _
  rw [Subgroup.mem_map_equiv]
  simp [MulAut.conj_symm_apply]

/-- `M` normalizes the radical of the cell of a normalizer element. -/
theorem le_normalizer_cellRadical (x : normalizer B.borel.M) :
    B.borel.M ≤ Subgroup.normalizer (B.cellRadical x : Set G) := by
  intro m hm
  rw [Subgroup.mem_normalizer_iff]
  intro h
  rw [B.mem_cellRadical, B.mem_cellRadical]
  have hU := B.borel.normalizes hm
  have hm' : (x : G)⁻¹ * m * x ∈ B.borel.M := (B.leviConj x ⟨m, hm⟩).2
  have hU' := B.borel.normalizes hm'
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(Subgroup.mem_normalizer_iff.mp hU h).mp h1, ?_⟩
    have h3 := (Subgroup.mem_normalizer_iff.mp hU' ((x : G)⁻¹ * h * x)).mp h2
    have he : (x : G)⁻¹ * (m * h * m⁻¹) * x =
        (x : G)⁻¹ * m * x * ((x : G)⁻¹ * h * x) * ((x : G)⁻¹ * m * x)⁻¹ := by group
    rw [he]
    exact h3
  · rintro ⟨h1, h2⟩
    refine ⟨(Subgroup.mem_normalizer_iff.mp hU h).mpr h1, ?_⟩
    apply (Subgroup.mem_normalizer_iff.mp hU' ((x : G)⁻¹ * h * x)).mpr
    have he : (x : G)⁻¹ * (m * h * m⁻¹) * x =
        (x : G)⁻¹ * m * x * ((x : G)⁻¹ * h * x) * ((x : G)⁻¹ * m * x)⁻¹ := by group
    rw [← he]
    exact h2

/-- The stabilizer `P ∩ x P x⁻¹`, read inside `P`. -/
abbrev stabilizer (x : G) : Subgroup B.borel.P :=
  (geometricTargetIntersection B.borel.P B.borel.P x).subgroupOf B.borel.P

/-- The Levi subgroup lies in the stabilizer of a normalizer element. -/
theorem levi_mem_stabilizer (x : normalizer B.borel.M) (l : B.borel.M) :
    Subgroup.inclusion B.decomposition.levi_le l ∈ B.stabilizer x := by
  change (l : G) ∈ geometricTargetIntersection B.borel.P B.borel.P x
  rw [Aubert.General.mem_geometricTargetIntersection]
  exact ⟨B.decomposition.levi_le l.2, B.decomposition.levi_le (B.leviConj x l).2⟩

/-- On the Levi subgroup, the coefficient of the orbit piece is conjugation by `x⁻¹`. -/
theorem coefficientProjection_levi (x : normalizer B.borel.M) (l : B.borel.M) :
    geometricCoefficientProjection B.borel.P B.borel.P B.borel.M B.borel.U B.decomposition x
        ⟨_, B.levi_mem_stabilizer x l⟩ = B.leviConj x l := by
  rw [Aubert.General.geometricCoefficientProjection_apply]
  exact B.decomposition.projection_levi (B.leviConj x l)

/-- The kernel of the Levi projection is `U`. -/
theorem mem_U_of_mem_ker (k : B.decomposition.projection.ker) :
    ((k : B.borel.P) : G) ∈ B.borel.U :=
  (B.decomposition.projection_eq_one_iff k).mp (MonoidHom.mem_ker.mp k.property)

/-- The orbit coefficient is trivial on `U ∩ x P x⁻¹` when conjugation by `x⁻¹` sends
the elements of `U` that it maps into `P` into `U`. -/
theorem coefficientProjection_eq_one_of_mem_U (x : G)
    (hx : ∀ h ∈ B.borel.U, x⁻¹ * h * x ∈ B.borel.P → x⁻¹ * h * x ∈ B.borel.U)
    (h : B.stabilizer x) (hU : ((h : B.borel.P) : G) ∈ B.borel.U) :
    geometricCoefficientProjection B.borel.P B.borel.P B.borel.M B.borel.U B.decomposition x h
      = 1 := by
  rw [Aubert.General.geometricCoefficientProjection_apply]
  have hH := (Aubert.General.mem_geometricTargetIntersection B.borel.P B.borel.P x
    ((h : B.borel.P) : G)).mp h.property
  exact B.decomposition.projection_unipotent ⟨_, hx _ hU hH.2⟩

end Algebra

section Topology

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] (B : BorelData G)

omit [IsTopologicalGroup G] in
theorem locallyCompactSpace_P : LocallyCompactSpace B.borel.P :=
  B.borel.closed_P.locallyCompactSpace

attribute [local instance] locallyCompactSpace_P

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
theorem isClosed_ker : IsClosed (B.decomposition.projection.ker : Set B.borel.P) := by
  have h : (B.decomposition.projection.ker : Set B.borel.P) =
      Subtype.val ⁻¹' (B.borel.U : Set G) :=
    Set.ext fun k => (MonoidHom.mem_ker).trans (B.decomposition.projection_eq_one_iff k)
  rw [h]
  exact B.borel.closed_U.preimage continuous_subtype_val

omit [IsTopologicalGroup G] in
theorem locallyCompactSpace_ker : LocallyCompactSpace B.decomposition.projection.ker :=
  B.isClosed_ker.locallyCompactSpace

attribute [local instance] locallyCompactSpace_ker

/-- The kernel of the Levi projection is `U`. -/
def kerUnipotentEquiv : B.decomposition.projection.ker ≃ₜ* B.borel.U where
  toFun k := ⟨((k : B.borel.P) : G), B.mem_U_of_mem_ker k⟩
  invFun v := ⟨⟨v, B.decomposition.unipotent_le v.property⟩,
    MonoidHom.mem_ker.mpr ((B.decomposition.projection_eq_one_iff _).mpr v.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.subtype_mk _).subtype_mk _

omit [LocallyCompactSpace G] in
theorem isClosed_cellRadical (x : G) : IsClosed (B.cellRadical x : Set G) := by
  have h : (B.cellRadical x : Set G) =
      (B.borel.U : Set G) ∩ (fun h => x⁻¹ * h * x) ⁻¹' (B.borel.U : Set G) :=
    Set.ext fun h => B.mem_cellRadical x h
  rw [h]
  exact B.borel.closed_U.inter (B.borel.closed_U.preimage (by fun_prop))

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
theorem mem_cellRadical_of_mem_stabilizer (x : G)
    (hx : ∀ h ∈ B.borel.U, x⁻¹ * h * x ∈ B.borel.P → x⁻¹ * h * x ∈ B.borel.U)
    (k : (B.stabilizer x).comap B.decomposition.projection.ker.subtype) :
    (((k : B.decomposition.projection.ker) : B.borel.P) : G) ∈ B.cellRadical x := by
  have hk : (((k : B.decomposition.projection.ker) : B.borel.P) : G) ∈
      geometricTargetIntersection B.borel.P B.borel.P x := k.property
  rw [Aubert.General.mem_geometricTargetIntersection] at hk
  exact (B.mem_cellRadical x _).mpr ⟨B.mem_U_of_mem_ker _, hx _ (B.mem_U_of_mem_ker _) hk.2⟩

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
theorem mem_targetIntersection_of_mem_cellRadical (x : G) (v : B.cellRadical x) :
    (v : G) ∈ geometricTargetIntersection B.borel.P B.borel.P x := by
  rw [Aubert.General.mem_geometricTargetIntersection]
  exact ⟨B.decomposition.unipotent_le ((B.mem_cellRadical x v).mp v.2).1,
    B.decomposition.unipotent_le ((B.mem_cellRadical x v).mp v.2).2⟩

/-- With the unipotent condition, the kernel intersection `U ∩ x P x⁻¹` is the cell radical. -/
def intersectionEquiv (x : G)
    (hx : ∀ h ∈ B.borel.U, x⁻¹ * h * x ∈ B.borel.P → x⁻¹ * h * x ∈ B.borel.U) :
    (B.stabilizer x).comap B.decomposition.projection.ker.subtype ≃ₜ* B.cellRadical x where
  toFun k := ⟨(((k : B.decomposition.projection.ker) : B.borel.P) : G),
    B.mem_cellRadical_of_mem_stabilizer x hx k⟩
  invFun v := ⟨⟨⟨v, B.decomposition.unipotent_le ((B.mem_cellRadical x v).mp v.2).1⟩,
      MonoidHom.mem_ker.mpr ((B.decomposition.projection_eq_one_iff _).mpr
        ((B.mem_cellRadical x v).mp v.2).1)⟩, B.mem_targetIntersection_of_mem_cellRadical x v⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun :=
    (continuous_subtype_val.comp (continuous_subtype_val.comp
      continuous_subtype_val)).subtype_mk _
  continuous_invFun :=
    (((continuous_subtype_val.subtype_mk _).subtype_mk _).subtype_mk _)

omit [IsTopologicalGroup G] in
/-- Every element of the kernel of the Levi projection lies in a compact open subgroup. -/
theorem compactOpenCover_ker [NonarchimedeanGroup G]
    (hlim : Jacquet.Localization.IsLimitOfCompactSubgroups B.borel.U)
    (k : B.decomposition.projection.ker) :
    ∃ K : OpenSubgroup B.decomposition.projection.ker,
      IsCompact (K : Set B.decomposition.projection.ker) ∧ k ∈ K := by
  have hl : Jacquet.Localization.IsLimitOfCompactSubgroups B.decomposition.projection.ker :=
    Jacquet.Localization.IsLimitOfCompactSubgroups.of_continuousMulEquiv
      B.kerUnipotentEquiv.symm hlim
  obtain ⟨K₀, hK₀c, _⟩ :=
    Langlands.compactOpenSubgroupBasis B.decomposition.projection.ker Set.univ (by simp)
  obtain ⟨K, hKc, hK⟩ := hl ({k} ∪ (K₀ : Set _)) (isCompact_singleton.union hK₀c)
  have hBK : (K₀ : Set B.decomposition.projection.ker) ⊆ K :=
    fun y hy => hK (Set.mem_union_right _ hy)
  have hKo : IsOpen (K : Set B.decomposition.projection.ker) :=
    K.isOpen_of_mem_nhds (g := 1) (Filter.mem_of_superset (K₀.isOpen.mem_nhds K₀.one_mem) hBK)
  exact ⟨⟨K, hKo⟩, hKc, hK (Set.mem_union_left _ (Set.mem_singleton k))⟩

omit [LocallyCompactSpace G] in
theorem isClosed_stabilizer (x : G) : IsClosed (B.stabilizer x : Set B.borel.P) := by
  have h := Aubert.General.CorrectedFiltration.isClosed_orbitStabilizer B.borel.P B.borel.P
    B.borel.closed_P x
  rwa [Aubert.General.orbitStabilizer_eq_geometricTarget] at h

/-- The Haar modulus of the cell radical `U ∩ x U x⁻¹` on `M`. -/
def cellModulus (x : normalizer B.borel.M) : B.borel.M →* ℝ≥0ˣ :=
  HaarModulus.closedRestrictCharacter (B.cellRadical x) (B.isClosed_cellRadical x) B.borel.M
    (B.le_normalizer_cellRadical x)

/-- The ratio of the Haar moduli of `U ∩ x P x⁻¹` and of `U` under conjugation by the inverse
of an element `l` of `M` is `δ_U(l) / δ_{U ∩ x U x⁻¹}(l)`. -/
theorem splitKernelHaarRatio_eq (x : normalizer B.borel.M)
    (hx : ∀ h ∈ B.borel.U, (x : G)⁻¹ * h * x ∈ B.borel.P → (x : G)⁻¹ * h * x ∈ B.borel.U)
    [MeasurableSpace B.decomposition.projection.ker] [BorelSpace B.decomposition.projection.ker]
    [MeasurableSpace ((B.stabilizer x).comap B.decomposition.projection.ker.subtype)]
    [BorelSpace ((B.stabilizer x).comap B.decomposition.projection.ker.subtype)]
    (l : B.borel.M) :
    (Induction.splitKernelHaarRatio B.decomposition.projection
        (Subgroup.inclusion B.decomposition.levi_le) (B.stabilizer x) (B.levi_mem_stabilizer x)
        (B.isClosed_stabilizer x) l : ℝ≥0) =
      (B.borel.modulus l : ℝ≥0) / (B.cellModulus x l : ℝ≥0) := by
  let : LocallyCompactSpace ((B.stabilizer x).comap B.decomposition.projection.ker.subtype) :=
    (Induction.isClosed_splitKernelIntersection _ _ (B.isClosed_stabilizer x)).locallyCompactSpace
  rw [Induction.splitKernelHaarRatio_apply,
    Aubert.General.CorrectedFiltration.mulEquivHaarChar_eq_closedNormalizerCharacter
      (B.cellRadical x) (B.isClosed_cellRadical x)
      ⟨((l⁻¹ : B.borel.M) : G), B.le_normalizer_cellRadical x (l⁻¹).2⟩
      (B.intersectionEquiv x hx) _ ?_,
    Aubert.General.CorrectedFiltration.mulEquivHaarChar_eq_closedNormalizerCharacter
      B.borel.U B.borel.closed_U ⟨((l⁻¹ : B.borel.M) : G), B.borel.normalizes (l⁻¹).2⟩
      B.kerUnipotentEquiv _ ?_]
  · change ((B.cellModulus x l⁻¹ : ℝ≥0ˣ) : ℝ≥0) / ((B.borel.modulus l⁻¹ : ℝ≥0ˣ) : ℝ≥0) = _
    rw [map_inv, map_inv, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, inv_div_inv]
  · intro k
    change (((Induction.splitKernelConjugation B.decomposition.projection
      (Subgroup.inclusion B.decomposition.levi_le) l (k : B.decomposition.projection.ker) :
        B.decomposition.projection.ker) : B.borel.P) : G) = _
    rw [Induction.splitKernelConjugation_apply]
    simp
    rfl
  · intro k
    change (((Induction.splitKernelConjugation B.decomposition.projection
      (Subgroup.inclusion B.decomposition.levi_le) l
        (k : B.decomposition.projection.ker) : B.decomposition.projection.ker) : B.borel.P) : G)
      = _
    rw [Induction.splitKernelConjugation_apply]
    simp
    rfl

/-- The three Haar scalars of the orbit piece multiply to one: the inverse half modulus of `U`
at `l`, the split-kernel ratio at `l`, and the half modulus of `U` at `x⁻¹ l x`, provided
`δ_U(l) δ_U(x⁻¹ l x) = δ_{U ∩ x U x⁻¹}(l)²`. -/
theorem orbitScalar_eq_one (x : normalizer B.borel.M)
    (hx : ∀ h ∈ B.borel.U, (x : G)⁻¹ * h * x ∈ B.borel.P → (x : G)⁻¹ * h * x ∈ B.borel.U)
    (hmod : ∀ l, (B.borel.modulus l : ℝ≥0) * B.borel.modulus (B.leviConj x l) =
      (B.cellModulus x l : ℝ≥0) ^ 2)
    [MeasurableSpace B.decomposition.projection.ker] [BorelSpace B.decomposition.projection.ker]
    [MeasurableSpace ((B.stabilizer x).comap B.decomposition.projection.ker.subtype)]
    [BorelSpace ((B.stabilizer x).comap B.decomposition.projection.ker.subtype)]
    (l : B.borel.M) :
    (HaarModulus.closedInverseHalfCharacter B.borel.U B.borel.closed_U B.borel.M
        B.decomposition.levi_le_normalizer l : ℂ) *
      (Jacquet.complexCharacter (Induction.splitKernelHaarRatio B.decomposition.projection
        (Subgroup.inclusion B.decomposition.levi_le) (B.stabilizer x) (B.levi_mem_stabilizer x)
        (B.isClosed_stabilizer x)) l : ℂ) *
      (HaarModulus.closedHalfCharacter B.borel.U B.borel.closed_U B.borel.M
        B.decomposition.levi_le_normalizer (B.leviConj x l) : ℂ) = 1 := by
  have key := GeneralLinear.sqrt_inv_mul_div_mul_sqrt_eq_one (Units.ne_zero _) (hmod l)
  rw [HaarModulus.closedInverseHalfCharacter, Jacquet.inverseHalfCharacter_apply,
    HaarModulus.closedHalfCharacter, Jacquet.complexCharacter_apply,
    Jacquet.complexCharacter_apply, Jacquet.positiveHalfCharacter_apply,
    B.splitKernelHaarRatio_eq x hx l]
  have key' := congrArg (fun y : ℝ≥0 => ((y : ℝ) : ℂ)) key
  simp only [NNReal.coe_mul, NNReal.coe_inv, Complex.ofReal_mul, Complex.ofReal_inv,
    NNReal.coe_one, Complex.ofReal_one] at key'
  exact key'

end Topology

/-! ### The orbit piece -/

section Orbit

variable {G : Type u} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [LocallyCompactSpace G] (B : BorelData G)

attribute [local instance] locallyCompactSpace_P locallyCompactSpace_ker

/-- The coefficient of compact induction in the orbit piece at `x`: the half modulus twist of
`τ`, composed with the coefficient projection `h ↦ pr(x⁻¹ h x)`. -/
abbrev orbitCoefficient (x : G) (τ : SmoothRep.{0, u, v} ℂ B.borel.M) :
    Representation ℂ (B.stabilizer x) τ :=
  (twist (HaarModulus.closedHalfCharacter B.borel.U B.borel.closed_U B.borel.M
      B.decomposition.levi_le_normalizer) τ.representation).comp
    (geometricCoefficientProjection B.borel.P B.borel.P B.borel.M B.borel.U B.decomposition x)

theorem isSmooth_orbitCoefficient (hproj : Continuous B.decomposition.projection) (x : G)
    (τ : SmoothRep.{0, u, v} ℂ B.borel.M) :
    IsSmooth (B.orbitCoefficient x τ) :=
  isSmooth_comp _ (Aubert.General.continuous_geometricCoefficientProjection B.borel.P B.borel.P
      B.borel.M B.borel.U B.decomposition x hproj)
    ((HaarModulus.isSmooth_twist_closedHalfCharacter_iff B.borel.U B.borel.closed_U B.borel.M _
      _).mpr τ.isSmooth)

/-- On `U ∩ x P x⁻¹` the coefficient of the orbit piece is trivial. -/
theorem orbitCoefficient_kernel (x : G)
    (hx : ∀ h ∈ B.borel.U, x⁻¹ * h * x ∈ B.borel.P → x⁻¹ * h * x ∈ B.borel.U)
    (τ : SmoothRep.{0, u, v} ℂ B.borel.M)
    (i : (B.stabilizer x).comap B.decomposition.projection.ker.subtype) :
    (B.orbitCoefficient x τ).comp
      (B.decomposition.projection.ker.subtype.subgroupComap (B.stabilizer x)) i = 1 := by
  have h1 := B.coefficientProjection_eq_one_of_mem_U x hx
    (B.decomposition.projection.ker.subtype.subgroupComap (B.stabilizer x) i)
    (B.mem_U_of_mem_ker (i : B.decomposition.projection.ker))
  simp only [MonoidHom.comp_apply, h1, map_one]

/-- The orbit piece of the geometric lemma at a normalizer element `x`, as a representation of
`M`, is `τ ∘ Ad(x⁻¹)`. -/
def orbitGradedEquiv [T2Space G]
    (hlim : Jacquet.Localization.IsLimitOfCompactSubgroups B.borel.U)
    (hproj : Continuous B.decomposition.projection) (x : normalizer B.borel.M)
    (hx : ∀ h ∈ B.borel.U, (x : G)⁻¹ * h * x ∈ B.borel.P → (x : G)⁻¹ * h * x ∈ B.borel.U)
    (hmod : ∀ l, (B.borel.modulus l : ℝ≥0) * B.borel.modulus (B.leviConj x l) =
      (B.cellModulus x l : ℝ≥0) ^ 2)
    (τ : SmoothRep.{0, u, v} ℂ B.borel.M) :
    Representation.Equiv
      (twist (HaarModulus.closedInverseHalfCharacter B.borel.U B.borel.closed_U B.borel.M
          B.decomposition.levi_le_normalizer)
        (((Induction.compactInduced (B.stabilizer x) (B.orbitCoefficient x τ)).toCoinvariants
          B.decomposition.projection.ker).comp (Subgroup.inclusion B.decomposition.levi_le)))
      (τ.representation.comp (B.leviConj x)) := by
  letI : MeasurableSpace B.decomposition.projection.ker := _root_.borel _
  haveI : BorelSpace B.decomposition.projection.ker := ⟨rfl⟩
  letI : MeasurableSpace ((B.stabilizer x).comap B.decomposition.projection.ker.subtype) :=
    _root_.borel _
  haveI : BorelSpace ((B.stabilizer x).comap B.decomposition.projection.ker.subtype) := ⟨rfl⟩
  refine (twistEquiv _ (Induction.splitKernelCompactCoverEquiv B.decomposition.projection
    (Subgroup.inclusion B.decomposition.levi_le) (B.stabilizer x) (B.levi_mem_stabilizer x)
    B.decomposition.projection_levi hproj
    (continuous_subtype_val.subtype_mk _) (B.isClosed_stabilizer x) (B.compactOpenCover_ker hlim)
    (B.orbitCoefficient x τ) (B.isSmooth_orbitCoefficient hproj x τ))).trans ?_
  refine Representation.Equiv.mk
    (KazhdanPatterson.BorelCoverDatum.coinvariantsTrivialEquiv _
      (B.orbitCoefficient_kernel x hx τ)) fun l => ?_
  apply Representation.Coinvariants.hom_ext
  apply LinearMap.ext
  intro v
  have hf : geometricCoefficientProjection B.borel.P B.borel.P B.borel.M B.borel.U
      B.decomposition x
      (Induction.splitKernelSection (Subgroup.inclusion B.decomposition.levi_le) (B.stabilizer x)
        (B.levi_mem_stabilizer x) l) = B.leviConj x l :=
    B.coefficientProjection_levi x l
  have hscalar := B.orbitScalar_eq_one x hx hmod l
  change KazhdanPatterson.BorelCoverDatum.coinvariantsTrivialEquiv _
      (B.orbitCoefficient_kernel x hx τ)
      ((HaarModulus.closedInverseHalfCharacter B.borel.U B.borel.closed_U B.borel.M
        B.decomposition.levi_le_normalizer l : ℂ) •
        ((Jacquet.complexCharacter (Induction.splitKernelHaarRatio B.decomposition.projection
          (Subgroup.inclusion B.decomposition.levi_le) (B.stabilizer x)
          (B.levi_mem_stabilizer x) (B.isClosed_stabilizer x)) l : ℂ) •
          Induction.splitKernelCoefficientAction B.decomposition.projection
            (Subgroup.inclusion B.decomposition.levi_le) (B.stabilizer x)
            (B.levi_mem_stabilizer x) (B.orbitCoefficient x τ) l
            (Representation.Coinvariants.mk _ v))) =
    τ.representation (B.leviConj x l) v
  rw [Induction.splitKernelCoefficientAction_mk, map_smul, map_smul,
    KazhdanPatterson.BorelCoverDatum.coinvariantsTrivialEquiv_mk, MonoidHom.comp_apply, hf,
    smul_smul]
  change _ • (((HaarModulus.closedHalfCharacter B.borel.U B.borel.closed_U B.borel.M
    B.decomposition.levi_le_normalizer (B.leviConj x l) : ℂˣ) : ℂ) •
      τ.representation (B.leviConj x l) v) = _
  rw [smul_smul, hscalar, one_smul]

/-- The `i`-th graded piece of the Jacquet support filtration of normalized induction from the
Borel subgroup, followed by normalized `U`-coinvariants, evaluated at `τ`, is the orbit piece
of the geometric lemma at the representative `x` of the `i`-th double coset. -/
def jacquetOrbitIso [T2Space G] [SigmaCompactSpace G]
    [CompactSpace (Induction.LeftQuotient B.borel.P)]
    (hlim : Jacquet.Localization.IsLimitOfCompactSubgroups B.borel.U)
    (hproj : Continuous B.decomposition.projection) {m : ℕ}
    (s : Geometric.OrderedDoubleCosets B.borel.P B.borel.P m) (i : Fin m) (x : G)
    (hsx : s.representative i = x) (τ : SmoothRep.{0, u, v} ℂ B.borel.M) :
    ((Aubert.General.jacquetSupportFiltration.{u, v} B.decomposition B.borel.closed_U
        B.decomposition B.borel.closed_U s).graded i).obj τ ≅
      (Aubert.General.geometricCompactInducingFunctor (PI := B.borel.P) B.decomposition x
        B.borel.closed_U ⋙
        Aubert.General.normalParabolicCoinvariantsFunctor B.decomposition B.borel.closed_U).obj
        τ :=
  (Aubert.General.jacquetSupportOrbitIso B.decomposition B.borel.closed_U hproj
      B.decomposition B.borel.closed_U B.borel.closed_P B.borel.closed_P
      (Aubert.General.isLimitOfCompactSubgroups_subgroupOf _ _ B.borel.closed_P hlim) s i ≪≫
    Aubert.General.orbitPieceCoinvariantsIso B.decomposition B.decomposition (s.representative i)
      B.borel.closed_U B.borel.closed_U hproj hlim).app τ ≪≫
    eqToIso (by rw [hsx])

end Orbit

/-! ### The Jacquet module of the principal series -/

section Main

variable {G : Type u} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [LocallyCompactSpace G] (B : BorelData G)

/-- The half modulus `δ_B^{1/2}` of the Borel subgroup, as a smooth character of `M`. -/
def halfCharacter : Induction.SmoothCharacter ℂ B.borel.M :=
  ⟨B.borel.halfModulus, B.borel.isOpen_ker_halfModulus⟩

/-- The unnormalized Jacquet module is the half modulus twist of the normalized one: the
identity of the coinvariant space intertwines them. -/
def jacquetTwistEquiv (V : SmoothRep.{0, u, u} ℂ G) :
    (B.halfCharacter.twistFunctor.obj
      ((Aubert.General.jacquetFunctor.{u, u} B.decomposition B.borel.closed_U ⋙
        SmoothRep.toRep).obj V)).ρ.Equiv (B.jacquet V).ρ :=
  Representation.Equiv.mk (LinearEquiv.refl ℂ _) fun l => by
    apply LinearMap.ext
    intro v
    change (B.borel.halfModulus l : ℂ) • ((B.borel.inverseHalfModulus l : ℂ) •
      (B.jacquet V).ρ l v) = (B.jacquet V).ρ l v
    rw [smul_smul, ← Units.val_mul, ClosedSemidirect.Triple.inverseHalfModulus_eq_inv,
      MonoidHom.inv_apply, mul_inv_cancel, Units.val_one, one_smul]

/-- The half modulus twist of `χ ∘ Ad(x⁻¹)` is the character `δ_B^{1/2} χ^w` of the Weyl
class `w` of `x`. -/
def weightEquiv (χ : B.UnramifiedCharacter) (x : normalizer B.borel.M) :
    (Langlands.twist B.borel.halfModulus
      (χ.smoothCharacter.toSmoothRep.representation.comp (B.leviConj x))).Equiv
      (Langlands.characterRepresentation
        (B.borel.halfModulus * χ.weylCharacter (QuotientGroup.mk x))) :=
  Representation.Equiv.mk (LinearEquiv.refl ℂ ℂ) fun l => by
    apply LinearMap.ext
    intro v
    rw [B.weylCharacter_mk]
    change (B.borel.halfModulus l : ℂ) • ((χ.toMonoidHom (B.leviConj x l) : ℂ) • v) =
      ((B.borel.halfModulus l * χ.toMonoidHom (B.leviConj x l) : ℂˣ) : ℂ) • v
    rw [Units.val_mul, mul_smul]

/-- **Jacquet modules of principal series from Bruhat data.** Suppose that `B\G` is compact,
that `U` is a limit of compact subgroups, that the Levi projection `P → M` is continuous, and
that representatives `rep w` in the normalizer of `M` of the Weyl elements `w` satisfy:
the double cosets `P (rep w)⁻¹ P` are pairwise distinct and cover `G`; conjugation by
`(rep w)⁻¹` sends the elements of `U` that it maps into `P` into `U`; and
`δ_U(l) δ_U((rep w)⁻¹ l (rep w)) = δ_{U ∩ (rep w) U (rep w)⁻¹}(l)²` on `M`. Then the Jacquet
module of every unramified principal series has a filtration whose graded pieces are the
characters `δ_B^{1/2} χ^w`, one for each Weyl element `w`. -/
theorem jacquetStatement_of_bruhat [T2Space G] [SigmaCompactSpace G]
    [CompactSpace (Induction.LeftQuotient B.borel.P)] [Finite B.W]
    (hlim : Jacquet.Localization.IsLimitOfCompactSubgroups B.borel.U)
    (hproj : Continuous B.decomposition.projection)
    (rep : B.W → normalizer B.borel.M) (hrep : ∀ w, (QuotientGroup.mk (rep w) : B.W) = w)
    (hbij : Function.Bijective fun w =>
      DoubleCoset.mk B.borel.P B.borel.P ((rep w : G))⁻¹)
    (hx : ∀ w, ∀ h ∈ B.borel.U, ((rep w : G))⁻¹ * h * rep w ∈ B.borel.P →
      ((rep w : G))⁻¹ * h * rep w ∈ B.borel.U)
    (hmod : ∀ w l, (B.borel.modulus l : ℝ≥0) * B.borel.modulus (B.leviConj (rep w) l) =
      (B.cellModulus (rep w) l : ℝ≥0) ^ 2) :
    B.JacquetStatement := by
  classical
  intro χ
  have : Finite (DoubleCoset.Quotient (B.borel.P : Set G) (B.borel.P : Set G)) :=
    Finite.of_surjective _ hbij.2
  obtain ⟨m, ⟨s₀⟩⟩ := Geometric.closedSubgroupOrbitOrdering G B.borel.P B.borel.P
    B.borel.closed_P B.borel.closed_P inferInstance
  obtain ⟨e, s, hs⟩ := s₀.classifiedRepresentatives (fun w => (rep w : G)) hbij
  let τ : SmoothRep.{0, u, 0} ℂ B.borel.M := χ.smoothCharacter.toSmoothRep
  let I := Aubert.General.normalizedInductionFunctor.{u, 0} B.decomposition B.borel.closed_U
  let J := Aubert.General.jacquetFunctor.{u, u} B.decomposition B.borel.closed_U
  let F := Aubert.General.jacquetSupportFiltration.{u, 0} B.decomposition B.borel.closed_U
    B.decomposition B.borel.closed_U s
  let Fl := F.twist B.halfCharacter
  let C := CuspidalSupport.objectFiltrationAt Fl τ
  let eI : B.principalSeries χ ≅ I.obj τ :=
    B.trivialRadical.normalizedInductionIso B.decomposition rfl
      (Aubert.General.isUnimodularModulus_of_isLimitOfCompactSubgroups B.borel.U
        B.borel.closed_U hlim) τ
  let Φ : (((I ⋙ J ⋙ SmoothRep.toRep) ⋙ B.halfCharacter.twistFunctor).obj τ).ρ.Equiv
      (B.jacquet (B.principalSeries χ)).ρ :=
    (Representation.equivOfIso (B.halfCharacter.twistFunctor.mapIso
      (SmoothRep.toRep.mapIso (J.mapIso eI.symm)))).trans (B.jacquetTwistEquiv _)
  refine ⟨m, e.trans (Equiv.Set.univ B.W).symm, LengthTwo.transport Φ C, fun i => ⟨?_⟩⟩
  refine (C.equivTransportGradedEquiv Φ i).symm.trans ?_
  have hw : (((e.trans (Equiv.Set.univ B.W).symm) i : Set.univ) : B.W) =
      QuotientGroup.mk (rep (e i)) := (hrep (e i)).symm
  rw [hw]
  exact ((Representation.equivOfIso ((F.twistGradedIso B.halfCharacter i).app τ ≪≫
    B.halfCharacter.twistFunctor.mapIso (B.jacquetOrbitIso hlim hproj s i (rep (e i)) (hs i)
      τ))).trans (twistEquiv B.borel.halfModulus
        (B.orbitGradedEquiv hlim hproj (rep (e i)) (hx (e i)) (hmod (e i)) τ))).trans
    (B.weightEquiv χ (rep (e i)))

end Main

end BorelData

end Langlands.BaseChange.Unitary.PrincipalSeries
