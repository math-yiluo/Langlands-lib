import Langlands.Stabilization.Geometric.LocalIndividualGerms
import Langlands.Stabilization.Local.Weighted.ArthurStable
import Langlands.Stabilization.Local.Weighted.EndoscopicConjugacyProof
import Langlands.Stabilization.Coefficient.DeltaProof
import Langlands.Endoscopy.Data.Localization

/-! # The proper sum for a nonprincipal Levi datum -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
set_option autoImplicit false

namespace Langlands.Stabilization.Geometric

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Endoscopy.Data Endoscopy.Parameter Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u v w

namespace ArthurIndividualData

/-- The two ambient centres have the same intersection with the fixed
endoscopic centre. Thus the full-centre index gives the barred order. -/
theorem index_eq {W : Type u} [Group W] [TopologicalSpace W]
    {D : TwistedMatrixLGroup W} {a : W → ComplexGL D.n} (d : EndoscopicDatum D a) :
    matrixCenterIndex d = Coefficient.barredCentreOrder d := by
  have he : center D.toMatrixLGroup ⊓ Coefficient.fixedH d =
      Coefficient.fixedG D ⊓ Coefficient.fixedH d :=
    le_antisymm (le_inf (Coefficient.Delta.center_inf_fixedH_le d) inf_le_right)
      (inf_le_inf (Coefficient.Delta.fixedG_le_center D) le_rfl)
  unfold matrixCenterIndex centerIndex Coefficient.barredCentreOrder
  rw [← Subgroup.inf_relIndex_right (center D.toMatrixLGroup), he, Subgroup.inf_relIndex_right]

/-- Ordinary localization preserves the obstruction to being principal,
even when the localization fails to be elliptic. -/
theorem nonprincipal_localize {W : Type u} [Group W] [TopologicalSpace W]
    {J : Type w} {Wv : J → Type v} [∀ i, Group (Wv i)] [∀ i, TopologicalSpace (Wv i)]
    {D : Endoscopy.Generic.MatrixLGroup W} {f : ∀ i, Wv i →ₜ* W}
    (d : GlobalStandardEndoscopicDatum D f) (i : J)
    (h : d.datum.s ∉ center D) :
    (d.localize i).s ∉ center (D.weilPullback (f i).toMonoidHom) := by
  have he := congrArg (fun H : Subgroup (ComplexGL D.n) => d.datum.s ∈ H)
    (center_weilPullback D (f i).toMonoidHom)
  exact fun hs => h (he.mp hs)

end ArthurIndividualData

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {e : LocalWeightedDatum M (WeilAt F)} {n : ℕ}

/-- An ordinary nonprincipal datum cannot produce the unit ambient datum.
Indeed the Levi central factor in each parameter commutes with the entire
dual Levi, and the placement is faithful. -/
theorem proper_of_nonprincipal (A : AmbientTransfers X e) (hu : e.dual.twist = 1)
    (h : e.datum.s ∉ center e.dual.toMatrixLGroup) (z : parameterCenter e.dual) :
    (A.E.attached z).s ∉ center A.E.G.toMatrixLGroup := by
  intro hc
  rw [A.E.parameter] at hc
  have hs : e.datum.s ∈ e.dual.dual := by simpa [hu] using e.datum.s_mem
  apply h
  refine ⟨hs, Subgroup.mem_centralizer_iff.mpr fun x hx => ?_⟩
  have hx' : A.E.placement.identify x ∈ A.E.G.dual :=
    A.E.placement.group (x, 1) hx
  have he := Subgroup.mem_centralizer_iff.mp hc.2 _ hx'
  rw [← map_mul, ← map_mul] at he
  have hz := Subgroup.mem_centralizer_iff.mp
    (Coefficient.Delta.fixedG_le_center _ z.property.1).2 x hx
  have he' := A.E.placement.identify.injective he
  rw [← mul_assoc, mul_assoc e.datum.s, ← hz, ← mul_assoc] at he'
  exact mul_right_cancel he'

/-- Representatives and auxiliary realizations of the proper elliptic
parameters in Arthur's quasi-split recursion for a fixed Levi datum. -/
structure ArthurIndividualData (A : AmbientTransfers X e) (n : ℕ) where
  K : Type
  [finite : Fintype K]
  rep : K → parameterCenter e.dual
  elliptic : ∀ j, (A.E.attached (rep j)).IsElliptic
  proper : ∀ j, (A.E.attached (rep j)).s ∉ center A.E.G.toMatrixLGroup
  covers : ∀ z, (A.E.attached z).IsElliptic →
    (A.E.attached z).s ∉ center A.E.G.toMatrixLGroup →
    ∃! j, A.E.placement.identify (z.val * (rep j).val⁻¹) ∈ parameterCenter A.E.G
  target : ∀ j, MatchedTarget X (A.E.attached (rep j))
  levi : ∀ j, TargetLevi (target j).Y e.Y
  smaller : ∀ j, SmallerTarget (target j).Y n
  lower : ∀ j, stableGeom e.Y →ₗ[ℂ] Dist (target j).Y.tests

attribute [instance] ArthurIndividualData.finite

namespace ArthurIndividualData

variable {A : AmbientTransfers X e} (D : ArthurIndividualData A n)

def sameParameter (k : A.E.K) (j : D.K) : Prop :=
  A.E.placement.identify ((A.E.rep k).val * (D.rep j).val⁻¹) ∈ parameterCenter A.E.G

private theorem sameParameter_iff (k : A.E.K) (j : D.K) :
    D.sameParameter k j ↔
      A.E.placement.identify ((D.rep j).val * (A.E.rep k).val⁻¹) ∈ parameterCenter A.E.G := by
  unfold sameParameter
  rw [← Subgroup.inv_mem_iff, ← map_inv, mul_inv_rev, inv_inv]

/-- The coset identification is forced by the two coverage conditions. -/
theorem representatives (hu : e.dual.twist = 1)
    (h : e.datum.s ∉ center e.dual.toMatrixLGroup) :
    ∃! σ : A.E.K ≃ D.K, ∀ k, D.sameParameter k (σ k) := by
  have forward (k : A.E.K) : ∃! j, D.sameParameter k j :=
    D.covers _ (A.E.elliptic k) (proper_of_nonprincipal A hu h _)
  have backward (j : D.K) : ∃! k, D.sameParameter k j := by
    simp only [D.sameParameter_iff]
    exact A.E.covers _ (D.elliptic j) (by simp)
  choose g hg using fun k => (forward k).exists
  choose f hf using fun j => (backward j).exists
  let σ : A.E.K ≃ D.K := ⟨g, f, fun k => (backward _).unique (hf (g k)) (hg k),
    fun j => (forward _).unique (hg (f j)) (hf j)⟩
  exact ⟨σ, hg, fun τ ht => Equiv.ext fun k => (forward _).unique (ht k) (hg k)⟩

/-- The Levi barred order occurs in the numerator. -/
def weight (j : D.K) : ℂ :=
  (Coefficient.barredCentreOrder e.datum : ℂ) /
    (Coefficient.barredCentreOrder (A.E.attached (D.rep j)) : ℂ)

/-- The sum in (6.2) over the proper ambient data, in auxiliary coordinates. -/
def properSum : stableGeom e.Y →ₗ[ℂ] Dist X.tests :=
  ∑ j, D.weight j • (D.target j).transfer.dualMap.comp (D.lower j)

/-- Match on a common auxiliary extension. Both transfer maps are pulled
to the same tests, and both lower stable rows are restrictions of one row
there. The maps on tests may incorporate character twists. -/
def Matched (R : A.Rows) : Prop :=
  ∀ k j, D.sameParameter k j →
    (A.E.entry k).datum.Equivalent (A.E.attached (D.rep j)) ∧
    ∃ (V : StableSpace F)
      (u : (A.E.target k).Y.tests.Q →ₗ[ℂ] V.tests.Q)
      (v : (D.target j).Y.tests.Q →ₗ[ℂ] V.tests.Q)
      (T : stableGeom e.Y →ₗ[ℂ] Dist V.tests),
      (∀ f, u ((A.E.target k).transfer f) = v ((D.target j).transfer f)) ∧
      (∀ δ g, T δ (u g) = R k δ g) ∧ (∀ δ g, T δ (v g) = D.lower j δ g)

private theorem weighted_apply {B U : Tests.{0,0}} {W : Type} [Group W] [TopologicalSpace W]
    {K : Type} [Fintype K] (E : K → WeightedTransfer B W) (m : ℕ)
    (H : Submodule ℂ (Dist U)) (R : ∀ k, H →ₗ[ℂ] Dist (E k).target) (δ : H) (f : B.Q) :
    endoscopicWeighted E m (fun k => (R k).exists_extend.choose) δ.val f =
      ∑ k, endoscopicFactor (E k).datum.IsElliptic m (matrixCenterIndex (E k).datum) *
        R k δ ((E k).transfer f) := by
  have he (k : K) : (R k).exists_extend.choose δ.val = R k δ :=
    LinearMap.congr_fun (R k).exists_extend.choose_spec δ
  simp only [endoscopicWeighted, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    he, LinearMap.dualMap_apply, smul_eq_mul]

private theorem individual_apply (R : A.Rows) (δ : stableGeom e.Y) (f : X.tests.Q) :
    A.individual R δ.val f =
      ∑ k, endoscopicFactor (A.E.entry k).datum.IsElliptic (matrixCenterIndex e.datum)
        (matrixCenterIndex (A.E.entry k).datum) * R k δ ((A.E.target k).transfer f) :=
  weighted_apply (fun k => (A.E.entry k).entry) (matrixCenterIndex e.datum)
    (stableGeom e.Y) R δ f

theorem properSum_apply (δ : stableGeom e.Y) (f : X.tests.Q) :
    D.properSum δ f = ∑ j, D.weight j * D.lower j δ ((D.target j).transfer f) := by
  simp only [properSum, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.dualMap_apply, smul_eq_mul]

theorem weight_eq {R : A.Rows} (hm : D.Matched R) (k : A.E.K) (j : D.K)
    (hkj : D.sameParameter k j) :
    endoscopicFactor (A.E.entry k).datum.IsElliptic (matrixCenterIndex e.datum)
      (matrixCenterIndex (A.E.entry k).datum) = D.weight j := by
  obtain ⟨x, hx⟩ := (hm k j hkj).1
  have heq := ((endoscopicConjugacyLaws _ _ _ (A.E.entry k).datum x).2 _ hx).2.1
  have ha : matrixCenterIndex (A.E.entry k).datum =
      Coefficient.barredCentreOrder (A.E.attached (D.rep j)) :=
    heq.trans (index_eq (A.E.attached (D.rep j)))
  rw [endoscopicFactor, ite_eq_left (show (A.E.entry k).datum.IsElliptic from A.E.elliptic k),
    ha, index_eq]
  rfl

theorem lower_eq {R : A.Rows} (hm : D.Matched R) (k : A.E.K) (j : D.K)
    (hkj : D.sameParameter k j) (δ : stableGeom e.Y) (f : X.tests.Q) :
    R k δ ((A.E.target k).transfer f) = D.lower j δ ((D.target j).transfer f) := by
  exact (hm k j hkj).2.elim fun _ hV => hV.elim fun _ hu => hu.elim fun _ hv =>
    hv.elim fun T hT => (hT.2.1 δ _).symm.trans
      ((congrArg (T δ) (hT.1 f)).trans (hT.2.2 δ _))

set_option maxHeartbeats 600000 in
theorem properSum_eq (hu : e.dual.twist = 1)
    (h : e.datum.s ∉ center e.dual.toMatrixLGroup)
    {R : A.Rows} (hm : D.Matched R) (δ : stableGeom e.Y) :
    D.properSum δ = A.individual R δ.val := by
  obtain ⟨σ, hσ, -⟩ := D.representatives hu h
  apply LinearMap.ext
  intro f
  refine ((individual_apply R δ f).trans (Eq.trans ?_ (D.properSum_apply δ f).symm)).symm
  exact Fintype.sum_equiv σ _ _ fun k =>
    congrArg₂ (· * ·) (D.weight_eq hm k (σ k) (hσ k)) (D.lower_eq hm k (σ k) (hσ k) δ f)

/-- The quasi-split defining equations (6.2) and (6.3), with the ordinary
extension (6.1) on the transferred argument. -/
def Equations (I : Dist M.tests →ₗ[ℂ] Dist X.tests)
    (IE S : stableGeom e.Y →ₗ[ℂ] Dist X.tests) : Prop :=
  ∀ δ, IE δ = D.properSum δ + S δ ∧ IE δ = I (e.transfer.dualMap δ.val)

/-- The shared presentation, with all the ambient parameters retained. -/
def common (A : AmbientTransfers X e) (R : A.Rows)
    (hu : e.dual.twist = 1) (h : e.datum.s ∉ center e.dual.toMatrixLGroup)
    (small : ∀ k, SmallerTarget (A.E.target k).Y n) : ArthurIndividualData A n where
  K := A.E.K
  rep := A.E.rep
  elliptic := A.E.elliptic
  proper _ := proper_of_nonprincipal A hu h _
  covers z hz _ := A.E.covers z hz (by simp)
  target := A.E.target
  levi := A.levi
  smaller := small
  lower := R

theorem common_matched (R : A.Rows) (hu : e.dual.twist = 1)
    (h : e.datum.s ∉ center e.dual.toMatrixLGroup)
    (small : ∀ k, SmallerTarget (A.E.target k).Y n) :
    (common A R hu h small).Matched R := by
  intro k j hkj
  have hkk : A.E.placement.identify ((A.E.rep k).val * (A.E.rep k).val⁻¹) ∈
      parameterCenter A.E.G := by simp
  have h' : k = j := (A.E.covers _ (A.E.elliptic k) (by simp)).unique hkk hkj
  subst j
  exact ⟨⟨1, (A.E.entry k).datum.aut.one_mem⟩, (A.E.target k).Y, LinearMap.id, LinearMap.id, R k,
    fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

variable {t : LocalTriplet X} {L : SourceLevi X M}

/-- The supplementary distribution forced by Arthur's equations is the
individual difference on *all* stable geometric arguments. -/
theorem supplementary_eq (C : ComparisonInputs t L) (i : C.E.Idx)
    (D : ArthurIndividualData (C.E.ambient i) t.dimSC)
    (hu : (C.E.levi i).dual.twist = 1)
    (h : (C.E.levi i).datum.s ∉ center (C.E.levi i).dual.toMatrixLGroup)
    (hm : D.Matched (C.stable i))
    {IE S : stableGeom (C.E.levi i).Y →ₗ[ℂ] Dist X.tests}
    (he : D.Equations C.invariant.integral IE S) (δ : stableGeom (C.E.levi i).Y) :
    S δ = individualDifference C i δ.val := by
  rw [individualDifference, LinearMap.sub_apply, LinearMap.comp_apply,
    ← D.properSum_eq hu h hm, ← (he δ).2, (he δ).1, add_sub_cancel_left]

theorem equations_individual (C : ComparisonInputs t L) (i : C.E.Idx)
    (D : ArthurIndividualData (C.E.ambient i) t.dimSC)
    (hu : (C.E.levi i).dual.twist = 1)
    (h : (C.E.levi i).datum.s ∉ center (C.E.levi i).dual.toMatrixLGroup)
    (hm : D.Matched (C.stable i)) :
    D.Equations C.invariant.integral
      ((C.invariant.integral.comp (C.E.levi i).transfer.dualMap).comp
        (stableGeom (C.E.levi i).Y).subtype)
      ((individualDifference C i).comp (stableGeom (C.E.levi i).Y).subtype) := by
  intro δ
  refine ⟨?_, rfl⟩
  simp only [D.properSum_eq hu h hm, individualDifference, LinearMap.comp_apply,
    Submodule.subtype_apply, LinearMap.sub_apply]
  rw [add_comm, sub_add_cancel]

end ArthurIndividualData
end Langlands.Stabilization.Geometric
