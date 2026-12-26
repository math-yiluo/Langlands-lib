import Langlands.Endoscopy.Weighted.FacetCellCovering
import Langlands.Endoscopy.Weighted.FacetQuotients
import Langlands.Endoscopy.Weighted.FacetModelImage
import Langlands.Endoscopy.Weighted.FacetCarryingLattices

/-! # Reducing the cell covering to normalizer representatives -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 180000

section Motion

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {t : Transport R k} {v w : ToralPoint D ℚ} {g : rationalPoints C.G}

namespace Chart.Carries

/-- The additive isomorphism of lattices given by the action of `g`. -/
def latticeEquiv (hg : C.Carries v w g) (f : C.Coordinates) (d : ℚ) :
    f.lattice v d ≃+ f.lattice w d where
  toFun X := ⟨g • X.val, (hg.smul_mem_lattice_iff f d X.val).mpr X.property⟩
  invFun Y := ⟨g⁻¹ • Y.val,
    (hg.smul_mem_lattice_iff f d _).mp (by rw [smul_inv_smul]; exact Y.property)⟩
  left_inv X := Subtype.ext (inv_smul_smul g X.val)
  right_inv Y := Subtype.ext (smul_inv_smul g Y.val)
  map_add' X Y := Subtype.ext (rationalAdjoint_add g X.val Y.val)

theorem latticeEquiv_apply (hg : C.Carries v w g) (f : C.Coordinates) (d : ℚ)
    (X : f.lattice v d) : (hg.latticeEquiv f d X).val = g • X.val := rfl

/-- The induced isomorphism of the quotients by the strict lattices. -/
def gradeQuotientEquiv (hg : C.Carries v w g) (f : C.Coordinates) (d : ℚ) :
    f.GradeQuotient v d ≃+ f.GradeQuotient w d :=
  QuotientAddGroup.congr _ _ (hg.latticeEquiv f d) (by
    ext Y
    simp only [AddSubgroup.mem_map, AddSubgroup.mem_comap, AddSubgroup.coe_subtype]
    constructor
    · rintro ⟨X, hX, rfl⟩
      exact (hg.smul_mem_strict_iff f d X.val).mpr hX
    · intro hY
      refine ⟨(hg.latticeEquiv f d).symm Y, ?_, (hg.latticeEquiv f d).apply_symm_apply Y⟩
      apply (hg.smul_mem_strict_iff f d _).mp
      change g • g⁻¹ • Y.val ∈ f.strict w d
      rw [smul_inv_smul]
      exact hY)

/-- The grade maps induced by `g` through the identifications of the quotients
with the common grades. -/
def gradeMap (hg : C.Carries v w g) (hc : C.Realizes t) (hv : t.Position v)
    (hw : t.Position w) (f : C.Coordinates) (d : ℚ) : t.grade v d ≃+ t.grade w d :=
  ((hc.gradeEquiv d hv f).symm.trans (hg.gradeQuotientEquiv f d)).trans (hc.gradeEquiv d hw f)

/-- In a realized chart, a rational point carrying one fixed position to another
is a graded motion. -/
theorem gradedMotion (hg : C.Carries v w g) (hc : C.Realizes t) (hv : t.Position v)
    (hw : t.Position w) (f : C.Coordinates) :
    Chart.GradedMotion f v w g (hg.gradeMap hc hv hw f) where
  carries := hg
  lattice := hg.smul_mem_lattice_iff f
  leading d X a ha := by
    have h1 : (hc.gradeEquiv d hv f).symm a = QuotientAddGroup.mk X := by
      rw [AddEquiv.symm_apply_eq]
      exact Subtype.ext ha.symm
    simp only [gradeMap, AddEquiv.trans_apply, h1]
    rfl

end Chart.Carries
end Motion

section Cells

variable {D : BasedDatum.{i,x,y}} {I R R₀ S T q : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {t₀ : Transport R₀ k} {v₀ v : ToralPoint D ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {Y : Inherited t S W v₀ e P} {Z : Residual t v}

local instance cellTopology (C : Chart R P) : TopologicalSpace (rationalPoints C.G) :=
  rationalPointTopology F C.G.X

local instance cellTopologicalGroup (C : Chart R P) : IsTopologicalGroup (rationalPoints C.G) :=
  rationalPoint_isTopologicalGroup F C.G

namespace Inherited.Parabolic

variable (J : Y.Parabolic T q)

/-- Every rational point of the parabolic is the product of a rational point of
the Levi and a rational point of the unipotent radical. -/
theorem map_mem_leviRadical (z : rationalPoints J.Q.P) :
    rationalPoints.map J.Q.p z ∈ J.leviRadical := by
  obtain ⟨U', r', qr, hr', -, hlq, hker⟩ := J.Q.levi.exists_unipotentRadical_retraction
  let m := rationalPoints.map qr z
  have hcomp : rationalPoints.map qr (rationalPoints.map J.Q.l m) = m := by
    rw [rationalPoints.map_apply, rationalPoints.map_apply, Category.assoc,
      ← Grp.comp_hom_hom, hlq]
    rfl
  have hy : ((rationalPoints.map J.Q.l m)⁻¹ * z) ≫ qr.hom.hom = 1 := by
    change rationalPoints.map qr ((rationalPoints.map J.Q.l m)⁻¹ * z) = 1
    rw [map_mul, map_inv, hcomp, inv_mul_cancel]
  have hmem := (hker _ _).mp hy
  rw [← J.radical.range_eq hr'.1] at hmem
  obtain ⟨b, hb⟩ := SubgroupFunctor.mem_range.mp hmem
  refine ⟨m, b, ?_⟩
  have hx : rationalPoints.map J.Q.p (rationalPoints.map J.Q.l m) = rationalPoints.map J.l m := by
    conv => rhs; rw [← J.Q.inclusion]
    simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
  have hu : rationalPoints.map J.Q.p (rationalPoints.map J.u b) = J.unipotent b := by
    simp only [unipotent, rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
  have hb' : rationalPoints.map J.u b = (rationalPoints.map J.Q.l m)⁻¹ * z := hb
  rw [← hx, ← hu, ← map_mul, hb', mul_inv_cancel_left]

variable (U : Y.At Z)

/-- Cells are stable under left multiplication by rational points of the parabolic. -/
theorem mul_mem_cell {n g p : rationalPoints Y.C.G} (hp : p ∈ J.leviRadical)
    (hg : g ∈ J.cell U n) : p * g ∈ J.cell U n := by
  obtain ⟨p', hp', hk⟩ := (J.mem_cell_iff U).1 hg
  refine (J.mem_cell_iff U).2 ⟨p * p', J.leviRadical.mul_mem hp hp', ?_⟩
  have e : n⁻¹ * ((p * p')⁻¹ * (p * g)) = n⁻¹ * (p'⁻¹ * g) := by group
  rw [e]
  exact hk

/-- Each cell is open: it is a union of translates of the open full fixer. -/
theorem isOpen_cell (n : rationalPoints Y.C.G) : IsOpen (J.cell U n) := by
  have he : J.cell U n = ⋃ p : J.leviRadical,
      (fun g => n⁻¹ * ((p : rationalPoints Y.C.G)⁻¹ * g)) ⁻¹' (U.compact.K : Set _) := by
    ext g
    simp only [Set.mem_iUnion, Set.mem_preimage, SetLike.mem_coe, Subtype.exists, exists_prop]
    exact J.mem_cell_iff U
  rw [he]
  exact isOpen_iUnion fun p => U.compact.isOpen.preimage
    (continuous_const.mul (continuous_const.mul continuous_id))

/-- If every rational point lies in the cell of a point with a property `Φ`,
then finitely many such points have cells covering the rational points. The
cells of the special compact `K₀` cover the compact `K₀`, and
`G(F) = Q(F) K₀`. -/
theorem exists_finite_cells (Φ : rationalPoints Y.C.G → Prop)
    (h : ∀ g, ∃ n, Φ n ∧ g ∈ J.cell U n) :
    ∃ (b : ℕ) (n : Fin b → rationalPoints Y.C.G), (∀ j, Φ (n j)) ∧
      ∀ g, ∃ j, g ∈ J.cell U (n j) := by
  classical
  choose m hm hgm using h
  have hK : IsCompact (Y.base.model.integralPoints : Set (rationalPoints Y.C.G)) :=
    Y.base.model.isCompact_integralPoints_localField
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun g => J.cell U (m g))
    (fun g => J.isOpen_cell U (m g)) (fun g _ => Set.mem_iUnion.2 ⟨g, hgm g⟩)
  refine ⟨s.card, fun j => m (s.equivFin.symm j), fun j => hm _, fun g => ?_⟩
  obtain ⟨_, ⟨z, rfl⟩, c, hc, rfl⟩ := Set.eq_univ_iff_forall.mp J.Q.covering g
  obtain ⟨g', hg', hcg'⟩ := Set.mem_iUnion₂.1 (hs hc)
  refine ⟨s.equivFin ⟨g', hg'⟩, ?_⟩
  simp only [Equiv.symm_apply_apply]
  exact J.mul_mem_cell U (J.map_mem_leviRadical z) hcg'

end Inherited.Parabolic
end Cells

/-- One field: for a maximal split torus `S` in the chart apartment satisfying the
normalizer condition of `Chart.Special` at `v₀`, every parabolic cell
`Q(F) g G_v` contains a rational point of the normalizer of `S` lying in the
special compact `K₀` (the decomposition `G(F) = Q(F) N(F) G_v` with
`N(F) = Z(F) (N(F) ∩ K₀)`, used in the proof of Waldspurger C, Lemma 3.11). -/
def NormalizerDecompositionStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
    {t : Transport R k} {v₀ v : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    t.Invariant e → t.Position v₀ → t.Position v →
    ∀ {Y : Inherited t S W v₀ e P} {Z : Residual t v} (J : Y.Parabolic T q) (U : Y.At Z)
      (H : CommGroupScheme (Spec (CommRingCat.of F))) (_ : IsAffineHom H.toGrp.X.hom)
      (a : H.toGrp ⟶ Y.C.G),
      IsMaximalSplitTorus a →
      (∀ s : GeometricLie.Points (SeparableClosure F) H.toGrp, ∃ b, s ≫ a.hom.hom = Y.C.point b) →
      (∀ n : rationalPoints Y.C.G,
        n ∈ Subgroup.normalizer ((rationalPoints.map a).range : Set (rationalPoints Y.C.G)) →
        ∃ g ∈ Y.C.reflectionGroup v₀, Y.C.Fixes v₀ g ∧ ∀ s : rationalPoints H.toGrp,
          n * rationalPoints.map a s * n⁻¹ = g * rationalPoints.map a s * g⁻¹) →
      ∀ g : rationalPoints Y.C.G, ∃ n : rationalPoints Y.C.G,
        n ∈ Subgroup.normalizer ((rationalPoints.map a).range : Set (rationalPoints Y.C.G)) ∧
        n ∈ Y.base.model.integralPoints ∧ g ∈ J.cell U n

/-- One field: a rational point `n` of the special compact `K₀` normalizing a
maximal split torus in the chart apartment can be changed on the right by an
element of `G_v` into a point `n'` of `K₀` that carries `v` to a position `w'`
fixed for both transports, preserving admissibility, in the chart and, through
the inclusion `i.j`, in the enclosing chart (the representatives `n_F` of
Waldspurger C, §3.9, and the admissibility of the target `n_R(v)`). -/
def NormalizerCarryingStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R R₀ S : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
    {t₀ : Transport R₀ k} {t : Transport R k} {v₀ v : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    t₀.Invariant e → t₀.Position v₀ → t₀.Position v →
    t.Invariant e → t.Position v₀ → t.Position v →
    ∀ {Y : Inherited t S W v₀ e P} {Y₀ : Inherited t₀ S W v₀ e P}
      {Z : Residual t v} {Z₀ : Residual t₀ v} {U₀ : Y₀.At Z₀} (U : Y.At Z) (i : U.Inclusion U₀)
      (H : CommGroupScheme (Spec (CommRingCat.of F))) (_ : IsAffineHom H.toGrp.X.hom)
      (a : H.toGrp ⟶ Y.C.G),
      IsMaximalSplitTorus a →
      (∀ s : GeometricLie.Points (SeparableClosure F) H.toGrp, ∃ b, s ≫ a.hom.hom = Y.C.point b) →
      ∀ n : rationalPoints Y.C.G,
        n ∈ Subgroup.normalizer ((rationalPoints.map a).range : Set (rationalPoints Y.C.G)) →
        n ∈ Y.base.model.integralPoints →
        ∃ (n' : rationalPoints Y.C.G) (w' : ToralPoint D ℚ),
          n⁻¹ * n' ∈ U.compact.K ∧ n' ∈ Y.base.model.integralPoints ∧
          t.Position w' ∧ t₀.Position w' ∧ (∀ d, t.Admissible v d → t.Admissible w' d) ∧
          Y.C.Carries v w' n' ∧ Y₀.C.Carries v w' (rationalPoints.map i.j n')

/-- The two normalizer statements give the cell covering. -/
theorem cellCovering_of_normalizer (hA : NormalizerDecompositionStatement.{i,x,y,r,u,w})
    (hB : NormalizerCarryingStatement.{i,x,y,r,u,w}) : CellCoveringStatement.{i,x,y,r,u,w} := by
  intro D I R R₀ S T q k _ _ F _ _ _ _ A B P V _ _ _ e W t₀ t v₀ v N hp hr ht₀ h₀v₀ h₀v ht hv₀ hv
    Y Y₀ Z Z₀ U₀ J U i
  obtain ⟨H, hH, a, ha, hapt, hnorm⟩ := Y.base.special
  have hpt : ∀ g, ∃ n, (∃ c : CellTarget t t₀ v, c.Realizes i n) ∧ g ∈ J.cell U n := by
    intro g
    obtain ⟨n, hnN, hnK, hg⟩ := hA hp hr ht hv₀ hv J U H hH a ha hapt hnorm g
    obtain ⟨n', w', hnn', hn'K, hw, hw₀, had, hc, hc₀⟩ :=
      hB hp hr ht₀ h₀v₀ h₀v ht hv₀ hv U i H hH a ha hapt n hnN hnK
    refine ⟨n', ⟨⟨w', hw, hw₀, had, hc.gradeMap Y.realizes hv hw Y.f,
      hc₀.gradeMap Y₀.realizes h₀v hw₀ Y₀.f⟩, hn'K, hc.gradedMotion Y.realizes hv hw Y.f,
      hc₀.gradedMotion Y₀.realizes h₀v hw₀ Y₀.f⟩, ?_⟩
    have hmem : n' ∈ J.cell U n :=
      (J.mem_cell_iff U).2 ⟨1, J.leviRadical.one_mem, by rw [inv_one, one_mul]; exact hnn'⟩
    rw [J.cell_eq_of_mem U hmem]
    exact hg
  obtain ⟨b, n, hn, hcov⟩ := J.exists_finite_cells U _ hpt
  choose c hc using hn
  exact ⟨b, c, n, hc, hcov⟩

end Langlands.Endoscopy.Weighted.Facet
