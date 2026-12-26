import Langlands.Endoscopy.Weighted.FacetHeightLawInputs
import Langlands.Endoscopy.Weighted.FacetGradeAction
import Langlands.Endoscopy.Weighted.FacetSubsystemLatticeProof

/-! # Centralizers of embedded grades along chart inclusions

`InclusionCentralizerStatement` is a single-field assertion about a chart
inclusion `i : U.Inclusion U₀` of full fixers at a position `v`: an element of
the larger full fixer that fixes every grade of the smaller group, embedded by
extension by zero, acts on each enclosing grade as an element of the grade
kernel of the smaller full fixer.

`inclusionImage_of_centralizer` proves `InclusionImageStatement` (module
`FacetHeightLawInputs`) from this assertion over each of the two fields. The
two realizations share the residual groups, so an element of one compact and a
lift of its reduction in the other compact induce the same permutations of the
grades of the position; on the enclosing grade the two actions differ by an
element of the residual group that fixes the embedded grades
(`Inherited.At.Inclusion.embed_action`, module `FacetGradeAction`), and the
assertion supplies an element of the grade kernel absorbing the difference. -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u u' w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

/-- **Centralizers of embedded grades.** Let `i : U.Inclusion U₀` be a chart
inclusion of the full fixers at a position `v` of an inherited realization
with roots `R` into one with roots `R₀ ⊇ R`, over the same tame data. If an
element `y` of the larger full fixer fixes the image of every grade of the
smaller group under extension by zero, then on the enclosing grade of depth `d`
it acts as an element `x` of the smaller full fixer that acts trivially on all
grades of the smaller group.

This is not stated in Waldspurger 2009: §5.3, (6), identifies the action of an
element of a Levi subgroup on the grades of the Levi with its action through the
reductive quotient of the enclosing group. The assertion is the expected
consequence of the structure of reductive quotients in good residue
characteristic: an element of the reductive quotient of the larger group at `v`
centralizing the reduced toral grades lies in the reduction of the maximal
bounded subgroup of the common torus, which belongs to the smaller full fixer,
and its action on the grades of the smaller group is trivial when it fixes their
root components. -/
def InclusionCentralizerStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R R₀ S : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
    {t : Transport R k} {t₀ : Transport R₀ k} {v₀ v : ToralPoint D ℚ} {d : ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    t.Invariant e → t.Position v₀ → t.Position v →
    t₀.Invariant e → t₀.Position v₀ → t₀.Position v →
    ∀ {Y : Inherited t S W v₀ e P} {Y₀ : Inherited t₀ S W v₀ e P}
      {Z : Residual t v} {Z₀ : Residual t₀ v} {U : Y.At Z} {U₀ : Y₀.At Z₀}
      (i : U.Inclusion U₀) (y : U₀.compact.K),
    (∀ (d' : ℚ) (z : t.grade v d'),
      U₀.action d' y (i.transport.gradeEmbedding v d' z) = i.transport.gradeEmbedding v d' z) →
    ∃ x : U.compact.K, U.gradePerm x = 1 ∧ i.action d x = U₀.action d y

/-- Along chart inclusions over two fields with the same common data and
residual groups, the image of the joint permutations of the first compact lies
in that of the second, given `InclusionCentralizerStatement` over the second
field. -/
theorem jointPerm_range_le_of_centralizer (h' : InclusionCentralizerStatement.{i,x,y,r,u',w})
    {D : BasedDatum.{i,x,y}} {I R R₀ S : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {A' : FieldFrame k F'} {B' : TameFrame A'} {P' : TameGrading B'}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
    {t : Transport R k} {t₀ : Transport R₀ k} {v₀ v : ToralPoint D ℚ} {d : ℚ} {N : ℕ}
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (he : t.Invariant e) (h₀ : t.Position v₀) (hv : t.Position v)
    (he₀ : t₀.Invariant e) (h₀₀ : t₀.Position v₀) (hv₀ : t₀.Position v)
    {Y : Inherited t S W v₀ e P} {Y' : Inherited t S W v₀ e P'}
    {Y₀ : Inherited t₀ S W v₀ e P} {Y₀' : Inherited t₀ S W v₀ e P'}
    {Z : Residual t v} {Z₀ : Residual t₀ v} {U : Y.At Z} {U' : Y'.At Z}
    {U₀ : Y₀.At Z₀} {U₀' : Y₀'.At Z₀} (i : U.Inclusion U₀) (i' : U'.Inclusion U₀') :
    (i.jointPerm d).range ≤ (i'.jointPerm d).range := by
  rintro _ ⟨x, rfl⟩
  -- a lift in the second compact of the reduction of `x`
  obtain ⟨x₁, hx₁⟩ := U'.compact.onto (U.compact.red x)
  have hc := subsystemLatticeStatement i.restricts Y₀.f Y.f
  have hc' := subsystemLatticeStatement i'.restricts Y₀'.f Y'.f
  -- the discrepancy on the enclosing grades, lifted to the second enclosing compact
  obtain ⟨y, hy⟩ := U₀'.compact.onto
    ((U₀'.compact.red (i'.map x₁))⁻¹ * U₀.compact.red (i.map x))
  have hfix : ∀ (d' : ℚ) (z : t.grade v d'),
      U₀'.action d' y (i'.transport.gradeEmbedding v d' z) =
        i'.transport.gradeEmbedding v d' z := by
    intro d' z
    have hxz : U.action d' x z = U'.action d' x₁ z := by
      change U.compact.red x • z = U'.compact.red x₁ • z
      rw [hx₁]
    have key : U₀.compact.red (i.map x) • i'.transport.gradeEmbedding v d' z =
        U₀'.compact.red (i'.map x₁) • i'.transport.gradeEmbedding v d' z :=
      (i.embed_action hc x z).symm.trans
        ((congrArg (i.transport.gradeEmbedding v d') hxz).trans (i'.embed_action hc' x₁ z))
    change U₀'.compact.red y • i'.transport.gradeEmbedding v d' z = _
    rw [hy, mul_smul, key, inv_smul_smul]
  obtain ⟨x₂, hg, ha⟩ : ∃ x₂ : U'.compact.K,
      U'.gradePerm x₂ = 1 ∧ i'.action d x₂ = U₀'.action d y :=
    h' hp hr he h₀ hv he₀ h₀₀ hv₀ i' y hfix
  refine ⟨x₁ * x₂, ?_⟩
  change (U'.gradePerm (x₁ * x₂), i'.action d (x₁ * x₂)) = (U.gradePerm x, i.action d x)
  rw [map_mul, map_mul, hg, mul_one, ha]
  refine Prod.ext ?_ ?_
  · change (fun d' => MulAction.toPermHom Z.H (t.grade v d') (U'.compact.red x₁)) =
      fun d' => MulAction.toPermHom Z.H (t.grade v d') (U.compact.red x)
    rw [hx₁]
  · change MulAction.toPermHom Z₀.H (t₀.grade v d) (U₀'.compact.red (i'.map x₁)) *
        MulAction.toPermHom Z₀.H (t₀.grade v d) (U₀'.compact.red y) =
      MulAction.toPermHom Z₀.H (t₀.grade v d) (U₀.compact.red (i.map x))
    rw [hy, ← map_mul, mul_inv_cancel_left]

/-- `InclusionImageStatement` follows from `InclusionCentralizerStatement` over
each of the two fields. -/
theorem inclusionImage_of_centralizer (h : InclusionCentralizerStatement.{i,x,y,r,u,w})
    (h' : InclusionCentralizerStatement.{i,x,y,r,u',w}) :
    InclusionImageStatement.{i,x,y,r,u,u',w} := by
  intro D I R R₀ S k _ _ F _ _ _ _ F' _ _ _ _ A B P A' B' P' V _ _ _ e W t t₀ v₀ v d N
    hp hr he h₀ hv he₀ h₀₀ hv₀ Y Y' Y₀ Y₀' Z Z₀ U U' U₀ U₀' i i'
  exact le_antisymm (jointPerm_range_le_of_centralizer h' hp hr he h₀ hv he₀ h₀₀ hv₀ i i')
    (jointPerm_range_le_of_centralizer h hp hr he h₀ hv he₀ h₀₀ hv₀ i' i)

end Langlands.Endoscopy.Weighted.Facet
