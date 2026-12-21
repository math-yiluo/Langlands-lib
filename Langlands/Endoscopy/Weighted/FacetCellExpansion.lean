import Langlands.Endoscopy.Weighted.FacetDoubleCosets
import Langlands.Endoscopy.Weighted.FacetInheritedParabolic

/-! # The orbital integral of a parabolic weight over the cells of a double coset decomposition -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology QuotientIntegration Langlands.Ngo.Nonstandard
open ActionOrbital
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 180000

variable {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {v₀ v : ToralPoint D ℚ} {d : ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {Y : Inherited t S W v₀ e P} {Z : Residual t v}

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
private local instance pt : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
private local instance ms : MeasurableSpace (rationalPoints G) := borel _
private local instance tg [LocallyOfFiniteType G.X.hom] : IsTopologicalGroup (rationalPoints G) :=
  rationalPoint_isTopologicalGroup F G
private local instance qm [LocallyOfFiniteType G.X.hom] (H : Subgroup (rationalPoints G)) :
    MeasurableSpace (LeftQuotient H) := borel _
private local instance rm : MeasurableSpace (t.relative e S T) := borel _
private local instance rb : BorelSpace (t.relative e S T) := ⟨rfl⟩

namespace Inherited.Parabolic

variable (J : Y.Parabolic T q) (z : RationalLie.Space Y.M.G)

/-- Mass of the intersection of the Levi with the conjugated compact, for the Haar measure of
the Levi normalized by its integral model. -/
def leviMass (U : Y.At Z) (n : rationalPoints Y.C.G) : ℝ :=
  (RationalLie.groupHaar J.model).real {l | n⁻¹ * rationalPoints.map J.l l * n ∈ U.compact.K}

/-- The face weight `v^Q_M` as a function on the orbit quotient in `G`. -/
def orbitWeight
    (hz : stabilizer (rationalPoints Y.C.G) (Lie.targetMapLinear Y.i F z) ≤
      (rationalPoints.map Y.i).range)
    (hL : J.centralizer z ≤ (rationalPoints.map J.j).range) :
    LeftQuotient (stabilizer (rationalPoints Y.C.G) (Lie.targetMapLinear Y.i F z)) → ℝ :=
  descend _ (fun g => J.weight z hL g (Quotient.mk _ 1)) (by
    intro h g
    obtain ⟨m, hm⟩ := hz h.property
    unfold weight vertices
    simp only [descend_mk, map_one, one_mul, ← hm, LocalParabolics.vertex_mul,
      add_sub_add_left_eq_sub])

/-- A function on `G(F)` invariant under left translation by `Q(F) = L(F) U(F)`, as a function
on the orbit quotient in `G`. -/
def orbitDescend
    (hz : stabilizer (rationalPoints Y.C.G) (Lie.targetMapLinear Y.i F z) ≤
      (rationalPoints.map Y.i).range)
    (Φ : rationalPoints Y.C.G → ℂ)
    (hΦ : ∀ l b g, Φ (rationalPoints.map J.l l * J.unipotent b * g) = Φ g) :
    LeftQuotient (stabilizer (rationalPoints Y.C.G) (Lie.targetMapLinear Y.i F z)) → ℂ :=
  descend _ Φ (by
    intro h g
    obtain ⟨m, hm⟩ := hz h.property
    have he : rationalPoints.map Y.i m =
        rationalPoints.map J.l (rationalPoints.map J.j m) * J.unipotent 1 := by
      rw [map_one, mul_one, ← J.inclusion]
      simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
    rw [← hm, he]
    exact hΦ _ _ g)

/-- The orbital integral over `T_z \ G(F)` of the inflated test, the face weight `v^Q_M` and a
left `Q(F)`-invariant function `Φ`, with the discriminant factor of `z` in `G`. -/
def orbitIntegral
    (hz : stabilizer (rationalPoints Y.C.G) (Lie.targetMapLinear Y.i F z) ≤
      (rationalPoints.map Y.i).range)
    (hL : J.centralizer z ≤ (rationalPoints.map J.j).range)
    (m : OrbitMeasure Y.base.model (Lie.targetMapLinear Y.i F z)) (U : Y.At Z)
    (φ : t.grade v d → ℂ) (Φ : rationalPoints Y.C.G → ℂ)
    (hΦ : ∀ l b g, Φ (rationalPoints.map J.l l * J.unipotent b * g) = Φ g) : ℂ :=
  let f := Y.f.inflate (U.compact.range_eq d) φ
  (lieDiscriminantFactor F (Lie.targetMapLinear Y.i F z) : ℂ) *
    ∫ q, orbitFunction (rationalPoints Y.C.G) (Lie.targetMapLinear Y.i F z) f q *
      (J.orbitWeight z hz hL q : ℂ) * J.orbitDescend z hz Φ hΦ q ∂m.ν

end Inherited.Parabolic

/-- **The cell expansion of a parabolic orbital integral** (Waldspurger 2009, §6.9, (14), by the
computation of the proof of Lemma 5.3). Let `J` be a rational parabolic `Q = L N` of `G` with
Levi `L` containing `M`, let `K` be the compact open subgroup `U.compact.K` of the position `U`,
and let the cells `Q(F) n_j K` of the representatives `r j` partition `G(F)` (`J.Cells i r`).
For a regular element `z` of the Lie algebra of `M` whose stabilizers in `G` and in `L` lie in
`M` and `L`, any orbit measures on `T_z \ G(F)` and `T_z \ L(F)` and any Haar measure `du` on
`N(F)`, let `Φ` be invariant under left translation by `Q(F)`, and on each cell let
`Φ(n_j x) = χ_j(H_Q(n_j x))` for `x ∈ K`. If the integrand is integrable, the orbital integral
of the test, the weight `v^Q_M` and `Φ` is `∑_j mes(L(F) ∩ n_j K n_j⁻¹)⁻¹ I_{Q,n_j}(φ, χ_j)`,
where `I_{Q,n}` is `Inherited.Parabolic.integral`, the left side of Lemma 5.4. -/
def CellExpansionStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R R₀ S T q : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
    {t₀ : Transport R₀ k} {t : Transport R k} {v₀ v : ToralPoint D ℚ} {d : ℚ}
    {Y : Inherited t S W v₀ e P} {Y₀ : Inherited t₀ S W v₀ e P}
    {Z : Residual t v} {Z₀ : Residual t₀ v} {U₀ : Y₀.At Z₀}
    (J : Y.Parabolic T q) (U : Y.At Z) (i : U.Inclusion U₀)
    {b : ℕ} {a : Fin b → CellMotion t t₀ v} (r : ∀ j, Inherited.Representative i (a j)),
    J.Cells i r →
    ∀ (z : RationalLie.Space Y.M.G) (_ : Y.M.RegularIn R z)
      (hz : stabilizer (rationalPoints Y.C.G) (Lie.targetMapLinear Y.i F z) ≤
        (rationalPoints.map Y.i).range)
      (hL : J.centralizer z ≤ (rationalPoints.map J.j).range)
      (m : OrbitMeasure Y.base.model (Lie.targetMapLinear Y.i F z))
      (mL : OrbitMeasure J.model (J.point z))
      (du : Measure (rationalPoints J.U)) [du.IsHaarMeasure]
      (φ : t.grade v d → ℂ) (Φ : rationalPoints Y.C.G → ℂ)
      (hΦ : ∀ l b g, Φ (rationalPoints.map J.l l * J.unipotent b * g) = Φ g)
      (χ : Fin b → t.flat e T → ℂ),
      (∀ j, ∀ x ∈ U.compact.K, Φ ((r j).n * x) = χ j (J.heightVector ((r j).n * x))) →
      Integrable (fun q =>
        orbitFunction (rationalPoints Y.C.G) (Lie.targetMapLinear Y.i F z)
            (Y.f.inflate (U.compact.range_eq d) φ) q *
          (J.orbitWeight z hz hL q : ℂ) * J.orbitDescend z hz Φ hΦ q) m.ν →
      J.orbitIntegral z hz hL m U φ Φ hΦ =
        ∑ j, ((J.leviMass U (r j).n : ℂ))⁻¹ * J.integral z hL mL du U (r j).n (χ j) φ

end Langlands.Endoscopy.Weighted.Facet
