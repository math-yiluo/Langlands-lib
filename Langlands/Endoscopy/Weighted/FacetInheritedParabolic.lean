import Langlands.Endoscopy.Weighted.FacetInherited
import Langlands.Endoscopy.Weighted.FacetParabolicExpansion

/-! # The parabolic formula with inherited root vectors -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology QuotientIntegration Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u u' w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {v₀ v : ToralPoint D ℚ} {d : ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {Y : Inherited t S W v₀ e P} {Z : Residual t v}

namespace Inherited

local notation "K" => SeparableClosure F

/-- A rational parabolic with roots `q` and Levi roots `T`. The two
inclusions of the original Levi agree. The same special compact determines
the height in `G` and the measure on `L`. -/
structure Parabolic (Y : Inherited t S W v₀ e P) (T q : Set D.I) where
  contains : S ⊆ T
  sub : T ⊆ R
  roots : q ⊆ R
  L : Chart T P
  j : Y.M.G ⟶ L.G
  l : L.G ⟶ Y.C.G
  inclusion : j ≫ l = Y.i
  restricts : Y.C.Restricts L sub l
  retains : L.Restricts Y.M contains j
  Q : LocalParabolic Y.base.model l
  [affineQ : IsAffineHom Q.P.X.hom]
  lie (X : ToralPoint D K) (z : R → K) :
    Y.C.expand (X, z) ∈ LinearMap.range (Lie.targetMapLinear Q.p K) ↔
      ∀ a : R, a.val ∉ q → z a = 0
  U : GroupScheme (Spec (CommRingCat.of F))
  [affineU : IsAffine U.X.left]
  [finiteTypeU : LocallyOfFiniteType U.X.hom]
  u : U ⟶ Q.P
  radical : IsUnipotentRadical u
  model : IntegralModel ↥𝒪[F] F L.G
  compact : model.integralPoints = Y.base.model.integralPoints.comap (rationalPoints.map l)
  height : Function.Bijective (L.eval t e)

attribute [instance] Parabolic.affineU Parabolic.finiteTypeU

namespace Parabolic

variable (J : Y.Parabolic T q)

/-- The rational height of `Q` in the common Euclidean flat. -/
def heightVector (g : rationalPoints Y.C.G) : t.flat e T :=
  (LinearEquiv.ofBijective (J.L.eval t e) J.height).symm (J.Q.height g)

omit [FiniteDimensional ℝ V] in
theorem eval_heightVector (g : rationalPoints Y.C.G) :
    J.L.eval t e (J.heightVector g) = J.Q.height g :=
  (LinearEquiv.ofBijective (J.L.eval t e) J.height).apply_symm_apply _

/-- Parabolics with Levi `M` lying in `Q`. -/
abbrev Chambers := {a : Fin (Y.parabolics.n + 1) //
  SubgroupFunctor.range (Y.parabolics.chart a).p ≤ SubgroupFunctor.range J.Q.p}

variable (z : RationalLie.Space Y.M.G)

abbrev point := Lie.targetMapLinear J.j F z
abbrev centralizer := stabilizer (rationalPoints J.L.G) (J.point z)

/-- Project the ambient vertices to the relative flat of `M` in `L`.
Subtract one common vertex to descend to the orbit quotient. -/
def vertices (hz : J.centralizer z ≤ (rationalPoints.map J.j).range)
    (g : rationalPoints Y.C.G) : LeftQuotient (J.centralizer z) → J.Chambers → t.relative e S T :=
  let p := Y.M.project t e Y.height T
  descend (J.centralizer z) (fun a b =>
    Y.parabolics.vertex p (rationalPoints.map J.l a * g) b.val -
    Y.parabolics.vertex p (rationalPoints.map J.l a * g) 0) (by
      intro h a
      obtain ⟨m, hm⟩ := hz h.property
      have he : rationalPoints.map J.l h.val = rationalPoints.map Y.i m := by
        rw [← hm, ← J.inclusion]
        simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
      funext b
      rw [map_mul, he, mul_assoc, LocalParabolics.vertex_mul, LocalParabolics.vertex_mul,
        add_sub_add_left_eq_sub])

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
private local instance pt : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
private local instance ms : MeasurableSpace (rationalPoints G) := borel _
private local instance tg [LocallyOfFiniteType G.X.hom] : IsTopologicalGroup (rationalPoints G) :=
  rationalPoint_isTopologicalGroup F G
private local instance qm [LocallyOfFiniteType G.X.hom] (H : Subgroup (rationalPoints G)) :
    MeasurableSpace (LeftQuotient H) := borel _
private local instance rm : MeasurableSpace (t.relative e S T) := borel _
private local instance rb : BorelSpace (t.relative e S T) := ⟨rfl⟩

/-- The actual face weight on the translated Levi quotient. -/
def weight (hz : J.centralizer z ≤ (rationalPoints.map J.j).range)
    (g : rationalPoints Y.C.G) (a : LeftQuotient (J.centralizer z)) : ℝ :=
  arthurWeight volume (J.vertices z hz g a)

/-- Evaluate the test after inverse conjugation, first by the Levi
variable and then by the ambient translation. -/
def test (f : RationalLie.Space Y.C.G → ℂ) (g : rationalPoints Y.C.G) :
    LeftQuotient (J.centralizer z) → ℂ :=
  descend (J.centralizer z)
    (fun a => f (g⁻¹ • Lie.targetMapLinear J.l F (a⁻¹ • J.point z))) (by
      intro h a
      have hh : h.val⁻¹ • J.point z = J.point z :=
        mem_stabilizer_iff.mp ((J.centralizer z).inv_mem h.property)
      rw [mul_inv_rev, mul_smul, hh])

/-- Map of the radical into the ambient group. -/
abbrev unipotent := rationalPoints.map (J.u ≫ J.Q.p)

/-- Mass of the intersection of the radical with the conjugated compact. -/
def radicalMass (U : Y.At Z) (n : rationalPoints Y.C.G)
    (du : Measure (rationalPoints J.U)) : ℝ :=
  du.real {b | n⁻¹ * J.unipotent b * n ∈ U.compact.K}

/-- The left hand side of Waldspurger C, Lemma 5.4. -/
def integral (hz : J.centralizer z ≤ (rationalPoints.map J.j).range)
    (m : OrbitMeasure J.model (J.point z)) (du : Measure (rationalPoints J.U))
    (U : Y.At Z) (n : rationalPoints Y.C.G) (χ : t.flat e T → ℂ) (φ : t.grade v d → ℂ) : ℂ :=
  let f := Y.f.inflate (U.compact.range_eq d) φ
  (lieDiscriminantFactor F (Lie.targetMapLinear Y.i F z) : ℂ) / J.radicalMass U n du *
    ∫ x in (U.compact.K : Set (rationalPoints Y.C.G)),
      ∫ a, ∫ b, J.test z f (J.unipotent b * n * x) a *
        J.weight z hz (J.unipotent b * n * x) a * χ (J.heightVector (n * x))
        ∂du ∂m.ν ∂(RationalLie.groupHaar Y.base.model)

end Parabolic
end Inherited

namespace Inherited

variable {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {v₀ v v' : ToralPoint D ℚ} {d : ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {Y : Inherited t S W v₀ e P} {Z : Residual t v} {Z' : Residual t v'}

/-- A representative in the special compact moves the compact open and
the inflated test to those at the indicated second position. -/
structure At.Moves (U : Y.At Z) (U' : Y.At Z') (n : rationalPoints Y.C.G)
    (φ : t.grade v d → ℂ) (ψ : t.grade v' d → ℂ) : Prop where
  integral : n ∈ Y.base.model.integralPoints
  group (g : rationalPoints Y.C.G) : g ∈ U'.compact.K ↔ n⁻¹ * g * n ∈ U.compact.K
  test (X : RationalLie.Space Y.C.G) :
    Y.f.inflate (U'.compact.range_eq d) ψ X =
      Y.f.inflate (U.compact.range_eq d) φ (n⁻¹ • X)

private local instance pt {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] :
    TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
private local instance ms {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] :
    MeasurableSpace (rationalPoints G) := borel _

/-- The local realization of the right hand side is fixed before the
regular element and the measures. The ambient term has coefficient `c`. -/
def Parabolic.Expands (J : Y.Parabolic T q) (U : Y.At Z) (n : rationalPoints Y.C.G)
    (χ : t.flat e T → ℂ) (φ : t.grade v d → ℂ) (c : ℂ) {b : ℕ}
    (a : Fin b → Correction t S) : Prop :=
  ∃ L : ∀ j, Y.Lower (a j),
    ∀ z : RationalLie.Space Y.M.G, Y.M.RegularIn R z →
    ∀ (hz : stabilizer (rationalPoints Y.C.G) (Lie.targetMapLinear Y.i F z) ≤
        (rationalPoints.map Y.i).range)
      (m : OrbitMeasure Y.base.model (Lie.targetMapLinear Y.i F z))
      (hL : J.centralizer z ≤ (rationalPoints.map J.j).range)
      (mL : OrbitMeasure J.model (J.point z))
      (du : Measure (rationalPoints J.U)) [du.IsHaarMeasure],
    ∃ (h : ∀ j, stabilizer (rationalPoints (L j).L.G) (Lie.targetMapLinear (L j).j F z) ≤
        (rationalPoints.map (L j).j).range)
      (m' : ∀ j, OrbitMeasure (L j).base.model (Lie.targetMapLinear (L j).j F z)),
    J.integral z hL mL du U n χ φ =
      c * U.value z hz m φ + ∑ j, (a j).coefficient * (L j).value z (h j) (m' j)

end Inherited

/-- One summand for one parabolic and one normalizer representative.
The descent stops at the Levi of that parabolic. -/
def InheritedParabolicStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {A' : FieldFrame k F'} {B' : TameFrame A'} {P' : TameGrading B'}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I} {t : Transport R k}
    {v₀ v v' : ToralPoint D ℚ} {d : ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    t.Invariant e → t.Position v₀ → t.Position v → t.Position v' →
    Finite (t.grade v d) → Finite (t.grade v' d) →
    ∀ {Y : Inherited t S W v₀ e P} {Y' : Inherited t S W v₀ e P'}
      {Z : Residual t v} {Z' : Residual t v'}
      (J : Y.Parabolic T q) (J' : Y'.Parabolic T q)
      (U : Y.At Z) (U' : Y'.At Z) (D₁ : Y.At Z') (D₂ : Y'.At Z')
      (n : rationalPoints Y.C.G) (n' : rationalPoints Y'.C.G)
      (φ : t.grade v d → ℂ) (ψ : t.grade v' d → ℂ),
    U.Moves D₁ n φ ψ → U'.Moves D₂ n' φ ψ →
    ∀ χ : t.flat e T → ℂ,
    ∃ (c : ℂ) (b : ℕ) (a : Fin b → Correction t S),
      (T ≠ R → c = 0) ∧ (∀ j, (a j).roots ⊆ T) ∧
      J.Expands U n χ φ c a ∧ J'.Expands U' n' χ φ c a ∧
      (t.Admissible v₀ 0 → t.Admissible v' d →
        ∀ j, (a j).transport.Admissible (a j).position (a j).depth)


namespace Realization

variable {D : BasedDatum.{i,x,y}} {R S T q : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {v₀ v v' : ToralPoint D ℚ} {d : ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words R}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {Y : Realization t S W v₀ e P} {Z : Residual t v} {Z' : Residual t v'}

/-- The parabolic, its Levi and the measure model do not change. -/
def Parabolic.inherited (J : Y.Parabolic T q) : Y.inherited.Parabolic T q where
  contains := J.contains
  sub := J.sub
  roots := J.roots
  L := J.L
  j := J.j
  l := J.l
  inclusion := J.inclusion
  restricts := J.restricts
  retains := J.retains
  Q := J.Q
  affineQ := J.affineQ
  lie := J.lie
  U := J.U
  u := J.u
  radical := J.radical
  model := J.model
  compact := J.compact
  height := J.height

omit [FiniteDimensional ℝ V] in
theorem Parabolic.eval_heightVector (J : Y.Parabolic T q) (g : rationalPoints Y.C.G) :
    J.L.eval t e (J.heightVector g) = J.Q.height g :=
  J.inherited.eval_heightVector g

omit [FiniteDimensional ℝ V] in
theorem At.Moves.inherited {U : Y.At Z} {D₁ : Y.At Z'} {n : rationalPoints Y.C.G}
    {φ : t.grade v d → ℂ} {ψ : t.grade v' d → ℂ} (h : U.Moves D₁ n φ ψ) :
    U.inherited.Moves D₁.inherited n φ ψ :=
  ⟨h.integral, h.group, h.test⟩

theorem Parabolic.expands_of_inherited {J : Y.Parabolic T q} {U : Y.At Z}
    {n : rationalPoints Y.C.G} {χ : t.flat e T → ℂ} {φ : t.grade v d → ℂ}
    {c : ℂ} {b : ℕ} {a : Fin b → Correction t S}
    (h : J.inherited.Expands U.inherited n χ φ c a) : J.Expands U n χ φ c a := by
  obtain ⟨L, hL⟩ := h
  exact ⟨fun j => Y.ofInheritedLower (L j), hL⟩

end Realization

theorem parabolicExpansion_of_inherited (h : InheritedParabolicStatement.{i,x,y,r,u,u',w}) :
    ParabolicExpansionStatement.{i,x,y,r,u,u',w} := by
  intro D R S T q k _ _ F _ _ _ _ F' _ _ _ _ A B P A' B' P' V _ _ _ e W t v₀ v v' d N
    hp hr he h₀ hv hv' hd hd' Y Y' Z Z' J J' U U' D₁ D₂ n n' φ ψ hn hn' χ
  obtain ⟨c, b, a, hc, ha, h₁, h₂, _⟩ := h hp hr he h₀ hv hv' hd hd' J.inherited J'.inherited
    U.inherited U'.inherited D₁.inherited D₂.inherited n n' φ ψ hn.inherited hn'.inherited χ
  exact ⟨c, b, a, hc, ha, J.expands_of_inherited h₁, J'.expands_of_inherited h₂⟩

end Langlands.Endoscopy.Weighted.Facet
