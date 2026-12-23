import Langlands.Endoscopy.Weighted.FacetTameDescentModel

/-! # The pieces of the geometric cyclic grading -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u

variable {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k]

local notation "kbar" => AlgebraicClosure k
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap k kbar)) G

local instance piecesAffineBaseChange {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] : IsAffineHom (extG G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap k kbar))
  infer_instance

/-- The linear action of a tame operator on the coordinates at the position
`v`: characters are moved by the weight, and the coordinate of the root `a`
is carried to the root `t.index τ a`, multiplied by the residue and by the
inertia multiplier at the depth `-v(a)`. -/
def Transport.act (t : Transport R k) (v : ToralPoint D ℚ) (τ : TameOperator k)
    (z : Residues R k) : Residues R k :=
  (z.1.comp (t.weight τ).symm.toLinearMap,
    fun b => (t.residue τ ((t.index τ).symm b) : AlgebraicClosure k) *
      τ.multiplier (-v (D.datum.root ((t.index τ).symm b))) * z.2 ((t.index τ).symm b))

/-- With trivial inertia part, the semilinear action is the linear action
after applying the Galois part coordinatewise. -/
theorem Transport.frobenius_eq_act (t : Transport R k) (v : ToralPoint D ℚ)
    {τ : TameOperator k} (hτ : τ.zeta = 1) (z : Residues R k) :
    t.frobenius τ z = t.act v τ
      (τ.gamma.toAlgHom.toRingHom.toAddMonoidHom.toIntLinearMap.comp z.1,
        fun a => τ.gamma (z.2 a)) := by
  refine Prod.ext rfl (funext fun b => ?_)
  change (t.residue τ ((t.index τ).symm b) : AlgebraicClosure k) *
      τ.gamma (z.2 ((t.index τ).symm b)) =
    (t.residue τ ((t.index τ).symm b) : AlgebraicClosure k) *
      τ.multiplier (-v (D.datum.root ((t.index τ).symm b))) * τ.gamma (z.2 ((t.index τ).symm b))
  rw [TameOperator.multiplier_eq_one_of_zeta τ hτ, mul_one]

/-- The split coordinates realize the transport data at the position `v`:
for every tame operator there is an automorphism `lift ϑ ∘ Ad g` of the
geometric group, with `ϑ` a based root-datum automorphism of finite order,
which moves the torus points by the weights and acts on the coordinates by
`t.act v τ`. -/
def SplitChart.Realizes (S : SplitChart R k) (t : Transport R k) (v : ToralPoint D ℚ) : Prop :=
  ∀ τ : TameOperator k, ∃ (ϑ : S.p.toSplitPinning.basedRootDatumAut) (_ : IsOfFinOrder ϑ)
      (g : GeometricLie.Points kbar S.G),
    (∀ h : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp kbar,
      ∃ h' : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp kbar,
        S.autPoints (S.p.toSplitPinning.basedRootDatumAutLift ϑ) (g * S.point h * g⁻¹) =
          S.point h' ∧
        ∀ χ : D.X, Lie.characterValue (S.L.weight χ) h =
          Lie.characterValue (S.L.weight (t.weight τ χ)) h') ∧
    ∀ z : Residues R k, S.autLie (S.p.toSplitPinning.basedRootDatumAutLift ϑ)
        (adjoint S.G kbar g (S.expand z)) = S.expand (t.act v τ z)

/-- A chart normalized by the words gives split coordinates over the residue
field normalized by the same words, rational over the residue field, whose
geometric split rank is at most the rank of the character lattice. -/
def SplitModelStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {w : Words W},
    C.NormalizedBy w →
    ∃ S : SplitChart R k, S.NormalizedBy w ∧ S.Rational ∧
      splitRank (Functor.obj (GroupScheme.baseChange (algebraBaseMap k (AlgebraicClosure k)))
        S.G) ≤ (Module.finrank ℤ D.X : ℕ∞)

/-- The integral comparison: at positions with tame root values, when a chart
normalized by the words realizes the transport data, every rational split
chart normalized by the same words realizes the same data at the position. -/
def SplitRealizationStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {w : Words W} {t : Transport R k} {v : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy w → C.Realizes t → t.Position v →
    (∀ a : R, ¬ ringChar k ∣ (v (D.datum.root a)).den) →
    ∀ S : SplitChart R k, S.NormalizedBy w → S.Rational → S.Realizes t v

/-- Tame generation of the transport data: when a chart realizes them at a
position with tame root values, one inertia operator `τ₀` generates the
linear actions of all inertia operators, its action has order dividing an
integer `m` prime to the characteristic, it is conjugated to its `q`-th power
by the Frobenius operator, its multipliers at depths in `m⁻¹ ℤ` are powers of
a primitive `m`-th root of unity `ζ`, and a second inertia operator `τ₁`
acts trivially with multipliers detecting the depths outside `m⁻¹ ℤ`. -/
def TransportGenerationStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {t : Transport R k} {v : ToralPoint D ℚ},
    C.Realizes t → t.Position v → (∀ a : R, ¬ ringChar k ∣ (v (D.datum.root a)).den) →
    ∃ (τ₀ τ₁ : TameOperator k) (m : ℕ) (ζ : AlgebraicClosure k),
      0 < m ∧ (m : k) ≠ 0 ∧ IsPrimitiveRoot ζ m ∧ τ₀.gamma = 1 ∧ τ₁.gamma = 1 ∧
      (∀ (s : ℚ) (n : ℤ), s * m = n → τ₀.multiplier s = ζ ^ n) ∧
      (t.act v τ₀)^[m] = id ∧ t.weight τ₀ ^ m = 1 ∧
      (∀ τ : TameOperator k, τ.gamma = 1 → ∃ c : ℕ, t.act v τ = (t.act v τ₀)^[c] ∧
        ∀ (s : ℚ) (n : ℤ), s * m = n → τ.multiplier s = τ₀.multiplier s ^ c) ∧
      t.act v τ₁ = id ∧
      (∀ s : ℚ, ¬ ringChar k ∣ s.den → τ₁.multiplier s = 1 → ∃ n : ℤ, s * m = n) ∧
      (∀ z : Residues R k, t.frobenius (frobeniusOperator k) (t.act v τ₀ z) =
        (t.act v τ₀)^[Nat.card k] (t.frobenius (frobeniusOperator k) z)) ∧
      ∀ χ : D.X, t.weight (frobeniusOperator k) (t.weight τ₀ χ) =
        (t.weight τ₀ ^ Nat.card k) (t.weight (frobeniusOperator k) χ)

/-- Rigidity of split coordinates: an automorphism of the geometric group
fixing every torus point and every coordinate vector is the identity. -/
def SplitRigidityStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] (S : SplitChart R k)
    (α : CategoryTheory.Aut
      (Functor.obj (GroupScheme.baseChange (algebraBaseMap k (AlgebraicClosure k))) S.G)),
    (∀ h : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp (AlgebraicClosure k),
      S.autPoints α (S.point h) = S.point h) →
    (∀ z : Residues R k, S.autLie α (S.expand z) = S.expand z) → α = 1

/-- The grades of the action of the `m`-th roots of unity through an
automorphism `α` with `α ^ m = 1` are the eigenspaces of the differential of
`α`: the grade `n` is the eigenspace of the eigenvalue `ζ ^ n`. -/
def RootsGradeStatement : Prop :=
  ∀ {K : Type r} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
    {m : ℕ} [NeZero m] {ζ : K} (hζ : IsPrimitiveRoot ζ m) (α : CategoryTheory.Aut G)
    (hα : α ^ m = 1) (n : ℤ) (X : Additive (lieKernel G K)),
    X ∈ GradedNilpotent.grade (FiniteOrderAction.rootsAction K m hζ α hα) (n : ZMod m) ↔
      Lie.targetMapLinear α.asIso.hom K X = ζ ^ n • X

/-- A standard geometric cyclic grading follows from the split model, the
integral comparison, the tame generation of the transport data, the rigidity
of split coordinates and the eigenspace description of the grades. -/
def GeometricAssemblyStatement : Prop :=
  SplitModelStatement.{i,x,y,r,u} → SplitRealizationStatement.{i,x,y,r,u} →
    TransportGenerationStatement.{i,x,y,r,u} → SplitRigidityStatement.{i,x,y,r} →
    RootsGradeStatement.{r} → StandardGeometricGradingStatement.{i,x,y,r,u}

end Langlands.Endoscopy.Weighted.Facet
