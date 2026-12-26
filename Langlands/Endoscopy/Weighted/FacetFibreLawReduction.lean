import Langlands.Endoscopy.Weighted.FacetHeightLawInputs

/-! # Single-field reduction of the fibre laws of heights

In one field, the fibre law `Inherited.Parabolic.fibreLaw` of the height on a
translate of the grade kernel depends only on the grade maps and the central
height of the translation:

* graded translations compose (`Chart.Coordinates.GradedTranslation.mul`), and
  every element of the full fixer is a graded translation of the position to
  itself through its action on the grades
  (`Inherited.At.gradedTranslation`);
* the height mass is invariant under right multiplication of the translation by
  an element of the subgroup (`LocalParabolic.heightMass_mul_of_mem`);
* two graded translations with the same grade maps and central height differ by
  an element of the grade kernel (`Inherited.At.inv_mul_mem_gradeKernel`),
  hence have the same fibre law (`Inherited.At.fibreLaw_eq`).

Consequently `FibreLawStatement` is equivalent to its case `g = g' = 1`,
`FibreLawTranslationStatement` (`fibreLawStatement_iff`). -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.LocalParabolic

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MeasureTheory
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {B : IntegralModel ↥𝒪[F] F G} {i : M ⟶ G} (Q : LocalParabolic B i)

private local instance pt : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
private local instance tg : IsTopologicalGroup (rationalPoints G) :=
  rationalPoint_isTopologicalGroup F G
private local instance ms : MeasurableSpace (rationalPoints G) := borel _
private local instance bs : BorelSpace (rationalPoints G) := ⟨rfl⟩

omit [IsAffineHom G.X.hom] in
/-- The height mass of `n` on a subgroup `K` does not change when `n` is
multiplied on the right by an element of `K`: the Haar measure is left
invariant. -/
theorem heightMass_mul_of_mem (K : Subgroup (rationalPoints G)) (n : rationalPoints G)
    {a : rationalPoints G} (ha : a ∈ K) (H : rationalCharacters M →+ ℝ) :
    Q.heightMass K (n * a) H = Q.heightMass K n H := by
  unfold heightMass
  congr 1
  have hs : {x | x ∈ K ∧ Q.height (n * a * x) = H} =
      (fun x => a * x) ⁻¹' {y | y ∈ K ∧ Q.height (n * y) = H} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, mul_assoc, K.mul_mem_cancel_left ha]
  rw [hs, measureReal_def, measureReal_def, measure_preimage_mul]

end Langlands.Endoscopy.Weighted.LocalParabolic

namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u u' w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]
  [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

namespace Chart.Coordinates

variable {C : Chart R P} {f : C.Coordinates} {t : Transport R k}

/-- Graded translations compose, with the composite grade maps. -/
theorem GradedTranslation.mul {u v w : ToralPoint D ℚ} {m g : rationalPoints C.G}
    {τ : ∀ d, t.grade v d ≃+ t.grade w d} {σ : ∀ d, t.grade u d ≃+ t.grade v d}
    (hm : f.GradedTranslation v w m τ) (hg : f.GradedTranslation u v g σ) :
    f.GradedTranslation u w (m * g) (fun d => (σ d).trans (τ d)) where
  bounds d X := by
    simp only [map_mul, Module.End.mul_apply]
    exact (hm.bounds d _).trans (hg.bounds d X)
  lattice d X := by
    rw [mul_smul, hm.lattice, hg.lattice]
  leading d X a h :=
    (congrArg (f.leading w d) (Subtype.ext (mul_smul m g X.val))).trans
      (hm.leading d ⟨g • X.val, (hg.lattice d X.val).mpr X.property⟩ (σ d a)
        (hg.leading d X a h))

end Chart.Coordinates

namespace Inherited

variable {I S T q : Set D.I} {t : Transport R k} {v₀ v : ToralPoint D ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {Y : Inherited t S W v₀ e P} {Z : Residual t v}

namespace At

variable (U : Y.At Z)

/-- The additive automorphism of a grade induced by an element of the compact
through its reduction to the residual group. -/
def gradeMap (g : U.compact.K) (d : ℚ) : t.grade v d ≃+ t.grade v d :=
  DistribMulAction.toAddEquiv (t.grade v d) (U.compact.red g)

theorem gradeMap_apply (g : U.compact.K) (d : ℚ) (z : t.grade v d) :
    U.gradeMap g d z = U.compact.red g • z := rfl

theorem gradeMap_eq_gradePerm (g : U.compact.K) (d : ℚ) (z : t.grade v d) :
    U.gradeMap g d z = U.gradePerm g d z := rfl

/-- Elements of the compact inducing the same permutations of the grades
induce the same grade maps. -/
theorem gradeMap_eq_of_gradePerm_eq {g h : U.compact.K} (he : U.gradePerm g = U.gradePerm h)
    (d : ℚ) : U.gradeMap g d = U.gradeMap h d :=
  AddEquiv.ext fun z => by
    rw [gradeMap_eq_gradePerm, gradeMap_eq_gradePerm, he]

/-- Every element of the compact is a graded translation of the position to
itself, acting on the grades through its reduction. -/
theorem gradedTranslation (g : U.compact.K) :
    Y.f.GradedTranslation v v g.val (U.gradeMap g) where
  bounds := ((U.full g.val).mp g.property).2
  lattice d X := by
    constructor
    · intro hX
      have h := U.compact.stable d g⁻¹ ⟨g.val • X, hX⟩
      simpa only [Subgroup.coe_inv, inv_smul_smul] using h
    · intro hX
      exact U.compact.stable d g ⟨X, hX⟩
  leading d X a h := by
    have hX : Y.f.reduce v d t (U.compact.range_eq d).le X = a := Subtype.ext h
    have he := congrArg Subtype.val (U.compact.equivariant d g X)
    rw [hX] at he
    exact he

/-- An element of the compact has central height zero. -/
theorem valuationHeight_eq_zero (g : U.compact.K) : valuationHeight Y.C.G g.val = 0 :=
  ((U.full g.val).mp g.property).1

theorem valuationHeight_mul (m g : rationalPoints Y.C.G) :
    valuationHeight Y.C.G (m * g) = valuationHeight Y.C.G m + valuationHeight Y.C.G g := by
  unfold valuationHeight
  rw [map_mul, toAdd_mul, AddMonoidHom.comp_add, neg_add, add_comm]

/-- Translating by an element of the compact does not change the central
height. -/
theorem valuationHeight_mul_val (m : rationalPoints Y.C.G) (g : U.compact.K) :
    valuationHeight Y.C.G (m * g.val) = valuationHeight Y.C.G m := by
  rw [valuationHeight_mul, U.valuationHeight_eq_zero, add_zero]

end At

namespace Parabolic

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
variable (J : Y.Parabolic T q)

/-- The fibre law on a subgroup `K` is invariant under right multiplication
of the translation by an element of `K`. -/
theorem fibreLaw_mul_of_mem (K : Subgroup (rationalPoints Y.C.G)) (n : rationalPoints Y.C.G)
    {a : rationalPoints Y.C.G} (ha : a ∈ K) (H : t.flat e T) :
    J.fibreLaw K (n * a) H = J.fibreLaw K n H :=
  J.Q.heightMass_mul_of_mem K n ha _

end Parabolic

namespace At

variable (U : Y.At Z)

/-- Two graded translations from the position with the same grade maps and the
same central height differ by an element of the grade kernel. -/
theorem inv_mul_mem_gradeKernel {w : ToralPoint D ℚ} {m m₁ : rationalPoints Y.C.G}
    {τ : ∀ d, t.grade v d ≃+ t.grade w d}
    (hm : Y.f.GradedTranslation v w m τ) (hm₁ : Y.f.GradedTranslation v w m₁ τ)
    (he : valuationHeight Y.C.G m₁ = valuationHeight Y.C.G m) :
    m⁻¹ * m₁ ∈ U.gradeKernel := by
  have hk : m⁻¹ * m₁ ∈ U.compact.K := (U.coset_iff hm.bounds m₁).mpr ⟨hm₁.bounds, he⟩
  refine ⟨⟨_, hk⟩, ?_, rfl⟩
  change U.gradePerm ⟨_, hk⟩ = 1
  funext d
  refine Equiv.ext fun z => ?_
  obtain ⟨X, rfl⟩ := Y.f.reduce_surjective v d t (U.compact.range_eq d) z
  change U.compact.red ⟨_, hk⟩ • Y.f.reduce v d t (U.compact.range_eq d).le X =
    Y.f.reduce v d t (U.compact.range_eq d).le X
  rw [← U.compact.equivariant d ⟨_, hk⟩ X]
  apply (τ d).injective
  apply Subtype.ext
  rw [← hm.leading d _ _ rfl, ← hm₁.leading d X _ rfl]
  congr 1
  apply Subtype.ext
  change m • ((m⁻¹ * m₁) • X.val) = m₁ • X.val
  rw [← mul_smul, mul_inv_cancel_left]

/-- In one field, the fibre law on the grade kernel of a graded translation
depends only on its grade maps and its central height. -/
theorem fibreLaw_eq {T q : Set D.I} (J : Y.Parabolic T q) {w : ToralPoint D ℚ}
    {m m₁ : rationalPoints Y.C.G} {τ : ∀ d, t.grade v d ≃+ t.grade w d}
    (hm : Y.f.GradedTranslation v w m τ) (hm₁ : Y.f.GradedTranslation v w m₁ τ)
    (he : valuationHeight Y.C.G m₁ = valuationHeight Y.C.G m) (H : t.flat e T) :
    J.fibreLaw U.gradeKernel m₁ H = J.fibreLaw U.gradeKernel m H := by
  rw [← J.fibreLaw_mul_of_mem U.gradeKernel m (U.inv_mul_mem_gradeKernel hm hm₁ he) H,
    mul_inv_cancel_left]

end At
end Inherited

/-- **Fibre laws of the height, translation form.** The case `g = g' = 1` of
`FibreLawStatement`: for two realizations over nonarchimedean local fields with
the same common data, residual group and parabolic roots, and translations `m`,
`m'` from `v` to `v'` with the same grade maps and the same central height, the
fibre laws `fibreLaw` of `m` and `m'` on the two grade kernels agree: for every
height `H`, the Haar mass of the `y` in the grade kernel for which `m y` has
height `H`, divided by the Haar mass of the grade kernel, is the same in both
fields. -/
def FibreLawTranslationStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {A' : FieldFrame k F'} {B' : TameFrame A'} {P' : TameGrading B'}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I} {t : Transport R k}
    {v₀ v v' : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    t.Invariant e → t.Position v₀ → t.Position v → t.Position v' →
    ∀ {Y : Inherited t S W v₀ e P} {Y' : Inherited t S W v₀ e P'}
      {Z : Residual t v} (U : Y.At Z) (U' : Y'.At Z)
      (J : Y.Parabolic T q) (J' : Y'.Parabolic T q)
      (b : t.flat e R) (τ : ∀ d, t.grade v d ≃+ t.grade v' d)
      (m : rationalPoints Y.C.G) (m' : rationalPoints Y'.C.G),
    Y.f.GradedTranslation v v' m τ → Y'.f.GradedTranslation v v' m' τ →
    valuationHeight Y.C.G m = Y.C.eval t e b → valuationHeight Y'.C.G m' = Y'.C.eval t e b →
    ∀ H, J.fibreLaw U.gradeKernel m H = J'.fibreLaw U'.gradeKernel m' H

/-- `FibreLawStatement` is equivalent to its translation form: `m * g` and
`m' * g'` are graded translations with the common grade maps `τ ∘ g`, and the
same central heights as `m` and `m'`. -/
theorem fibreLawStatement_iff :
    FibreLawStatement.{i,x,y,r,u,u',w} ↔ FibreLawTranslationStatement.{i,x,y,r,u,u',w} := by
  constructor
  · intro h D I R S T q k _ _ F _ _ _ _ F' _ _ _ _ A B P A' B' P' V _ _ _ e W t v₀ v v' N
      hN hD ht h₀ hv hv' Y Y' Z U U' J J' b τ m m' hm hm' hb hb' H
    have := h hN hD ht h₀ hv hv' U U' J J' b τ m m' hm hm' hb hb' 1 1 (by rw [map_one, map_one]) H
    simpa only [OneMemClass.coe_one, mul_one] using this
  · intro h D I R S T q k _ _ F _ _ _ _ F' _ _ _ _ A B P A' B' P' V _ _ _ e W t v₀ v v' N
      hN hD ht h₀ hv hv' Y Y' Z U U' J J' b τ m m' hm hm' hb hb' g g' hg H
    have hτ : (fun d => (U.gradeMap g d).trans (τ d)) = fun d => (U'.gradeMap g' d).trans (τ d) := by
      funext d
      refine AddEquiv.ext fun z => ?_
      change τ d (U.gradeMap g d z) = τ d (U'.gradeMap g' d z)
      rw [Inherited.At.gradeMap_eq_gradePerm, Inherited.At.gradeMap_eq_gradePerm, hg]
    refine h hN hD ht h₀ hv hv' U U' J J' b (fun d => (U.gradeMap g d).trans (τ d))
      (m * g.val) (m' * g'.val) (hm.mul (U.gradedTranslation g))
      (by rw [hτ]; exact hm'.mul (U'.gradedTranslation g'))
      (by rw [U.valuationHeight_mul_val, hb]) (by rw [U'.valuationHeight_mul_val, hb']) H

end Langlands.Endoscopy.Weighted.Facet
