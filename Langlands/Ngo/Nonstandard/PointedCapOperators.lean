import Langlands.Ngo.Nonstandard.StableCapChart
import Langlands.Ngo.Nonstandard.ComponentTop

/-! # Simultaneous lifts from cocharacters on the pointed base -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open AlgebraicGeometry.ProEtale.CondensedRing
open Langlands.AlgebraicGeometry.EtaleRelationQuotient
open scoped CategoryTheory.Obj

namespace Langlands.Ngo.Nonstandard.PointedAction
open Geometry.Perverse Support Hitchin Langlands.AlgebraicGeometry

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory localCapMonoidal
attribute [local instance] PerverseAction.group PerverseAction.finite

variable {ℓ : ℕ} [Fact ℓ.Prime] {U : Scheme.{u}}
    {k : Type u} [Field k] [Fintype k] [Fact (ringChar k ≠ ℓ)]
    {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    {M : Type u} [AddCommGroup M] [Module.Finite ℤ M] {n : ℕ} [NeZero n]
    {N : X.hom.geometricFiber → AddSubgroup M}
    (D : PointedAction ℓ X N) (r : HasComponentReduction n N)
    (h : HasMiddleCut ℓ (geometricFiberOver X).left 0)

private local instance : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩

/-- Compatibility with the cocharacter acting on the arithmetic grading,
transported to the geometric perverse cohomology of the total complex. -/
def IsLatticeLift (m : M) (f : End (D.reduced r).geometricTotal) : Prop :=
  ∀ i, let e := (D.reduced r).gradeIso h i
    ((perverseCohomology ℓ (geometricFiberOver X).left h i).map f.asHom).hom =
      e.inv ≫ (D.lattice i (Multiplicative.ofAdd m)).asHom ≫ e.hom

theorem IsLatticeLift.reduced_map {m : M} {f : End (D.reduced r).geometricTotal}
    (hf : D.IsLatticeLift r h m f) (i : ℤ) :
    (perverseCohomology ℓ (geometricFiberOver X).left h i).mapEnd (D.reduced r).geometricTotal f =
      (D.reduced r).geometricAction h i (Multiplicative.ofAdd (ModN.mkQ n m)) := by
  let e := (D.reduced r).gradeIso h i
  apply End.ext
  change (perverseCohomology ℓ (geometricFiberOver X).left h i).map f.asHom =
    ((D.reduced r).geometricAction h i (Multiplicative.ofAdd (ModN.mkQ n m))).asHom
  apply (heart ℓ (geometricFiberOver X).left).ι.map_injective
  change ((perverseCohomology ℓ (geometricFiberOver X).left h i).map f.asHom).hom =
    e.inv ≫ ((D.reduced r).action i (Multiplicative.ofAdd (ModN.mkQ n m))).asHom ≫ e.hom
  rw [D.reduced_mk r]
  exact hf i

omit [Module.Finite ℤ M] [NeZero n] in
private theorem representative (g : Multiplicative (ModN M n)) :
    ∃ m : M, Multiplicative.ofAdd (ModN.mkQ n m) = g := by
  have surj : Function.Surjective (ModN.mkQ (G := M) n) :=
    (LinearMap.range (LinearMap.lsmul ℤ M n)).mkQ_surjective
  obtain ⟨m, hm⟩ := surj g.toAdd
  exact ⟨m, congrArg Multiplicative.ofAdd hm⟩

/-- Construct the finite family from individual derived lifts. The top
trace is read off from the basis of the varying component quotients. -/
theorem hasCapOperators (d : ℕ) (j : U ⟶ (geometricFiberOver X).left) :
    let S := geometricFiberOver X
    let A := (D.reduced r).geometricTotal
    let P := (ordinary ℓ S.left (2 * (d : ℤ))).obj A
    ∀ (σ : Multiplicative ((sheaf N).obj.obj (op (Scheme.Etale.mk (𝟙 X.hom.geometricFiber)))) →*
        End P) (tr : P ⟶ Mod.regular (coeff ℓ S.left))
      (L : A ⟶ A⟦(2 : ℤ)⟧) {T : Db ℓ S.left} (c : T ⊗ A ⟶ A)
      (ω : CondensedQbarPairing ℓ S.left ((ordinary ℓ S.left (-1)).obj T)),
    let τ := σ.comp (componentSection r.exists.choose).toMultiplicative
    IsComponentTop N (σ.comp (componentSection (projection N)).toMultiplicative) tr →
    IsAlternatingCoefficientPairing ℓ S.left _ ω → HasAmbientCapFibers h c ω j →
    (∀ m : M, ∃ f : End A, D.IsLatticeLift r h m f ∧
      (ordinary ℓ S.left (2 * (d : ℤ))).mapEnd A f =
        σ (Multiplicative.ofAdd (componentSection (projection N) m)) ∧
      PerverseCommutes h L f.asHom ∧ T ◁ f.asHom ≫ c = c ≫ f.asHom) →
    (∀ (C : Db ℓ S.left) (q : Retract C A), T ◁ (q.r ≫ q.i) ≫ c = c ≫ (q.r ≫ q.i) →
      CharacterRealization ℓ S h 1 A C d ((D.reduced r).geometricAction h) τ →
      HasSimpleColumnTests S.hom h c q ω j) →
    (D.reduced r).HasCapOperators h d j L c ω := by
  intro S A P σ tr L T c ω τ top alt fibers lifts columns
  have lift (g : Multiplicative (ModN M n)) : ∃ f : End A,
      (∀ i, (perverseCohomology ℓ S.left h i).mapEnd A f = (D.reduced r).geometricAction h i g) ∧
      (ordinary ℓ S.left (2 * (d : ℤ))).mapEnd A f = τ g ∧
      PerverseCommutes h L f.asHom ∧ T ◁ f.asHom ≫ c = c ≫ f.asHom := by
    obtain ⟨m, rfl⟩ := representative g
    obtain ⟨f, hf, htop, hL, hc⟩ := lifts m
    refine ⟨f, hf.reduced_map D r h, htop.trans ?_, hL, hc⟩
    have he := componentSection_comp (ModN.mkQ (G := M) n) r.exists.choose
    rw [r.exists.choose_spec.2] at he
    rw [he]
    rfl
  choose φ hφ hτ hL hc using lift
  refine ⟨φ, τ, tr, fun i g => hφ g i, hτ, hL, top.of_sections r, ?_⟩
  unfold PerverseAction.HasStableColumnAction
  intro S' A' inst e
  let : Fintype (Multiplicative (ModN M n)) := inst
  refine ⟨alt, fibers, hc, ?_⟩
  intro C q m he real
  exact columns C q (corrected_capEnd S c 1 φ hc q m he) real

/-- An identification with the stable lattice grading supplies the chart
for the finite action with the chosen exponent. -/
theorem stableCapChart [IrreducibleSpace (geometricFiberOver X).left]
    (j : U ⟶ (geometricFiberOver X).left) [IsOpenImmersion j] (hj : PreservesHeart ℓ j)
    (model : (D.reduced r).HasCapModel j)
    {B : ℤ → Heart ℓ X.left} (stable : ∀ i, IsStableDegree ℓ X (D.lattice i) (B i))
    {F : ℤ → Heart ℓ U} (e : ∀ i, Nonempty (F i ≅ (restrictHeart ℓ j hj).obj
      (PerverseAction.geometricGrade (X := X) (B i)))) :
    HasStableCapChart.{u,u} F :=
  ⟨k, inferInstance, inferInstance, inferInstance, X, inferInstance, inferInstance, inferInstance,
    inferInstance, D.reduced r, j, inferInstance, hj, B, (D.stable_iff r B).mpr stable, model, e⟩

end Langlands.Ngo.Nonstandard.PointedAction
