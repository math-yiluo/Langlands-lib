import Langlands.Global.GeometricLocalTensor
import Langlands.GroupScheme.Rational.FiniteSeparableQuotientLifts
import Langlands.AlgebraicGeometry.PointTopology.ProductRingPointComparisonProof
import Langlands.AlgebraicGeometry.PointTopology.AffineProductRingTopologyProof
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Patching geometric adelic lifts at finitely many places -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField Filter IsDedekindDomain
open scoped TensorProduct NumberField.AdeleRing

namespace Langlands.Global.GeometricLocalTensor

open Langlands.AlgebraicGeometry.PointTopology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {F : Type u} [Field F] [NumberField F]

abbrev LocalTensor (F : Type u) [Field F] [NumberField F] (v : Place F) :=
  placeCompletion F v ⊗[F] AlgebraicClosure F

/-- The projections to local tensors with the same global algebraic closure. -/
def project (v : Place F) : 𝔸[F] ⊗[F] AlgebraicClosure F →ₐ[F] LocalTensor F v :=
  Algebra.TensorProduct.map (adeleProjection F v) (AlgHom.id _ _)

/-- Simultaneous projection to the local tensors. -/
def projections (F : Type u) [Field F] [NumberField F] :
    𝔸[F] ⊗[F] AlgebraicClosure F →ₐ[F] ∀ v : Place F, LocalTensor F v := AlgHom.pi project

theorem projections_injective (F : Type u) [Field F] [NumberField F] :
    Function.Injective (projections F) := by
  let b := Module.Free.chooseBasis F (AlgebraicClosure F)
  have h (v : Place F) (i) (z : 𝔸[F] ⊗[F] AlgebraicClosure F) :
      adeleProjection F v ((b.baseChange 𝔸[F]).repr z i) =
      (b.baseChange (placeCompletion F v)).repr (project v z) i := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
    | tmul x y => simp [project, Module.Basis.baseChange_repr_tmul]
  intro x y e
  apply (b.baseChange 𝔸[F]).repr.injective
  ext i : 1
  have he (v : Place F) : adeleProjection F v ((b.baseChange 𝔸[F]).repr x i) =
      adeleProjection F v ((b.baseChange 𝔸[F]).repr y i) := by
    rw [h, h, show project v x = project v y from congrFun e v]
  exact Prod.ext (funext fun w => he (.inl w)) (FiniteAdeleRing.ext _ fun v => he (.inr v))

private theorem adele_single (v : Place F) (x : placeCompletion F v) :
    ∃ a : 𝔸[F], adeleProjection F v a = x ∧ ∀ w ≠ v, adeleProjection F w a = 0 := by
  classical
  cases v with
  | inl i =>
    refine ⟨(Pi.single i x, 0), Pi.single_eq_same i x, ?_⟩
    rintro (j|j) hj
    · exact Pi.single_eq_of_ne (fun h => hj (congrArg Sum.inl h)) x
    · rfl
  | inr i =>
    let a : ∀ j : FinitePlace F, FiniteCompletion F j := Pi.single i x
    have ha : ∀ᶠ j : FinitePlace F in cofinite, a j ∈ j.adicCompletionIntegers F := by
      filter_upwards [eventually_cofinite_ne i] with j hj
      rw [show a j = 0 from Pi.single_eq_of_ne hj x]
      exact zero_mem _
    refine ⟨(0, ⟨a, ha⟩), Pi.single_eq_same i x, ?_⟩
    rintro (j|j) hj
    · rfl
    · exact Pi.single_eq_of_ne (fun h => hj (congrArg Sum.inr h)) x

private theorem tensor_single (v : Place F) (x : LocalTensor F v) :
    ∃ a : 𝔸[F] ⊗[F] AlgebraicClosure F, project v a = x ∧ ∀ w ≠ v, project w a = 0 := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨a, ha, ha'⟩ := hx
    obtain ⟨b, hb, hb'⟩ := hy
    exact ⟨a + b, by rw [map_add, ha, hb], fun w hw => by rw [map_add, ha' w hw, hb' w hw, add_zero]⟩
  | tmul x y =>
    obtain ⟨a, ha, ha'⟩ := adele_single v x
    exact ⟨a ⊗ₜ[F] y, by simp [project, ha], fun w hw => by simp [project, ha' w hw]⟩

theorem mem_range_of_eventually_eq (x : ∀ v : Place F, LocalTensor F v)
    (a : 𝔸[F] ⊗[F] AlgebraicClosure F) (h : ∀ᶠ v in cofinite, x v = project v a) :
    x ∈ (projections F).range := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : Finset (Place F), ∀ v ∉ s, x v = project v a := by
    have hf := eventually_cofinite.mp h
    exact ⟨hf.toFinset, fun v hv => by simpa using hv⟩
  clear h
  induction s using Finset.induction_on generalizing a with
  | empty => exact ⟨a, funext fun v => (hs v (by simp)).symm⟩
  | @insert v s _ ih =>
    obtain ⟨z, hz, hz'⟩ := tensor_single v (x v - project v a)
    apply ih (z + a)
    intro w hw
    rw [map_add]
    by_cases e : w = v
    · subst w; rw [hz, sub_add_cancel]
    rw [hz' w e, zero_add]
    exact hs w (by simp [e, hw])

variable {X Y : Over (Spec (CommRingCat.of F))}

/-- An affine geometric adelic point allows arbitrary finite changes. -/
theorem patch [IsAffine X.left] (p : ringTest F (𝔸[F] ⊗[F] AlgebraicClosure F) ⟶ X)
    (x : ∀ v : Place F, ringTest F (LocalTensor F v) ⟶ X)
    (h : ∀ᶠ v in cofinite, x v = ringTestMap F (project v) ≫ p) :
    ∃ z : ringTest F (𝔸[F] ⊗[F] AlgebraicClosure F) ⟶ X,
      ∀ v, ringTestMap F (project v) ≫ z = x v := by
  let φ := AlgHom.pi fun v => (affineSchemePointEquiv F X _ (x v)).toAlgHom
  have hh (a) : φ a ∈ (projections F).range := by
    apply mem_range_of_eventually_eq _ (affineSchemePointEquiv F X _ p a)
    filter_upwards [h] with v hv
    change affineSchemePointEquiv F X _ (x v) a = _
    rw [hv]
    exact congrArg (fun z => z a) (affineSchemePointEquiv_changeRing F X _ _ (project v) p)
  let e := AlgEquiv.ofInjective (projections F) (projections_injective F)
  let ψ := e.symm.toAlgHom.comp (φ.codRestrict _ hh)
  refine ⟨(affineSchemePointEquiv F X _).symm ψ, fun v => ?_⟩
  apply (affineSchemePointEquiv F X _).injective
  rw [show ∀ p : RingPoint F X (𝔸[F] ⊗[F] AlgebraicClosure F),
        affineSchemePointEquiv F X _ (ringTestMap F (project v) ≫ p) = _ from
        affineSchemePointEquiv_changeRing F X _ _ (project v), Equiv.apply_symm_apply]
  apply AlgPoint.ext
  intro a
  exact congrFun (congrArg Subtype.val (e.apply_symm_apply (φ.codRestrict _ hh a))) v

omit [NumberField F] in
/-- A closed equalizer on an affine test is the whole test if it contains a
schematically dominant family, even when the test ring has nilpotents. -/
theorem ext_of_injective [_root_.AlgebraicGeometry.IsSeparated Y.hom]
    {A B : Type u} [CommRing A] [CommRing B] [Algebra F A] [Algebra F B]
    (f : A →ₐ[F] B) (hf : Function.Injective f) {p q : ringTest F A ⟶ Y}
    (h : ringTestMap F f ≫ p = ringTestMap F f ≫ q) : p = q := by
  have hi : Function.Injective (ringTestMap F f).left.appTop := by
    have hcomp : Function.Injective (((ringTestMap F f).left.appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of B)).hom)) := by
      rw [ringTestMap_left, Scheme.ΓSpecIso_naturality]
      exact hf.comp (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).hom).injective
    exact fun _ _ h' => hcomp (by rw [CommRingCat.comp_apply, CommRingCat.comp_apply, h'])
  let i := equalizer.ι p q
  have ht : IsAffine (ringTest F A).left := inferInstanceAs (IsAffine (Spec (.of A)))
  have : IsIso i.left := by
    apply IsClosedImmersion.isIso_of_injective_of_isAffine
    have he : (equalizer.lift _ h).left ≫ i.left = (ringTestMap F f).left := by
      rw [← Over.comp_left, equalizer.lift_ι]
    rw [← he, Scheme.Hom.comp_appTop] at hi
    exact fun _ _ h' => hi (by rw [CommRingCat.comp_apply, CommRingCat.comp_apply, h'])
  apply Over.OverMorphism.ext
  rw [← cancel_epi i.left]
  exact congrArg (fun t => t.left) (equalizer.condition p q)

theorem ext_project [_root_.AlgebraicGeometry.IsSeparated Y.hom]
    {p q : ringTest F (𝔸[F] ⊗[F] AlgebraicClosure F) ⟶ Y}
    (h : ∀ v : Place F, ringTestMap F (project v) ≫ p = ringTestMap F (project v) ≫ q) :
    p = q := by
  have := quasiSeparatedSpace_of_quasiSeparated Y.hom
  apply ext_of_injective _ (projections_injective F)
  apply productPointMap_injective F (LocalTensor F) Y
  funext v
  change ringTestMap F (Pi.evalAlgHom F (LocalTensor F) v) ≫ ringTestMap F (projections F) ≫ p =
    ringTestMap F (Pi.evalAlgHom F (LocalTensor F) v) ≫ ringTestMap F (projections F) ≫ q
  rw [← Category.assoc, ← Category.assoc, ← ringTestMap_comp]
  exact h v

omit [NumberField F] in
private theorem lift_of_field (q : X ⟶ Y) [Smooth q.left] [Surjective q.left]
    {K : Type u} [Field K] [Algebra F K] (d : ringTest F K ⟶ Y)
    (he : ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L],
      Nonempty (L →ₐ[K] K ⊗[F] AlgebraicClosure F)) :
    ∃ x : ringTest F (K ⊗[F] AlgebraicClosure F) ⟶ X,
      x ≫ q = ringTestMap F Algebra.TensorProduct.includeLeft ≫ d := by
  let T : Over (Spec (CommRingCat.of K)) := Over.mk (pullback.snd q.left d.left)
  have : Smooth T.hom := inferInstanceAs (Smooth (pullback.snd q.left d.left))
  have : Surjective T.hom := inferInstanceAs (Surjective (pullback.snd q.left d.left))
  have : Nonempty T.left := by
    obtain ⟨s⟩ : Nonempty (Spec (CommRingCat.of K)) := inferInstance
    obtain ⟨z, -⟩ := (inferInstance : Surjective T.hom).surj s
    exact ⟨z⟩
  obtain ⟨L, _, _, _, _, ⟨w⟩⟩ :=
    Langlands.AlgebraicGeometry.exists_finiteSeparable_point_of_smooth T
  let z : ringTest K (K ⊗[F] AlgebraicClosure F) ⟶ T :=
    ringTestMap K (he L).some ≫ w
  let h := z.left ≫ pullback.fst q.left d.left
  have hh : h ≫ q.left = (ringTestMap F
      (Algebra.TensorProduct.includeLeft : K →ₐ[F] K ⊗[F] AlgebraicClosure F)).left ≫ d.left := by
    dsimp only [h]
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ d.left) (Over.w z)
  refine ⟨Over.homMk h ?_, Over.OverMorphism.ext hh⟩
  rw [← Over.w q, ← Category.assoc, hh, Category.assoc, Over.w, Over.w]

theorem lift_local (q : X ⟶ Y) [Smooth q.left] [Surjective q.left] (v : Place F)
    (d : ringTest F (placeCompletion F v) ⟶ Y) :
    ∃ x : ringTest F (LocalTensor F v) ⟶ X,
      x ≫ q = ringTestMap F Algebra.TensorProduct.includeLeft ≫ d := by
  cases v with
  | inl w => exact lift_of_field (K := InfiniteCompletion F w) q d (infinite w)
  | inr w => exact lift_of_field (K := FiniteCompletion F w) q d (finite w)

/-- A lift correct at almost all places can be corrected at the remaining
places after extending the adele ring by the global algebraic closure. -/
theorem lift_of_eventually [IsAffine X.left] [_root_.AlgebraicGeometry.IsSeparated Y.hom]
    (q : X ⟶ Y) [Smooth q.left] [Surjective q.left]
    (d : ringTest F 𝔸[F] ⟶ Y) (p : ringTest F 𝔸[F] ⟶ X)
    (hp : ∀ᶠ v : Place F in cofinite, ringTestMap F (adeleProjection F v) ≫ p ≫ q =
      ringTestMap F (adeleProjection F v) ≫ d) :
    ∃ z : ringTest F (AlgebraicClosure F ⊗[F] 𝔸[F]) ⟶ X,
      z ≫ q = ringTestMap F Algebra.TensorProduct.includeRight ≫ d := by
  classical
  let i : 𝔸[F] →ₐ[F] 𝔸[F] ⊗[F] AlgebraicClosure F := Algebra.TensorProduct.includeLeft
  let r (v : Place F) := ringTestMap F (project v) ≫ ringTestMap F i
  have hr (v : Place F) : r v =
      ringTestMap F (Algebra.TensorProduct.includeLeft : placeCompletion F v →ₐ[F] LocalTensor F v) ≫
      ringTestMap F (adeleProjection F v) := by
    unfold r i
    rw [← ringTestMap_comp, ← ringTestMap_comp, project,
      Algebra.TensorProduct.map_comp_includeLeft]
  choose y hy using fun v => lift_local q v (ringTestMap F (adeleProjection F v) ≫ d)
  let x (v : Place F) := if (r v ≫ p) ≫ q = r v ≫ d then r v ≫ p else y v
  have hx (v : Place F) : x v ≫ q = r v ≫ d := by
    unfold x
    split
    · assumption
    · rw [hy, hr, Category.assoc]
  have he : ∀ᶠ v in cofinite, x v = ringTestMap F (project v) ≫ ringTestMap F i ≫ p := by
    filter_upwards [hp] with v hv
    rw [← Category.assoc]
    apply ite_eq_left
    rw [hr, Category.assoc, Category.assoc, Category.assoc, hv]
  obtain ⟨z, hz⟩ := patch (ringTestMap F i ≫ p) x he
  have hzq : z ≫ q = ringTestMap F i ≫ d := by
    apply ext_project
    intro v
    rw [← Category.assoc, hz, hx, ← Category.assoc]
  let e := (Algebra.TensorProduct.comm F 𝔸[F] (AlgebraicClosure F)).toAlgHom
  refine ⟨ringTestMap F e ≫ z, ?_⟩
  rw [Category.assoc, hzq, ← Category.assoc, ← ringTestMap_comp]
  have : e.comp i = Algebra.TensorProduct.includeRight := AlgHom.ext fun _ => rfl
  rw [this]

end Langlands.Global.GeometricLocalTensor
