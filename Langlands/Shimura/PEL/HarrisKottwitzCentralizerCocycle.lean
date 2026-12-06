import Langlands.GroupScheme.PointCentralizer
import Langlands.GroupScheme.SubgroupFunctor.ClosedZariskiDescent
import Langlands.GroupScheme.CocycleCohomology
import Mathlib.Tactic.Group

/-! # The centralizer cocycle of conjugacy over a cover -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u

namespace Langlands.GroupScheme

variable {S : Scheme.{u}} {G I : GroupScheme S} {U : Over S}
  {x y : 𝟙_ (Over S) ⟶ G.X} {j : I ⟶ G}

/-- Two sections are conjugate over a cover if their pullbacks are
conjugate by a point over that cover. -/
def IsConjOnCover (U : Over S) (x y : 𝟙_ (Over S) ⟶ G.X) : Prop :=
  ∃ g : U ⟶ G.X, toUnit U ≫ y = g⁻¹ * (toUnit U ≫ x) * g

private theorem restrict_conj {g : U ⟶ G.X}
    (hg : toUnit U ≫ y = g⁻¹ * (toUnit U ≫ x) * g)
    {Z : Over S} (a : Z ⟶ U) :
    toUnit Z ≫ y = (a ≫ g)⁻¹ * (toUnit Z ≫ x) * (a ≫ g) := by
  have h := congrArg (fun p : U ⟶ G.X => a ≫ p) hg
  simpa only [MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc, comp_toUnit] using h

private theorem coboundary_mem_pointCentralizer {g : U ⟶ G.X}
    (hg : toUnit U ≫ y = g⁻¹ * (toUnit U ≫ x) * g)
    {Z : Over S} (a b : Z ⟶ U) :
    (Cocycle.coboundary g).toFun a b ∈ (G.pointCentralizer x).carrier Z := by
  rw [G.mem_pointCentralizer]
  change (a ≫ g) * (b ≫ g)⁻¹ * (toUnit Z ≫ x) =
    (toUnit Z ≫ x) * ((a ≫ g) * (b ≫ g)⁻¹)
  calc
    _ = (a ≫ g) * ((b ≫ g)⁻¹ * (toUnit Z ≫ x) * (b ≫ g)) * (b ≫ g)⁻¹ := by group
    _ = (a ≫ g) * (toUnit Z ≫ y) * (b ≫ g)⁻¹ := by rw [← restrict_conj hg b]
    _ = _ := by rw [restrict_conj hg a]; group

variable (hj : (G.pointCentralizer x).IsRepresentedBy j)

include hj in
private theorem centralizerCoboundary_factors (g : U ⟶ G.X)
    (hg : toUnit U ≫ y = g⁻¹ * (toUnit U ≫ x) * g) {Z : Over S} (a b : Z ⟶ U) :
    ∃ k : Z ⟶ I.X, k ≫ j.hom.hom = (Cocycle.coboundary g).toFun a b := by
  apply SubgroupFunctor.mem_range.mp
  rw [hj.2]
  exact coboundary_mem_pointCentralizer hg a b

/-- The coboundary of a conjugator over the cover takes values in the
centralizer of the original section. -/
def centralizerCocycleOfConjugator (g : U ⟶ G.X)
    (hg : toUnit U ≫ y = g⁻¹ * (toUnit U ≫ x) * g) : Cocycle I U := by
  let := hj.1
  exact (Cocycle.coboundary g).lift j (centralizerCoboundary_factors hj g hg)

theorem centralizerCocycleOfConjugator_apply (g : U ⟶ G.X)
    (hg : toUnit U ≫ y = g⁻¹ * (toUnit U ≫ x) * g) {Z : Over S} (a b : Z ⟶ U) :
    (centralizerCocycleOfConjugator hj g hg).toFun a b ≫ j.hom.hom =
      (a ≫ g) * (b ≫ g)⁻¹ := by
  let := hj.1
  exact Cocycle.lift_toFun (Cocycle.coboundary g) j (centralizerCoboundary_factors hj g hg) a b

theorem isTrivial_map_centralizerCocycleOfConjugator (g : U ⟶ G.X)
    (hg : toUnit U ≫ y = g⁻¹ * (toUnit U ≫ x) * g) :
    ((centralizerCocycleOfConjugator hj g hg).map j).IsTrivial :=
  ⟨g, fun a b => centralizerCocycleOfConjugator_apply hj g hg a b⟩

private theorem exists_section_pullback_eq [EffectiveEpi U.hom] (p : U ⟶ G.X)
    (hp : ∀ {Z : Over S} (a b : Z ⟶ U), a ≫ p = b ≫ p) :
    ∃ z : 𝟙_ (Over S) ⟶ G.X, toUnit U ≫ z = p := by
  obtain ⟨f, hf, hw⟩ := exists_section_of_forall_eq p hp
  let z : 𝟙_ (Over S) ⟶ G.X := Over.homMk f hw
  refine ⟨z, Over.OverMorphism.ext ?_⟩
  change (toUnit U).left ≫ f = p.left
  have hunit : (toUnit U).left = U.hom := by simp
  rwa [hunit]

include hj in
/-- A centralizer cocycle that is a coboundary in the ambient group gives
a conjugate section over the base by descent of the conjugate over the cover. -/
theorem exists_section_of_centralizer_coboundary [EffectiveEpi U.hom] (ξ : Cocycle I U)
    (g : U ⟶ G.X) (hg : ∀ {Z : Over S} (a b : Z ⟶ U),
      ξ.toFun a b ≫ j.hom.hom = (a ≫ g) * (b ≫ g)⁻¹) :
    ∃ y : 𝟙_ (Over S) ⟶ G.X, toUnit U ≫ y = g⁻¹ * (toUnit U ≫ x) * g := by
  apply exists_section_pullback_eq
  intro Z a b
  have hc : (a ≫ g) * (b ≫ g)⁻¹ ∈ (G.pointCentralizer x).carrier Z := by
    rw [← hj.2, ← hg a b]
    exact SubgroupFunctor.mem_range.mpr ⟨ξ.toFun a b, rfl⟩
  rw [G.mem_pointCentralizer] at hc
  simp only [MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc, comp_toUnit]
  calc
    _ = (a ≫ g)⁻¹ * ((toUnit Z ≫ x) * ((a ≫ g) * (b ≫ g)⁻¹)) * (b ≫ g) := by group
    _ = _ := by rw [← hc]; group

private theorem section_pullback_injective [Epi U.hom] :
    Function.Injective (fun z : 𝟙_ (Over S) ⟶ G.X => toUnit U ≫ z) := by
  intro y z h
  apply Over.OverMorphism.ext
  apply (cancel_epi U.hom).mp
  have he := congrArg (fun q : U ⟶ G.X => q.left) h
  have hunit : (toUnit U).left = U.hom := by simp
  simpa only [Over.comp_left, hunit] using he

/-- Two conjugate sections have the same centralizer cocycle class exactly
when they are conjugate over the base. -/
theorem centralizerCocycle_cohomologous_iff [EffectiveEpi U.hom]
    {z : 𝟙_ (Over S) ⟶ G.X} (g h : U ⟶ G.X)
    (hg : toUnit U ≫ y = g⁻¹ * (toUnit U ≫ x) * g)
    (hh : toUnit U ≫ z = h⁻¹ * (toUnit U ≫ x) * h) :
    (centralizerCocycleOfConjugator hj g hg).Cohomologous
      (centralizerCocycleOfConjugator hj h hh) ↔ IsConj y z := by
  constructor
  · rintro ⟨f, hf⟩
    let c : U ⟶ G.X := f ≫ j.hom.hom
    let r : U ⟶ G.X := g⁻¹ * c * h
    have hr {Z : Over S} (a b : Z ⟶ U) : a ≫ r = b ≫ r := by
      have he := congrArg (fun q : Z ⟶ I.X => q ≫ j.hom.hom) (hf a b)
      simp only [Cocycle.twist, MonObj.mul_comp, GrpObj.inv_comp, Category.assoc,
        centralizerCocycleOfConjugator_apply] at he
      change (a ≫ h) * (b ≫ h)⁻¹ =
        (a ≫ c)⁻¹ * ((a ≫ g) * (b ≫ g)⁻¹) * (b ≫ c) at he
      simp only [r, MonObj.comp_mul, GrpObj.comp_inv]
      calc
        _ = (a ≫ g)⁻¹ * (a ≫ c) * ((a ≫ h) * (b ≫ h)⁻¹) * (b ≫ h) := by group
        _ = _ := by rw [he]; group
    obtain ⟨s, hs⟩ := exists_section_pullback_eq r hr
    have hc : c * (toUnit U ≫ x) = (toUnit U ≫ x) * c := by
      apply (G.mem_pointCentralizer x c).mp
      rw [← hj.2]
      exact SubgroupFunctor.mem_range.mpr ⟨f, rfl⟩
    have hc' : c⁻¹ * (toUnit U ≫ x) * c = toUnit U ≫ x := by
      rw [mul_assoc, ← hc, ← mul_assoc, inv_mul_cancel, one_mul]
    refine isConj_iff.mpr ⟨s⁻¹, ?_⟩
    apply (section_pullback_injective (U := U) (G := G))
    simp only [MonObj.comp_mul, GrpObj.comp_inv, inv_inv, hs, hg, hh]
    calc
      _ = h⁻¹ * (c⁻¹ * (toUnit U ≫ x) * c) * h := by dsimp [r]; group
      _ = _ := by rw [hc']
  · intro hconj
    obtain ⟨s, hs⟩ := isConj_iff.mp hconj
    let q : U ⟶ G.X := toUnit U ≫ s⁻¹
    let c : U ⟶ G.X := g * q * h⁻¹
    have he : h⁻¹ * (toUnit U ≫ x) * h = q⁻¹ * (g⁻¹ * (toUnit U ≫ x) * g) * q := by
      have hbase := congrArg (fun p : 𝟙_ (Over S) ⟶ G.X => toUnit U ≫ p) hs
      simpa only [q, MonObj.comp_mul, GrpObj.comp_inv, inv_inv, hg, hh] using hbase.symm
    have hc : c ∈ (G.pointCentralizer x).carrier U := by
      rw [G.mem_pointCentralizer]
      calc
        _ = g * q * (h⁻¹ * (toUnit U ≫ x) * h) * h⁻¹ := by dsimp [c]; group
        _ = _ := by rw [he]; dsimp [c]; group
    rw [← hj.2] at hc
    obtain ⟨f, hf⟩ := SubgroupFunctor.mem_range.mp hc
    refine ⟨f, fun a b => ?_⟩
    let := hj.1
    apply (cancel_mono j.hom.hom).mp
    simp only [Cocycle.twist, MonObj.mul_comp, GrpObj.inv_comp, Category.assoc,
      centralizerCocycleOfConjugator_apply, hf, c]
    simp only [MonObj.comp_mul, GrpObj.comp_inv, q, ← Category.assoc, comp_toUnit]
    group

/-- Conjugacy classes over the base whose representatives become conjugate to
the specified section over the cover. -/
def ConjClassesOnCover (U : Over S) (x : 𝟙_ (Over S) ⟶ G.X) : Type u :=
  Quotient ((IsConj.setoid (𝟙_ (Over S) ⟶ G.X)).comap
    (Subtype.val : {y : 𝟙_ (Over S) ⟶ G.X // IsConjOnCover U x y} → _))

/-- Cocycle classes on the cover with trivial image in the ambient group. -/
def CentralizerCohomologyKernelOnCover (U : Over S) (j : I ⟶ G) : Type (u + 1) :=
  Quotient ((Cocycle.cohomologySetoid I U).comap
    (Subtype.val : {ξ : Cocycle I U // (ξ.map j).IsTrivial} → _))

include hj in
/-- The conjugacy fibre of a section over an effective-epi cover is the
kernel of the centralizer cohomology map on that cover. -/
def conjClassesOnCoverEquivCentralizerCohomologyKernel [EffectiveEpi U.hom] :
    ConjClassesOnCover U x ≃ CentralizerCohomologyKernelOnCover U j := by
  let F (z : {y : 𝟙_ (Over S) ⟶ G.X // IsConjOnCover U x y}) :
      {ξ : Cocycle I U // (ξ.map j).IsTrivial} :=
    ⟨centralizerCocycleOfConjugator hj z.property.choose z.property.choose_spec,
      isTrivial_map_centralizerCocycleOfConjugator hj z.property.choose z.property.choose_spec⟩
  let M : ConjClassesOnCover U x → CentralizerCohomologyKernelOnCover U j :=
    Quotient.map F fun a b hab =>
      (centralizerCocycle_cohomologous_iff hj _ _ a.property.choose_spec
        b.property.choose_spec).mpr hab
  refine Equiv.ofBijective M ⟨?_, ?_⟩
  · intro a b h
    revert h
    refine Quotient.inductionOn₂ a b fun y z he => ?_
    exact Quotient.sound ((centralizerCocycle_cohomologous_iff hj _ _ y.property.choose_spec
      z.property.choose_spec).mp (Quotient.exact he))
  · refine Quotient.ind fun ξ => ?_
    obtain ⟨g, hg⟩ := ξ.property
    obtain ⟨y, hy⟩ := exists_section_of_centralizer_coboundary hj ξ.val g hg
    let z : {y : 𝟙_ (Over S) ⟶ G.X // IsConjOnCover U x y} := ⟨y, ⟨g, hy⟩⟩
    refine ⟨Quotient.mk _ z, Quotient.sound ?_⟩
    change (F z).val.Cohomologous ξ.val
    have h₁ : (F z).val.Cohomologous (centralizerCocycleOfConjugator hj g hy) :=
      (centralizerCocycle_cohomologous_iff hj _ _ z.property.choose_spec hy).mpr (IsConj.refl _)
    have h₂ : (centralizerCocycleOfConjugator hj g hy).Cohomologous ξ.val := by
      refine ⟨1, fun a b => ?_⟩
      simp only [Cocycle.twist, MonObj.comp_one, inv_one, one_mul, mul_one]
      let := hj.1
      apply (cancel_mono j.hom.hom).mp
      rw [centralizerCocycleOfConjugator_apply]
      exact hg a b
    exact h₁.trans h₂

end Langlands.GroupScheme
