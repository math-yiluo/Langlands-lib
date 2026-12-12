import Langlands.AbelianScheme.InertiaFixedFieldNeronSpecialFibre
import Langlands.AbelianScheme.Tate.PrimeMonodromyBaseChange
import Langlands.Galois.Local.InertiaFixedFieldResidueAction

/-! # Equivariance of restriction and reduction over the inertia fixed field -/

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing ValuativeRel Langlands.GroupScheme
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.LocalGalois.SepClosed
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.AbelianScheme.Tate.PrimeAdic

open GroupScheme.Tate.PrimeAdic (pointMap evaluation_pointMap rationalPointMap)

set_option maxHeartbeats 600000 in
/-- Monodromy of a point-precomposition loop acts on the rational Tate module by
precomposition of the points in the prime-power torsion system. -/
theorem rationalMonodromy_pointPrecompositionAut
    {S : Scheme.{u}} {Ω : Type u} [Field Ω] (s : Spec (.of Ω) ⟶ S)
    (hfin : ∀ Y : Cover S, Finite (Fiber s Y)) (htor : TorsionFiniteEtaleStatement.{u})
    (A : AbelianScheme S) (ℓ : ℕ) [Fact ℓ.Prime]
    (hu : ∀ n : ℕ, IsUnit ((ℓ ^ n : ℕ) : Γ(S, ⊤)))
    {a : Spec (.of Ω) ≅ Spec (.of Ω)} (ha : a.hom ≫ s = s) :
    (rationalMonodromy s hfin htor A ℓ hu
      (pointPrecompositionAut (hs := hfin) ha)).toLinearMap =
      rationalPointMap ℓ (precompPoints (Over.homMk a.hom ha) A.toGrp) := by
  have h : monodromyMap s hfin htor A ℓ hu (pointPrecompositionAut (hs := hfin) ha) =
      pointMap ℓ (precompPoints (Over.homMk a.hom ha) A.toGrp) := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext n
    change (evaluation A (Over.mk s) ℓ n) (monodromyMap s hfin htor A ℓ hu
        (pointPrecompositionAut (hs := hfin) ha) x) =
      (GroupScheme.Tate.PrimeAdic.evaluation A.toGrp (Over.mk s) ℓ n)
        (pointMap ℓ (precompPoints (Over.homMk a.hom ha) A.toGrp) x)
    rw [evaluation_monodromyMap, evaluation_pointMap]
    let m := ℓ ^ n
    let hm : 0 < m := pow_pos (Fact.out : ℓ.Prime).pos n
    let τ := pointPrecompositionAut (hs := hfin) ha
    change levelMonodromy s hfin htor A m hm (hu n) τ (x.val n) =
      GroupScheme.Tate.pointLevelMap (precompPoints (Over.homMk a.hom ha) A.toGrp) m (x.val n)
    obtain ⟨y, hy⟩ :=
      (Langlands.AbelianScheme.Tate.kernelLevelEquiv A (Over.mk s) m).surjective (x.val n)
    have hy' : τ.asIso.hom.app (torsionCover htor A m hm (hu n)) y.toMul =
        Over.homMk a.hom ha ≫ y.toMul := by
      apply Over.OverMorphism.ext
      exact pointPrecompositionAut_app_left ha _ _
    rw [← hy, levelMonodromy_kernel, hy']
    apply GroupScheme.Tate.toSection_injective A.toGrp (Over.mk s) m
    let b : Over.mk s ⟶ Over.mk s := Over.homMk a.hom ha
    change (b ≫ y.toMul) ≫
        (kernelι (multiplication A.toGrp m)).hom.hom =
      b ≫ y.toMul ≫ (kernelι (multiplication A.toGrp m)).hom.hom
    exact Category.assoc _ _ _
  exact congrArg (fun T => T.baseChange ℚ_[ℓ]) h

end Langlands.AbelianScheme.Tate.PrimeAdic

namespace Langlands.AbelianScheme.NeronBaseChange

open GroupScheme.Tate.PrimeAdic (rationalPointMap rationalPointMap_comp)

variable (K Ω : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

local notation "E" => absoluteInertiaFixedField K Ω
local notation "W" => absoluteInertiaFixedFieldIntegers K Ω
local notation "V" => 𝒪[K]
local notation "β" => Spec.algebraMap V W
local notation "δ" => geometricSpecialPoint V

/-- The geometric generic point of the strict trait, over the chosen separable closure. -/
def inertiaFixedFieldGeometricGenericPoint : Spec (.of Ω) ⟶ Spec (.of W) :=
  Spec.algebraMap E Ω ≫ Spec.algebraMap W E

/-- The residue projection of the strict trait to the chosen algebraic closure of the base
residue field, written as a geometric point of the trait. -/
def inertiaFixedFieldGeometricSpecialPoint :
    Spec (.of (AlgebraicClosure 𝓀[K])) ⟶ Spec (.of W) :=
  Spec.map (CommRingCat.ofHom (inertiaFixedFieldGeometricResidueMap K Ω))

theorem inertiaFixedFieldGeometricSpecialPoint_comp :
    inertiaFixedFieldGeometricSpecialPoint K Ω ≫ β = δ := by
  simp only [inertiaFixedFieldGeometricSpecialPoint, geometricSpecialPoint, Spec.algebraMap,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rw [inertiaFixedFieldGeometricResidueMap_base, ResidueField.algebraMap_eq]

/-- The action of an absolute Galois automorphism on the integers of the strict trait,
as an isomorphism of test schemes over the original trait. -/
def inertiaFixedFieldIntegralTestAut (σ : Gal(Ω/K)) : Over.mk β ≅ Over.mk β :=
  Over.isoMk (Scheme.Spec.mapIso (inertiaFixedFieldIntegerAut K Ω σ).toRingEquiv.toCommRingCatIso.op)
    (by
      change Spec.map (CommRingCat.ofHom (inertiaFixedFieldIntegerAut K Ω σ).toRingHom) ≫ β = β
      rw [Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      exact congrArg (fun f => Spec.map (CommRingCat.ofHom f))
        (RingHom.ext (inertiaFixedFieldIntegerAut K Ω σ).commutes))

/-- The residue action of an absolute Galois automorphism as an isomorphism of
geometric special test schemes. -/
def inertiaFixedFieldSpecialTestAut (σ : Gal(Ω/K)) : Over.mk δ ≅ Over.mk δ :=
  letI : IsSepClosed Ω := IsSepClosure.sep_closed K
  Over.isoMk (Scheme.Spec.mapIso (absoluteResidueHom K Ω σ).toRingEquiv.toCommRingCatIso.op) (by
    change Spec.map (CommRingCat.ofHom (absoluteResidueHom K Ω σ).toRingHom) ≫ δ = δ
    rw [geometricSpecialPoint, ← Category.assoc, Spec.algebraMap, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    exact congrArg (fun f => Spec.map (CommRingCat.ofHom f) ≫
      Spec.algebraMap V (ResidueField V)) (RingHom.ext (absoluteResidueHom K Ω σ).commutes))

theorem inertiaFixedFieldGeometricGenericPoint_equivariant (σ : Gal(Ω/K)) :
    Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ inertiaFixedFieldGeometricGenericPoint K Ω =
      inertiaFixedFieldGeometricGenericPoint K Ω ≫ (inertiaFixedFieldIntegralTestAut K Ω σ).hom.left := by
  change Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ inertiaFixedFieldGeometricGenericPoint K Ω =
    inertiaFixedFieldGeometricGenericPoint K Ω ≫
      Spec.map (CommRingCat.ofHom (inertiaFixedFieldIntegerAut K Ω σ).toRingHom)
  simp only [inertiaFixedFieldGeometricGenericPoint, Spec.algebraMap,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f : W →+* Ω => Spec.map (CommRingCat.ofHom f))
    (RingHom.ext fun x => (inertiaFixedFieldIntegerAut_apply K Ω σ x).symm)

theorem inertiaFixedFieldGeometricSpecialPoint_equivariant (σ : Gal(Ω/K)) :
    (inertiaFixedFieldSpecialTestAut K Ω σ).hom.left ≫ inertiaFixedFieldGeometricSpecialPoint K Ω =
      inertiaFixedFieldGeometricSpecialPoint K Ω ≫ (inertiaFixedFieldIntegralTestAut K Ω σ).hom.left := by
  let : IsSepClosed Ω := IsSepClosure.sep_closed K
  change Spec.map (CommRingCat.ofHom (absoluteResidueHom K Ω σ).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (inertiaFixedFieldGeometricResidueMap K Ω)) =
    Spec.map (CommRingCat.ofHom (inertiaFixedFieldGeometricResidueMap K Ω)) ≫
      Spec.map (CommRingCat.ofHom (inertiaFixedFieldIntegerAut K Ω σ).toRingHom)
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rw [inertiaFixedFieldGeometricResidueMap_integerAut K Ω σ]

/-- Reduce a point over the integers of the inertia fixed field to the geometric
special point of the base trait. -/
def inertiaFixedFieldReductionOfPoints (G : CommGroupScheme (Spec (.of V))) :
    (Over.mk β ⟶ G.X) →* (Over.mk δ ⟶ G.X) :=
  precompPoints (Over.homMk (inertiaFixedFieldGeometricSpecialPoint K Ω)
    (inertiaFixedFieldGeometricSpecialPoint_comp K Ω)) G.toGrp

theorem inertiaFixedFieldReductionOfPoints_equivariant (G : CommGroupScheme (Spec (.of V)))
    (σ : Gal(Ω/K)) :
    (precompPoints (inertiaFixedFieldSpecialTestAut K Ω σ).hom G.toGrp).comp
        (inertiaFixedFieldReductionOfPoints K Ω G) =
      (inertiaFixedFieldReductionOfPoints K Ω G).comp
        (precompPoints (inertiaFixedFieldIntegralTestAut K Ω σ).hom G.toGrp) := by
  apply MonoidHom.ext
  intro x
  apply Over.OverMorphism.ext
  simp only [MonoidHom.comp_apply, inertiaFixedFieldReductionOfPoints, precompPoints_apply,
    Over.comp_left, Over.homMk_left, ← Category.assoc]
  rw [inertiaFixedFieldGeometricSpecialPoint_equivariant K Ω σ]

/-- The induced map on rational Tate modules intertwines the integral and residue actions. -/
theorem rationalPointMap_inertiaFixedFieldReductionOfPoints
    (G : CommGroupScheme (Spec (.of V))) (σ : Gal(Ω/K)) (ℓ : ℕ) [Fact ℓ.Prime] :
    (rationalPointMap ℓ (precompPoints (inertiaFixedFieldSpecialTestAut K Ω σ).hom G.toGrp)).comp
        (rationalPointMap ℓ (inertiaFixedFieldReductionOfPoints K Ω G)) =
      (rationalPointMap ℓ (inertiaFixedFieldReductionOfPoints K Ω G)).comp
        (rationalPointMap ℓ (precompPoints (inertiaFixedFieldIntegralTestAut K Ω σ).hom G.toGrp)) := by
  rw [← rationalPointMap_comp, ← rationalPointMap_comp,
    inertiaFixedFieldReductionOfPoints_equivariant K Ω G σ]

end Langlands.AbelianScheme.NeronBaseChange
