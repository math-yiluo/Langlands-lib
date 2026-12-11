import Langlands.Representation.RealReductive.CompactEnvelopingNilradicalCoordinates
import Langlands.Representation.RealReductive.InnerTypeEnvelopingCenterProof

/-! # Equivariant endomorphisms on the nilradical coinvariants -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.CompactEnvelopingInduction

open Langlands.Algebra
open Langlands.Archimedean.HarishChandraPair
open Langlands.Archimedean.InfinitesimalCharacter (envInduction)

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  (P : ParabolicPair R) (E : ModuleRep.{v, u, w} R.compactPair)

scoped instance envelopingCenterCommRing (R : RealReductiveGroup 𝔸 G) :
    CommRing R.envelopingCenter :=
  inferInstanceAs (CommRing
    (Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra)))

/-- The algebra of linear endomorphisms commuting with both actions in compact induction. -/
def endomorphismAlgebra : Subalgebra ℂ (Module.End ℂ (Space E)) :=
  Subalgebra.centralizer ℂ
    (Set.range (fun k : R.maximalCompact => groupAction E k) ∪
      Set.range (fun X : R.complexLieAlgebra => lieAction E X))

theorem mem_endomorphismAlgebra_iff (f : Module.End ℂ (Space E)) :
    f ∈ endomorphismAlgebra E ↔
      (∀ k x, f (groupAction E k x) = groupAction E k (f x)) ∧
      (∀ X x, f (lieAction E X x) = lieAction E X (f x)) := by
  rw [endomorphismAlgebra, Subalgebra.mem_centralizer_iff]
  constructor
  · intro h
    exact ⟨fun k x => DFunLike.congr_fun (h _ (Or.inl ⟨k, rfl⟩)).symm x,
      fun X x => DFunLike.congr_fun (h _ (Or.inr ⟨X, rfl⟩)).symm x⟩
  · rintro ⟨hK, hL⟩ g (⟨k, rfl⟩ | ⟨X, rfl⟩)
    · exact LinearMap.ext fun x => (hK k x).symm
    · exact LinearMap.ext fun x => (hL X x).symm

/-- The nilradical coinvariant space of compact enveloping induction. -/
abbrev NilradicalCoinvariants := Space E ⧸ nilradicalImage P E

private theorem endomorphismAlgebra_preserves_nilradicalImage
    (f : endomorphismAlgebra E) :
    nilradicalImage P E ≤ (nilradicalImage P E).comap f.val := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨X, x, rfl⟩
  change f.val (lieAction E X x) ∈ nilradicalImage P E
  rw [((mem_endomorphismAlgebra_iff E f.val).mp f.property).2]
  exact Submodule.subset_span ⟨X, f.val x, rfl⟩

/-- The action of equivariant endomorphisms on nilradical coinvariants. -/
def coinvariantEndomorphism :
    endomorphismAlgebra E →ₐ[ℂ] Module.End ℂ (NilradicalCoinvariants P E) where
  toFun f := (nilradicalImage P E).mapQ (nilradicalImage P E) f.val
    (endomorphismAlgebra_preserves_nilradicalImage P E f)
  map_one' := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
    rfl
  map_zero' := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
    exact map_zero (nilradicalImage P E).mkQ
  map_mul' f g := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
    rfl
  map_add' f g := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
    exact map_add (nilradicalImage P E).mkQ (f.val x) (g.val x)
  commutes' c := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
    exact map_smul (nilradicalImage P E).mkQ c x

@[simp]
theorem coinvariantEndomorphism_mkQ (f : endomorphismAlgebra E) (x : Space E) :
    coinvariantEndomorphism P E f ((nilradicalImage P E).mkQ x) =
      (nilradicalImage P E).mkQ (f.val x) :=
  rfl

/-- For an inner-type group, central enveloping operators are equivariant. -/
def centerEndomorphism (hR : R.IsInnerType) :
    R.envelopingCenter →ₐ[ℂ] endomorphismAlgebra E :=
  ((envelopingAction E).comp R.envelopingCenter.val).codRestrict _ (fun z => by
    refine (mem_endomorphismAlgebra_iff E _).mpr ⟨?_, ?_⟩
    · intro k x
      have h :
          (envelopingAction E z.val).comp (groupAction E k) =
            (groupAction E k).comp (envelopingAction E z.val) := by
        apply InducedAlgebraModule.hom_ext (compactInclusion R) (coefficientAction E)
        intro a e
        change envelopingAction E z.val (groupAction E k (tensor E a e)) =
          groupAction E k (envelopingAction E z.val (tensor E a e))
        simp only [groupAction_tensor, envelopingAction_tensor, map_mul,
          innerTypeEnvelopingCenter 𝔸 G R hR (k : G) z.val z.property]
      exact DFunLike.congr_fun h x
    · intro X x
      change (envelopingAction E z.val * envelopingAction E (UniversalEnvelopingAlgebra.ι ℂ X)) x =
        (envelopingAction E (UniversalEnvelopingAlgebra.ι ℂ X) * envelopingAction E z.val) x
      have hc := Subalgebra.mem_center_iff.mp z.property (UniversalEnvelopingAlgebra.ι ℂ X)
      rw [← map_mul, ← map_mul, hc])

@[simp]
theorem centerEndomorphism_coe (hR : R.IsInnerType) (z : R.envelopingCenter) :
    (centerEndomorphism E hR z).val = envelopingAction E z.val :=
  rfl

private theorem endomorphism_commutes_enveloping (f : endomorphismAlgebra E)
    (a : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) (x : Space E) :
    f.val (envelopingAction E a x) = envelopingAction E a (f.val x) := by
  induction a using envInduction generalizing x with
  | algebraMap c => simp
  | ι X => exact ((mem_endomorphismAlgebra_iff E f.val).mp f.property).2 X x
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | mul a b ha hb => simp only [map_mul, Module.End.mul_apply, ha, hb]

/-- Scalar multiplication by the enveloping centre on the equivariant endomorphism algebra. -/
abbrev endomorphismCenterAlgebra (hR : R.IsInnerType) :
    Algebra R.envelopingCenter (endomorphismAlgebra E) :=
  (centerEndomorphism E hR).toRingHom.toAlgebra' fun z f =>
    Subtype.ext (LinearMap.ext fun x => (endomorphism_commutes_enveloping E f z.val x).symm)

/-- The centre acts on nilradical coinvariants by the descended central operators. -/
def coinvariantCenterAction (hR : R.IsInnerType) :
    R.envelopingCenter →ₐ[ℂ] Module.End ℂ (NilradicalCoinvariants P E) :=
  (coinvariantEndomorphism P E).comp (centerEndomorphism E hR)

@[simp]
theorem coinvariantCenterAction_mkQ (hR : R.IsInnerType) (z : R.envelopingCenter) (x : Space E) :
    coinvariantCenterAction P E hR z ((nilradicalImage P E).mkQ x) =
      (nilradicalImage P E).mkQ (envelopingAction E z.val x) :=
  rfl

/-- Nilradical coinvariants as a module over the enveloping centre. -/
abbrev coinvariantCenterModule (hR : R.IsInnerType) :
    Module R.envelopingCenter (NilradicalCoinvariants P E) :=
  Module.compHom _ (coinvariantCenterAction P E hR).toRingHom

theorem coinvariantCenter_isScalarTower (hR : R.IsInnerType) :
    letI := coinvariantCenterModule P E hR
    IsScalarTower ℂ R.envelopingCenter (NilradicalCoinvariants P E) := by
  let := coinvariantCenterModule P E hR
  refine ⟨fun c z x => ?_⟩
  change coinvariantCenterAction P E hR (c • z) x =
    c • coinvariantCenterAction P E hR z x
  rw [map_smul]
  rfl

set_option maxHeartbeats 650000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- The descended action is linear over the enveloping centre. -/
def centerLinearCoinvariantEndomorphism (hR : R.IsInnerType) :
    letI := endomorphismCenterAlgebra E hR
    letI := coinvariantCenterModule P E hR
    endomorphismAlgebra E →ₐ[R.envelopingCenter]
      Module.End R.envelopingCenter (NilradicalCoinvariants P E) := by
  letI := endomorphismCenterAlgebra E hR
  letI := coinvariantCenterModule P E hR
  exact
    { toFun := fun f =>
        { (coinvariantEndomorphism P E f).toAddHom with
          map_smul' := fun z x => by
            change (coinvariantEndomorphism P E f *
              coinvariantEndomorphism P E (centerEndomorphism E hR z)) x = _
            change _ = (coinvariantEndomorphism P E (centerEndomorphism E hR z) *
              coinvariantEndomorphism P E f) x
            rw [← map_mul, ← map_mul]
            exact DFunLike.congr_fun (congrArg (coinvariantEndomorphism P E)
              (Algebra.commutes (A := endomorphismAlgebra E) z f).symm) x }
      map_one' := LinearMap.ext fun x =>
        DFunLike.congr_fun (map_one (coinvariantEndomorphism P E)) x
      map_zero' := LinearMap.ext fun x =>
        DFunLike.congr_fun (map_zero (coinvariantEndomorphism P E)) x
      map_mul' := fun f g => LinearMap.ext fun x =>
        DFunLike.congr_fun (map_mul (coinvariantEndomorphism P E) f g) x
      map_add' := fun f g => LinearMap.ext fun x =>
        DFunLike.congr_fun (map_add (coinvariantEndomorphism P E) f g) x
      commutes' := fun _ => LinearMap.ext fun _ => rfl }

theorem centerLinearCoinvariantEndomorphism_apply (hR : R.IsInnerType)
    (f : endomorphismAlgebra E) (x : NilradicalCoinvariants P E) :
    centerLinearCoinvariantEndomorphism P E hR f x = coinvariantEndomorphism P E f x :=
  rfl

end Langlands.RealReductive.CompactEnvelopingInduction
