import Langlands.GroupScheme.KottwitzCoverComparison
import Langlands.GroupScheme.Descent.FiniteStageLocalIsoRecovery
import Langlands.GroupScheme.Rational.FiniteFieldCocycleTorusReduction
import Langlands.GroupScheme.QuasiSplitInnerAlignment

/-! # Alignment of geometrically inner comparisons of quasi-split groups -/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.KottwitzCoverComparison
open GaloisCocycle

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω]
  {G H : GroupScheme (Spec (CommRingCat.of k))}

set_option backward.isDefEq.respectTransparency false in
/-- A conjugation identity on all tests can be checked after surjective flat refinement. -/
private theorem descend_conjugation {U V : Over (Spec (CommRingCat.of k))}
    (e : LocalGroupIso G H U) (r : U ⟶ U) (c : U ⟶ G.X) (p : V ⟶ U)
    [Flat p.left] [Surjective p.left]
    (h : ∀ {W : Over (Spec (CommRingCat.of k))} (b : W ⟶ V) (x : W ⟶ G.X),
      e.toFun (b ≫ p) (((b ≫ p) ≫ c) * x * ((b ≫ p) ≫ c)⁻¹) = e.toFun ((b ≫ p) ≫ r) x)
    {T : Over (Spec (CommRingCat.of k))} (a : T ⟶ U) (x : T ⟶ G.X) :
    e.toFun a ((a ≫ c) * x * (a ≫ c)⁻¹) = e.toFun (a ≫ r) x := by
  let W := Over.mk (pullback.snd p.left a.left ≫ T.hom)
  let t : W ⟶ T := Over.homMk (pullback.snd p.left a.left)
  let b : W ⟶ V := Over.homMk (pullback.fst p.left a.left) (by
    rw [← Over.w p, ← Category.assoc, pullback.condition, Category.assoc, Over.w a]
    rfl)
  let : Epi t.left := Flat.epi_of_flat_of_surjective (pullback.snd p.left a.left)
  let : Epi t := Over.epi_of_epi_left t
  have hab : b ≫ p = t ≫ a := Over.OverMorphism.ext pullback.condition
  apply (cancel_epi t).mp
  rw [← e.naturality, ← e.naturality, MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv,
    ← Category.assoc t a c, ← Category.assoc t a r, ← hab]
  exact h b (t ≫ x)

variable [CharZero k] [Algebra.IsAlgebraic k Ω] [IsAlgClosed Ω]

/-- The finite model of the comparison can be taken over a Galois field. -/
private theorem galois_model (hG : IsQuasiSplit G) (hH : IsQuasiSplit H)
    (e : LocalGroupIso G H (cover k Ω)) :
    ∃ E : IntermediateField k Ω, FiniteDimensional k E ∧ IsGalois k E ∧
      ∃ f : LocalGroupIso G H (cover k E), f.refine (coverMap k E Ω) = e := by
  let : IsAffineHom G.X.hom := hG.isConnectedReductive.isAffineHom
  let : Smooth H.X.hom := hH.isConnectedReductive.smooth
  let D := Descent.FiniteStage.isoModel k Ω e.toBaseChangeIso
  let L := D.fieldOfDefinition.1
  let : FiniteDimensional k L := D.fieldOfDefinition.2
  let E := IntermediateField.normalClosure k L Ω
  let j : L →ₐ[k] E := IntermediateField.inclusion L.le_normalClosure
  refine ⟨E, inferInstance, inferInstance, D.localIso.refine (ringTestMap k j), ?_⟩
  have hr : D.localIso.refine (ringTestMap k L.val) = e := by
    exact D.localIso_refine.trans (LocalGroupIso.ofBaseChangeIso_toBaseChangeIso e)
  have hp : coverMap k E Ω ≫ ringTestMap k j = ringTestMap k L.val :=
    (ringTestMap_comp k j E.val).symm
  apply LocalGroupIso.ext_toFun
  intro T a x
  erw [LocalGroupIso.refine_toFun, LocalGroupIso.refine_toFun, Category.assoc, hp]
  exact congrArg (fun z : LocalGroupIso G H (cover k Ω) => z.toFun a x) hr

/-- Enlarge a finite Galois intermediate field so that finitely many geometric
points are all represented there. -/
private theorem common_field [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (E : IntermediateField k Ω) [FiniteDimensional k E] {I : Type u} [Finite I]
    (c : I → (cover k Ω ⟶ G.X)) :
    ∃ M : IntermediateField k Ω, FiniteDimensional k M ∧ IsGalois k M ∧ E ≤ M ∧
      ∀ i, ∃ d : cover k M ⟶ G.X, coverMap k M Ω ≫ d = c i := by
  choose F hF _ d hd using fun i => Cocycle.exists_finite_factor G (c i) (∅ : Set Ω)
  let D := E ⊔ ⨆ i, F i
  let M := IntermediateField.normalClosure k D Ω
  refine ⟨M, inferInstance, inferInstance, le_sup_left.trans D.le_normalClosure, fun i => ?_⟩
  let j : F i →ₐ[k] M := IntermediateField.inclusion
    ((le_iSup F i).trans (le_sup_right.trans D.le_normalClosure))
  refine ⟨ringTestMap k j ≫ d i, ?_⟩
  change ringTestMap k M.val ≫ ringTestMap k j ≫ d i = _
  rw [← Category.assoc, ← ringTestMap_comp]
  exact hd i

set_option maxHeartbeats 600000 in
/-- The discrepancy of a geometric comparison is already inner over a suitable
finite Galois field of definition. -/
private theorem inner_model (hG : IsQuasiSplit G) (hH : IsQuasiSplit H)
    (e : LocalGroupIso G H (cover k Ω)) (he : Inner e) :
    ∃ M : IntermediateField k Ω, FiniteDimensional k M ∧ IsGalois k M ∧
      ∃ f : LocalGroupIso G H (cover k M), Inner f ∧ f.refine (coverMap k M Ω) = e := by
  let : IsAffineHom G.X.hom := hG.isConnectedReductive.isAffineHom
  let : Smooth G.X.hom := hG.isConnectedReductive.smooth
  obtain ⟨E, hE, hgal, f, rfl⟩ := galois_model hG hH e
  choose c hc using fun σ : E ≃ₐ[k] E => he (σ.liftNormal Ω)
  obtain ⟨M, hM, hgalM, hEM, hd⟩ := common_field E c
  let : Algebra E M := (IntermediateField.inclusion hEM).toAlgebra
  let : IsScalarTower k E M := IsScalarTower.of_algebraMap_eq' rfl
  let q := coverMap k E M
  let p := coverMap k M Ω
  have hpq : p ≫ q = coverMap k E Ω :=
    (ringTestMap_comp k (IntermediateField.inclusion hEM) M.val).symm
  refine ⟨M, hM, hgalM, f.refine q, ?_, ?_⟩
  · intro τ
    obtain ⟨d, hd⟩ := hd (τ.restrictNormal E)
    obtain ⟨-, hflat, hsurj⟩ := Cocycle.ringTestMap_fpqc M.val
    let : Flat p.left := hflat
    let : Surjective p.left := hsurj
    refine ⟨d, descend_conjugation (f.refine q) (arrow k M τ) d p ?_⟩
    intro W b x
    have h := hc (τ.restrictNormal E) b x
    rw [LocalGroupIso.refine_toFun, LocalGroupIso.refine_toFun, Category.assoc b (arrow ..),
      arrow_coverMap, AlgEquiv.restrict_liftNormal] at h
    have hτ : arrow k M τ ≫ q = q ≫ arrow k E (τ.restrictNormal E) := arrow_coverMap k E M τ
    rw [LocalGroupIso.refine_toFun, LocalGroupIso.refine_toFun, Category.assoc b p d, hd,
      Category.assoc b p q, hpq, Category.assoc (b ≫ p) _ q, hτ,
      ← Category.assoc (b ≫ p) q, Category.assoc b p q, hpq, Category.assoc]
    exact h
  · apply LocalGroupIso.ext_toFun
    intro T a x
    change f.toFun ((a ≫ p) ≫ q) x = f.toFun (a ≫ coverMap k E Ω) x
    rw [Category.assoc, hpq]

/-- Quasi-split inner forms identified over an algebraic closure admit a
rational identification agreeing up to a single geometric conjugation. -/
theorem geometric_alignment (hG : IsQuasiSplit G) (hH : IsQuasiSplit H)
    (e : LocalGroupIso G H (cover k Ω)) (he : Inner e) :
    ∃ l : G ≅ H, ∃ c : cover k Ω ⟶ G.X,
      ∀ {U : Over (Spec (CommRingCat.of k))} (a : U ⟶ cover k Ω) (x : U ⟶ G.X),
        x ≫ l.hom.hom.hom = e.toFun a ((a ≫ c) * x * (a ≫ c)⁻¹) := by
  obtain ⟨M, hM, hgal, f, hf, rfl⟩ := inner_model hG hH e he
  obtain ⟨l, hl⟩ := quasiSplitInnerAlignment hG hH f hf
  exact ⟨l, hl Ω⟩

end Langlands.GroupScheme.KottwitzCoverComparison
