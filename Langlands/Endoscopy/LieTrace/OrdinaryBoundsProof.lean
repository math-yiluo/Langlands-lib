import Langlands.Endoscopy.LieTrace.OrdinaryBounds
import Langlands.GroupScheme.Lie.FieldExtension

/-! # Proof of the reduction of ordinary bounds to integral charts -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
namespace OrdinaryBoundsProof
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LocalDuality Data Parameter Generic TransferFactor LieKernel HarmonicAnalysis
open scoped ValuativeRel _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie
  Weighted.RationalLie LieKernel.Instances

universe u

section Chart
variable {F : Type u} [Field F] (K : Type u) [Field K] [Algebra F K]

variable {G S : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [IsAffineHom S.X.hom]

theorem value_eq {x : Space G} (X : TorusChart x) (α : splitCharacters F K X.T) :
    X.value K α = ((Lie.characterValue α (Lie.kernelFieldExtension (K := K) X.T.toGrp X.t).val :
      (DualNumber K)ˣ) : DualNumber K).snd := rfl

/-- Character values at chart coordinates are compatible with torus homomorphisms carrying
one coordinate to the other. -/
theorem value_comp {x : Space G} {z : Space S} (X : TorusChart x) (Z : TorusChart z)
    (f : X.T ⟶ Z.T) (hf : Lie.targetMap (CommGroupScheme.groupHom f) F X.t = Z.t)
    (α : splitCharacters F K Z.T) :
    X.value K ((CommGroupScheme.baseChange (algebraBaseMap F K)).map f ≫ α) =
      Z.value K α := by
  rw [value_eq, value_eq, ← hf, Lie.kernelFieldExtension_target, lieKernelTarget_val]
  exact congrArg (fun u : (DualNumber K)ˣ => (u : DualNumber K).snd)
    (Lie.characterValue_comp ((CommGroupScheme.baseChange (algebraBaseMap F K)).map f) α _)

theorem integral_of_hom [ValuativeRel F] {x : Space G} {z : Space S} (X : TorusChart x)
    (Z : TorusChart z) (f : X.T ⟶ Z.T)
    (hf : Lie.targetMap (CommGroupScheme.groupHom f) F X.t = Z.t) {c : F}
    (h : X.Integral K c) : Z.Integral K c := by
  intro α
  rw [← value_comp K X Z f hf α]
  exact h _

/-- Integrality of charts is transported along torus isomorphisms matching the coordinates. -/
theorem integral_iff [ValuativeRel F] {x : Space G} {z : Space S} (X : TorusChart x)
    (Z : TorusChart z) (a : X.T ≅ Z.T)
    (ha : Lie.targetMap (CommGroupScheme.groupHom a.hom) F X.t = Z.t) {c : F} :
    X.Integral K c ↔ Z.Integral K c := by
  refine ⟨integral_of_hom K X Z a.hom ha, integral_of_hom K Z X a.inv ?_⟩
  rw [← ha]
  apply Subtype.ext
  simp only [lieKernelTarget_val, Category.assoc]
  have h : (CommGroupScheme.groupHom a.hom).hom.hom ≫ (CommGroupScheme.groupHom a.inv).hom.hom =
      𝟙 _ := by
    change (CommGroupScheme.groupHom (a.hom ≫ a.inv)).hom.hom = _
    rw [Iso.hom_inv_id]
    rfl
  rw [h, Category.comp_id]

theorem algebraMap_integral [ValuativeRel F] {a : F} (ha : a ∈ 𝒪[F]) :
    IsIntegral 𝒪[F] (algebraMap F K a) := by
  have h : algebraMap F K a = algebraMap 𝒪[F] K ⟨a, ha⟩ :=
    (IsScalarTower.algebraMap_apply 𝒪[F] F K ⟨a, ha⟩).symm
  rw [h]
  exact isIntegral_algebraMap

/-- Integrality after scaling persists under further integral scaling. -/
theorem integral_mul [ValuativeRel F] {x : Space G} (X : TorusChart x) {b : F}
    (h : X.Integral K b) {a : F} (ha : a ∈ 𝒪[F]) : X.Integral K (a * b) := by
  intro α
  rw [map_mul, mul_assoc]
  exact (algebraMap_integral K ha).mul (h α)

end Chart

section Uniform
variable {F : Type u} [Field F] [ValuativeRel F] (K : Type u) [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [TopologicalSpace (Space G)]

/-- On a compact set, the charts of all rational conjugates are integral after one common
scaling. -/
theorem exists_uniform {U : F → Set (Space G)} (hopen : ∀ c, IsOpen (U c))
    (hinv : ∀ c (g : rationalPoints G) x, g • x ∈ U c ↔ x ∈ U c)
    (hexact : ∀ c x (X : TorusChart x), x ∈ U c ↔ X.Integral K c)
    (hcover : ∀ x, ∃ c ∈ 𝒪[F], c ≠ 0 ∧ x ∈ U c) {C : Set (Space G)} (hC : IsCompact C) :
    ∃ c : F, c ≠ 0 ∧ ∀ x (X : TorusChart x) (g : rationalPoints G), g • x ∈ C →
      X.Integral K c := by
  classical
  let Idx := {c : F // c ∈ 𝒪[F] ∧ c ≠ 0}
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun i : Idx => U i.val) (fun i => hopen _)
    (fun y _ => by
      obtain ⟨c, hcO, hc, hy⟩ := hcover y
      exact Set.mem_iUnion.2 ⟨⟨c, hcO, hc⟩, hy⟩)
  refine ⟨∏ i ∈ t, (i.val : F), Finset.prod_ne_zero_iff.2 fun i _ => i.2.2, ?_⟩
  intro x X g hg
  obtain ⟨i, hi, hgi⟩ := Set.mem_iUnion₂.1 (ht hg)
  have hxi : X.Integral K i.val := (hexact _ x X).1 ((hinv _ g x).1 hgi)
  rw [← Finset.prod_erase_mul t _ hi]
  exact integral_mul K X hxi (prod_mem fun j _ => j.2.1)

end Uniform

section Diagram
variable {F : Type u} [Field F] [ValuativeRel F] {K : Type u} [Field K] [Algebra F K]
  {G S H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
  {C : OrdinaryContext K G S H}

/-- The two ends of a diagram have integral charts for the same scalings. -/
theorem diagram_integral_iff {y : Space H} {x : Space G} (d : C.Diagram y x) {c : F} :
    d.X.toTorus.Integral K c ↔ d.target.Y.toTorus.Integral K c :=
  (integral_iff K d.X.toTorus d.target.Z.toTorus d.b d.point).trans
    (integral_iff K d.target.Y.toTorus d.target.Z.toTorus d.target.a d.target.point).symm

end Diagram

theorem ordinaryBoundsReduction : OrdinaryBoundsReductionStatement.{u} := by
  intro hcut hcomp hcharts hreps hfib F K _ _ _ _ _ _ _ _ G S H _ _ _ _ _ _ C D hG hS hH hD
  obtain ⟨hrowsD, himage, -⟩ := hD
  have hset : ∀ y, {x | D.image y x} = {x | Nonempty (C.Diagram y x)} :=
    fun y => Set.ext fun x => himage y x
  have hset' : ∀ z, {w | D.image w z} = {w | Nonempty (C.Diagram w z)} :=
    fun z => Set.ext fun w => himage w z
  obtain ⟨hfibG, hfibH⟩ := hfib C hG hS hH
  have hrowchart : ∀ y ∈ D.rows, Nonempty (TorusChart y) := by
    intro y hy
    rw [hrowsD] at hy
    obtain ⟨h, v, -, -, hv, -⟩ := hy
    exact hcharts H hH C.pinH.toSplitPinning.inclusion C.pinH.toSplitPinning.isMaximalTorus
      y h v hv
  refine ⟨⟨fun y hy => ⟨?_, hreps H hH y (hrowchart y hy)⟩, fun z hz => ⟨?_, fun w hw => ?_⟩⟩,
    ?_⟩
  · rw [hset]
    exact hfibG y (hrowsD ▸ hy)
  · rw [hset']
    exact hfibH z hz
  · obtain ⟨d⟩ := (himage w z).1 hw
    exact hreps H hH w ⟨d.target.Y.toTorus⟩
  · intro K0 hK0
    obtain ⟨UG, hGclopen, hGinv, -, hGexact, hGcover⟩ := hcut (K := K) G hG
    obtain ⟨UH, hHclopen, hHinv, hHstable, hHexact, -⟩ := hcut (K := K) H hH
    obtain ⟨c, hc, hcK⟩ :=
      exists_uniform K (fun c => (hGclopen c).isOpen) hGinv hGexact hGcover hK0
    refine ⟨{r | r.y ∈ UH c}, UH c, hHclopen c, ?_, ?_, ?_, ?_⟩
    · obtain ⟨L, hL, hLmem⟩ := hcomp (K := K) G hG c hc
      refine ⟨L, hL, ?_⟩
      rintro x ⟨r, hr, j, rfl⟩
      obtain ⟨d⟩ := (himage _ _).1 (r.X.reps.mem j)
      exact hLmem _ ⟨_, d.X.toTorus,
        (diagram_integral_iff d).2 ((hHexact c _ d.target.Y.toTorus).1 hr), ⟨1, by simp; rfl⟩⟩
    · obtain ⟨L, hL, hLmem⟩ := hcomp (K := K) H hH c hc
      refine ⟨L, hL, ?_⟩
      rintro w ⟨r, hr, j, rfl⟩
      obtain ⟨Y⟩ := hrowchart r.y r.mem
      exact hLmem _ ⟨r.y, Y, (hHexact c _ Y).1 hr, r.Y.reps.mem j⟩
    · intro r j g hg
      obtain ⟨d⟩ := (himage _ _).1 (r.X.reps.mem j)
      exact (hHexact c _ d.target.Y.toTorus).2 ((diagram_integral_iff d).1 (hcK _ d.X.toTorus g hg))
    · intro r j g
      rw [hHinv]
      exact (hHstable c r.y _ (r.Y.reps.mem j)).symm

end OrdinaryBoundsProof

export OrdinaryBoundsProof (ordinaryBoundsReduction)

end Langlands.Endoscopy.LieTrace
