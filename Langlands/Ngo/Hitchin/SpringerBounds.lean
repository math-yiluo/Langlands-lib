import Langlands.AlgebraicGeometry.IndSchemePresentation.StageBoundProof
import Langlands.GroupScheme.Loop.SpringerPicardAction
import Langlands.AlgebraicGeometry.IndSchemePresentation.ProjectiveReductionProof

/-! # Enlarging a Springer truncation by bounded Picard translations -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme.Loop Langlands.IndSchemePresentation

namespace Langlands.Ngo.Hitchin.DiscProduct

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {K : Type u} [Field K]
local notation "A₀" => CommAlgCat.of K K
local notation "A₁" => CommAlgCat.of K (ℕ → K)
local notation "t₀" => Over.mk (𝟙 (Spec (CommRingCat.of K)))

section
variable {P : CommAlgCat.{u} K ⥤ CommGrpCat.{u+1}} {F : CommAlgCat.{u} K ⥤ Type (u+1)}
  (a : Picard.FunctorAction (k := CommRingCat.of K) P F)
  (N : IndSchemePresentation (k := CommRingCat.of K) (P ⋙ forget CommGrpCat)) (M : IndSchemePresentation (k := CommRingCat.of K) F)

/-- A whole stage of Picard translations acting on a whole Springer stage
has image in a single stage. -/
theorem smul_stage (hn : N.FiniteType) (hm : M.FiniteType) (d n : ℕ) :
    ∃ m, ∀ g ∈ N.stageRange d, ∀ y ∈ M.stageRange n, (a.action A₀).smul g y ∈ M.stageRange m := by
  let T := {x : F.obj A₀ | ∃ g ∈ N.stageRange d, ∃ y ∈ M.stageRange n, (a.action A₀).smul g y = x}
  suffices h : Interpolates F T by
    obtain ⟨m, hm'⟩ := (stageBound M hm T).1.mpr h
    exact ⟨m, fun g hg y hy => hm' ⟨g, hg, y, hy, rfl⟩⟩
  intro x hx
  change ∀ i, ∃ g ∈ N.stageRange d, ∃ y ∈ M.stageRange n, (a.action A₀).smul g y = x i at hx
  choose g hg y hy hxy using hx
  obtain ⟨φ, p, hφ, hp⟩ := (stageBound N hn _).1.mp ⟨d, Set.Subset.rfl⟩ g hg
  obtain ⟨ψ, r, hψ, hr⟩ := (stageBound M hm _).1.mp ⟨n, Set.Subset.rfl⟩ (y ∘ φ) (fun i => hy (φ i))
  let f : A₁ ⟶ A₁ := CommAlgCat.ofHom (AlgHom.pi (A := fun _ : ℕ => K)
    (fun i => (sequenceEval K (ψ i)).hom))
  refine ⟨φ ∘ ψ, (a.action A₁).smul (P.map f p) r, hφ.comp hψ, fun i => ?_⟩
  have e : f ≫ sequenceEval K i = sequenceEval K (ψ i) := by ext z; rfl
  have e' : P.map (sequenceEval K i) (P.map f p) = g (φ (ψ i)) := by
    rw [← CommGrpCat.comp_apply, ← Functor.map_comp, e]
    exact hp (ψ i)
  rw [a.map_smul, e', hr]
  exact hxy (φ (ψ i))
end

/-- One local truncation, together with a proper scheme covering the
translates needed in the global adjustment. -/
structure LocalBound (K : Type u) [Field K] {L S : Type (u+1)} (act : L → S → S) (H : Set L) where
  scheme : Over (Spec (CommRingCat.of K))
  proper : IsProper scheme.hom
  point : (Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ scheme) → S
  truncation : Set S
  truncate : ∀ x, ∃ z, act z x ∈ truncation
  bounded : ∀ w ∈ H, ∀ y ∈ truncation, act w y ∈ Set.range point

/-- A geometric model in which to compute the truncation of one disc.
The identifications of points allow changes of coordinates. -/
structure SpringerModel (K : Type u) [Field K] {L S : Type (u+1)} (act : L → S → S) where
  P : CommAlgCat.{u} K ⥤ CommGrpCat.{u+1}
  F : CommAlgCat.{u} K ⥤ Type (u+1)
  action : Picard.FunctorAction (k := CommRingCat.of K) P F
  N : IndSchemePresentation (k := CommRingCat.of K) (P ⋙ forget CommGrpCat)
  M : IndSchemePresentation (k := CommRingCat.of K) F
  finitePicard : N.FiniteType
  finiteSpringer : M.FiniteType
  projective : M.Projective
  pic : L ≃ P.obj (CommAlgCat.of K K)
  springer : S ≃ F.obj (CommAlgCat.of K K)
  equivariant : ∀ g x, springer (act g x) =
    (action.action (CommAlgCat.of K K)).smul (pic g) (springer x)

namespace SpringerModel
variable {L S : Type (u+1)} {act : L → S → S} (D : SpringerModel K act)

/-- The test for the field as an algebra over itself. -/
def fieldTest (K : Type u) [Field K] :
    (algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K K)) ≅ Over.mk (𝟙 (Spec (CommRingCat.of K))) :=
  Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ 𝟙 _ = Spec.map (CommRingCat.ofHom (algebraMap K K))
    rw [Category.id_comp, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id])

private theorem lift_field {Z W : Over (Spec (CommRingCat.of K))} (i : Z ⟶ W)
    [IsClosedImmersion i.left] [Surjective i.left] (z : t₀ ⟶ W) : ∃ p : t₀ ⟶ Z, p ≫ i = z := by
  have : IsReduced (Over.mk (𝟙 (Spec (CommRingCat.of K)))).left :=
    inferInstanceAs (IsReduced (Spec (CommRingCat.of K)))
  have := isIso_of_isClosedImmersion_of_surjective (pullback.snd i.left z.left)
  let g := inv (pullback.snd i.left z.left) ≫ pullback.fst i.left z.left
  have e : g ≫ i.left = z.left := by
    unfold g
    rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]
  exact ⟨Over.homMk g (by rw [← Over.w i, ← Category.assoc, e, Over.w]),
    Over.OverMorphism.ext e⟩

/-- A stage covering modulo translations suffices to obtain a proper local
family after allowing any bounded set of adjusting translations. -/
theorem localBound (R : D.M.Reduction) (H : Set L) (d n : ℕ)
    (hH : ∀ w ∈ H, D.pic w ∈ D.N.stageRange d)
    (hn : ∀ x : D.F.obj A₀, ∃ g : D.P.obj A₀, ∃ y ∈ D.M.stageRange n,
      (D.action.action A₀).smul g y = x) :
    ∃ (B : LocalBound K act H) (j : B.scheme ⟶ R.X),
      IsReduced B.scheme.left ∧ IsProjectiveMorphism B.scheme.hom ∧ IsClosedImmersion j.left ∧
      ∀ i, D.springer (B.point i) = R.points A₀ ((fieldTest K).hom ≫ i ≫ j) := by
  let h := smul_stage D.action D.N D.M D.finitePicard D.finiteSpringer d n
  let m := h.choose
  obtain ⟨Z, f, j, hZ, hp, hf, hs, hj, e⟩ := (projectiveReduction D.M D.projective R).2 m
  let point : (t₀ ⟶ Z) → S := fun i => D.springer.symm (R.points A₀ ((fieldTest K).hom ≫ i ≫ j))
  refine ⟨⟨Z, isProper_of_isProjectiveMorphism _ hp, point, D.springer ⁻¹' D.M.stageRange n,
    ?_, ?_⟩, j, hZ, hp, hj, fun i => D.springer.apply_symm_apply _⟩
  · intro x
    let := D.action.action A₀
    obtain ⟨g, y, hy, e⟩ := hn (D.springer x)
    refine ⟨D.pic.symm g⁻¹, ?_⟩
    change D.springer (act _ x) ∈ D.M.stageRange n
    rw [D.equivariant, Equiv.apply_symm_apply, ← e]
    change g⁻¹ • (g • y) ∈ D.M.stageRange n
    rw [inv_smul_smul]
    exact hy
  · intro w hw y hy
    obtain ⟨i, hi⟩ := h.choose_spec (D.pic w) (hH w hw) (D.springer y) hy
    obtain ⟨p, hpf⟩ := lift_field f ((fieldTest K).inv ≫ i)
    refine ⟨p, ?_⟩
    apply D.springer.injective
    unfold point
    rw [Equiv.apply_symm_apply, ← Category.assoc, e, Category.assoc, hpf,
      Iso.hom_inv_id_assoc, D.equivariant]
    exact hi

end SpringerModel
end Langlands.Ngo.Hitchin.DiscProduct
