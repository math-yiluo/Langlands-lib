import Langlands.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_exists_fg_subalgebra_hom_pullback_of_hom_pullback_of_locallyOfFinitePresentation
import Mathlib.FieldTheory.IntermediateField.Algebraic

/-! # Naturality on points after a finite extension of the field of definition -/


noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AlgebraicGeometry

variable {F k : Type u} [Field F] [Field k] [Algebra F k]

local notation "S" => Spec (CommRingCat.of F)
local notation "D" => Spec (CommRingCat.of k)
local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap F k))

variable {X Y X' Y' : Scheme.{u}} {p : X ⟶ Spec (.of F)} {q : Y ⟶ Spec (.of F)}
  {π : X' ⟶ X} {ρ : Y' ⟶ Y} {a : X' ⟶ Spec (.of k)} {c : Y' ⟶ Spec (.of k)}

/-- On sections of two geometric fibres, the image of a translate is the corresponding
translate of the image. Translates are specified by their projections to the models. -/
def PointNaturality (π : X' ⟶ X) (ρ : Y' ⟶ Y) (a : X' ⟶ D)
    (f : X' ⟶ Y') (σ : D ⟶ D) : Prop :=
  ∀ x y : D ⟶ X', x ≫ a = 𝟙 _ → y ≫ a = 𝟙 _ → y ≫ π = σ ≫ x ≫ π →
    y ≫ f ≫ ρ = σ ≫ x ≫ f ≫ ρ


omit [Algebra F k] in
private theorem naturality_of_projection
    {U Z : Scheme.{u}} {u₀ : U ⟶ S} (j : D ⟶ U)
    (r : X' ⟶ pullback p u₀) (t : Y' ⟶ Z) (v : Z ⟶ Y)
    (f : X' ⟶ Y') (g : pullback p u₀ ⟶ Z)
    (hr : r ≫ pullback.fst p u₀ = π) (hs : r ≫ pullback.snd p u₀ = a ≫ j)
    (ht : t ≫ v = ρ) (h : r ≫ g = f ≫ t) (σ : D ⟶ D) (hσ : σ ≫ j = j) :
    PointNaturality (k := k) π ρ a f σ := by
  intro x y hx hy he
  have hyx : y ≫ r = σ ≫ x ≫ r := by
    apply pullback.hom_ext
    · simp only [Category.assoc, hr, he]
    · rw [Category.assoc, hs, Category.assoc σ, Category.assoc x, hs,
        ← Category.assoc y a, ← Category.assoc x a, hx, hy,
        Category.id_comp, hσ]
  rw [← ht, ← Category.assoc f t, ← h, Category.assoc r, ← Category.assoc y r, hyx]
  simp only [Category.assoc]

private theorem projection_exists (p : X ⟶ S) (L : IntermediateField F k) :
    ∃ r : pullback p b ⟶ pullback p (Spec.map (CommRingCat.ofHom (algebraMap F L))),
      r ≫ pullback.fst _ _ = pullback.fst _ _ ∧
      r ≫ pullback.snd _ _ = pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (algebraMap L k)) := by
  refine ⟨pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫
    Spec.map (CommRingCat.ofHom (algebraMap L k))) ?_, pullback.lift_fst .., pullback.lift_snd ..⟩
  rw [pullback.condition, Category.assoc, ← Spec.map_comp]
  rfl

/-- A morphism of geometric fibres over an algebraic extension of a finite field commutes
on points with all translations fixing some finite extension containing a prescribed set. -/
theorem exists_finiteField_pointNaturality [Finite F] [Algebra.IsAlgebraic F k]
    [QuasiCompact p] [QuasiSeparated p] [LocallyOfFinitePresentation q]
    (hX : IsPullback π a p (Spec.map (CommRingCat.ofHom (algebraMap F k))))
    (hY : IsPullback ρ c q (Spec.map (CommRingCat.ofHom (algebraMap F k))))
    (f : X' ⟶ Y') (hf : f ≫ c = a) (s : Finset k) :
    ∃ L : IntermediateField F k, Finite L ∧ (s : Set k) ⊆ L ∧
      ∀ σ : D ⟶ D, σ ≫ Spec.map (CommRingCat.ofHom (algebraMap L k)) =
        Spec.map (CommRingCat.ofHom (algebraMap L k)) → PointNaturality (k := k) π ρ a f σ := by
  let g := hX.isoPullback.inv ≫ f ≫ hY.isoPullback.hom
  have hg : g ≫ pullback.snd q b = pullback.snd p b := by
    simp only [g, Category.assoc, hY.isoPullback_hom_snd, hf, hX.isoPullback_inv_snd]
  obtain ⟨R, hR, hs, g₀, _, hcompare⟩ :=
    exists_fg_subalgebra_hom_pullback_of_hom_pullback_of_locallyOfFinitePresentation p q g hg s
  let L : IntermediateField F k :=
    (show R.IsAlgebraic from fun x _ => Algebra.IsAlgebraic.isAlgebraic x).toIntermediateField
  have : Algebra.IsIntegral F L := inferInstance
  have : Algebra.FiniteType F L := (Subalgebra.fg_iff_finiteType R).mp hR
  have : Module.Finite F L := Algebra.IsIntegral.finite
  obtain ⟨r, hr, hr'⟩ := projection_exists p L
  obtain ⟨t, ht, ht'⟩ := projection_exists q L
  have h : r ≫ g₀ = g ≫ t := hcompare r t hr hr' ht ht'
  refine ⟨L, Module.finite_of_finite F, hs, fun σ hσ => ?_⟩
  refine naturality_of_projection (Spec.map (CommRingCat.ofHom (algebraMap L k)))
    (hX.isoPullback.hom ≫ r) (hY.isoPullback.hom ≫ t) (pullback.fst _ _) f g₀ ?_ ?_ ?_ ?_ σ hσ
  · rw [Category.assoc, hr, hX.isoPullback_hom_fst]
  · rw [Category.assoc, hr', ← Category.assoc, hX.isoPullback_hom_snd]
  · rw [Category.assoc, ht, hY.isoPullback_hom_fst]
  · erw [Category.assoc, h]
    simp only [g, Category.assoc, Iso.hom_inv_id_assoc]

/-- The torus inclusion and the quotient map of a geometric semiabelian presentation
are examples of two arrows to which one can apply a common field of definition. -/
theorem exists_finiteField_pointNaturality_pair [Finite F] [Algebra.IsAlgebraic F k]
    {Z Z' : Scheme.{u}} {r : Z ⟶ S} {τ : Z' ⟶ Z} {d : Z' ⟶ D}
    [QuasiCompact p] [QuasiSeparated p] [LocallyOfFinitePresentation q]
    [QuasiCompact q] [QuasiSeparated q] [LocallyOfFinitePresentation r]
    (hX : IsPullback π a p b) (hY : IsPullback ρ c q b) (hZ : IsPullback τ d r b)
    (f : X' ⟶ Y') (hf : f ≫ c = a) (g : Y' ⟶ Z') (hg : g ≫ d = c) :
    ∃ L : IntermediateField F k, Finite L ∧
      ∀ σ : D ⟶ D, σ ≫ Spec.map (CommRingCat.ofHom (algebraMap L k)) =
        Spec.map (CommRingCat.ofHom (algebraMap L k)) →
        PointNaturality π ρ a f σ ∧ PointNaturality ρ τ c g σ := by
  obtain ⟨M, hM, _, h₁⟩ := exists_finiteField_pointNaturality hX hY f hf ∅
  let : Finite M := hM
  let s := Set.Finite.toFinset (Set.finite_range (fun x : M => (x : k)))
  obtain ⟨L, hL, hs, h₂⟩ := exists_finiteField_pointNaturality hY hZ g hg s
  have hML : M ≤ L := by
    intro x hx
    apply hs
    exact ((Set.finite_range (fun z : M => (z : k))).mem_toFinset).mpr ⟨⟨x, hx⟩, rfl⟩
  let j := Spec.map (CommRingCat.ofHom (IntermediateField.inclusion hML).toRingHom)
  have he : Spec.map (CommRingCat.ofHom (algebraMap M k)) =
      Spec.map (CommRingCat.ofHom (algebraMap L k)) ≫ j := by
    unfold j
    rw [← Spec.map_comp]
    rfl
  refine ⟨L, hL, fun σ hσ => ⟨h₁ σ ?_, h₂ σ hσ⟩⟩
  rw [he, ← Category.assoc, hσ]

end Langlands.AlgebraicGeometry
