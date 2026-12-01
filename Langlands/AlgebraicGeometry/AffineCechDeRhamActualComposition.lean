import Langlands.AlgebraicGeometry.AffineCechDeRhamGlobalComparison
import Langlands.AlgebraicGeometry.AffineCechDeRhamPullbackComposition
import Langlands.AlgebraicGeometry.AffineCechDeRhamReducedComposition

/-! # Corrected pullbacks composed with actual morphisms -/

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open Langlands.AlgebraicGeometry.Modules.CechResolution.AllSeq (inter)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

variable {R : Type u} [CommRing R] (I : Ideal R) (hI : I * I = ⊥)

private lemma appLE_eq_of_hom_eq' {A B : Scheme.{u}} {a b : A ⟶ B} (hab : a = b)
    (U : B.Opens) (V : A.Opens) (ha : V ≤ a ⁻¹ᵁ U) (hb : V ≤ b ⁻¹ᵁ U) :
    a.appLE U V ha = b.appLE U V hb := by
  subst b
  rfl

section ReductionMap

variable {X Y : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {g : Y ⟶ Spec (CommRingCat.of R)}

/-- The reduction of a morphism over the base. -/
def reductionMap (φ : X ⟶ Y) (hφ : φ ≫ g = f) : quotientReduction f I ⟶ quotientReduction g I :=
  pullback.map f (quotientBaseMap I) g (quotientBaseMap I) φ (𝟙 _) (𝟙 _)
    (by rw [hφ, Category.comp_id]) (by rw [Category.id_comp, Category.comp_id])

lemma reductionMap_snd (φ : X ⟶ Y) (hφ : φ ≫ g = f) :
    reductionMap I φ hφ ≫ pullback.snd g (quotientBaseMap I) = pullback.snd f (quotientBaseMap I) := by
  rw [reductionMap, pullback.lift_snd, Category.comp_id]

lemma reductionMap_fst (φ : X ⟶ Y) (hφ : φ ≫ g = f) :
    reductionMap I φ hφ ≫ quotientReductionMap g I = quotientReductionMap f I ≫ φ := by
  rw [reductionMap, pullback.lift_fst]

end ReductionMap

section Reduced

variable {X Y : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of R)} {g : Y ⟶ Spec (CommRingCat.of R)}
  {U : Scheme.AffineOpenCover.{u} X} {V : Scheme.AffineOpenCover.{u} Y}
  [Smooth f] [IsSeparated f] [Finite U.I₀] [Smooth g] [IsSeparated g] [Finite V.I₀]

/-- The corrected pullback along the reduction of an actual morphism is the
ordinary pullback along that morphism. -/
theorem reducedSchemePullbackH1_eq_schemePullbackH1 (φ : X ⟶ Y) (hφ : φ ≫ g = f)
    (β : U.I₀ → V.I₀) (hβ : ∀ i, coverOpens U i ≤ φ ⁻¹ᵁ coverOpens V (β i))
    (n : quotientReduction f I ⟶ quotientReduction g I)
    (hn : n ≫ pullback.snd g (quotientBaseMap I) = pullback.snd f (quotientBaseMap I))
    (hnφ : n ≫ quotientReductionMap g I = quotientReductionMap f I ≫ φ)
    (hβ' : ∀ i, quotientReductionMap f I ⁻¹ᵁ coverOpens U i ≤
      (n ≫ quotientReductionMap g I) ⁻¹ᵁ coverOpens V (β i)) :
    reducedSchemePullbackH1 I hI n hn β hβ' = schemePullbackH1 φ hφ β hβ :=
  reductionPullbackH1_eq_schemePullbackH1 I hI φ hφ β hβ (n ≫ quotientReductionMap g I) _
    hnφ.symm

/-- The corrected pullback only depends on the reduced morphism. -/
theorem reducedSchemePullbackH1_congr (n n' : quotientReduction f I ⟶ quotientReduction g I)
    (hn : n ≫ pullback.snd g (quotientBaseMap I) = pullback.snd f (quotientBaseMap I))
    (hn' : n' ≫ pullback.snd g (quotientBaseMap I) = pullback.snd f (quotientBaseMap I))
    (h : n = n') (β : U.I₀ → V.I₀)
    (hβ : ∀ i, quotientReductionMap f I ⁻¹ᵁ coverOpens U i ≤
      (n ≫ quotientReductionMap g I) ⁻¹ᵁ coverOpens V (β i))
    (hβ' : ∀ i, quotientReductionMap f I ⁻¹ᵁ coverOpens U i ≤
      (n' ≫ quotientReductionMap g I) ⁻¹ᵁ coverOpens V (β i)) :
    reducedSchemePullbackH1 I hI n hn β hβ = reducedSchemePullbackH1 I hI n' hn' β hβ' := by
  subst h
  rfl

end Reduced

section Actual

variable {X Y Z : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of R)} {g : Y ⟶ Spec (CommRingCat.of R)}
  {h : Z ⟶ Spec (CommRingCat.of R)}
  {U : Scheme.AffineOpenCover.{u} X} {V : Scheme.AffineOpenCover.{u} Y}
  {W : Scheme.AffineOpenCover.{u} Z}
  [Smooth f] [IsSeparated f] [Finite U.I₀] [Smooth g] [IsSeparated g] [Finite V.I₀]
  [Smooth h] [IsSeparated h] [Finite W.I₀]

omit [Smooth f] [IsSeparated f] [Finite U.I₀] [Smooth g] [IsSeparated g] [Finite V.I₀]
  [Smooth h] [IsSeparated h] [Finite W.I₀] in
private lemma actual_comp_le (a : X ⟶ Y) (α : U.I₀ → V.I₀)
    (hα : ∀ i, coverOpens U i ≤ a ⁻¹ᵁ coverOpens V (α i)) (b : Y ⟶ Z) (β : V.I₀ → W.I₀)
    (hβ : ∀ j, coverOpens V j ≤ b ⁻¹ᵁ coverOpens W (β j)) (i : U.I₀) :
    coverOpens U i ≤ (a ≫ b) ⁻¹ᵁ coverOpens W ((β ∘ α) i) :=
  (hα i).trans (a.preimage_mono (hβ (α i)))

/-- Ordinary degree-one pullbacks compose with the composite chart assignment. -/
theorem schemePullbackH1_comp (a : X ⟶ Y) (ha : a ≫ g = f) (α : U.I₀ → V.I₀)
    (hα : ∀ i, coverOpens U i ≤ a ⁻¹ᵁ coverOpens V (α i)) (b : Y ⟶ Z) (hb : b ≫ h = g)
    (β : V.I₀ → W.I₀) (hβ : ∀ j, coverOpens V j ≤ b ⁻¹ᵁ coverOpens W (β j)) :
    (schemePullbackH1 a ha α hα).comp (schemePullbackH1 b hb β hβ) =
      schemePullbackH1 (a ≫ b) (by rw [Category.assoc, hb, ha]) (β ∘ α)
        (actual_comp_le a α hα b β hβ) := by
  have hbot : (⊥ : Ideal R) * ⊥ = ⊥ := Ideal.bot_mul _
  let L := LocalPullbacks.ofMorphism (⊥ : Ideal R) a ha α hα
  let M := LocalPullbacks.ofMorphism (⊥ : Ideal R) b hb β hβ
  let N := LocalPullbacks.ofMorphism (⊥ : Ideal R) (a ≫ b) (by rw [Category.assoc, hb, ha])
    (β ∘ α) (actual_comp_le a α hα b β hβ)
  rw [← ofMorphism_pullbackH1_eq_schemePullbackH1 ⊥ hbot a ha α hα,
    ← ofMorphism_pullbackH1_eq_schemePullbackH1 ⊥ hbot b hb β hβ,
    ← ofMorphism_pullbackH1_eq_schemePullbackH1 ⊥ hbot (a ≫ b) _ (β ∘ α) _,
    ← L.pullbackH1_comp M hbot]
  apply (L.comp M).pullbackH1_eq_of_congruent hbot N
  intro p τ i j x
  let T := inter (coverOpens U) τ
  let T' := inter (coverOpens V) (α ∘ τ)
  let T'' := inter (coverOpens W) ((β ∘ α) ∘ τ)
  have e₁ : T ≤ a ⁻¹ᵁ T' := Langlands.Cohomology.Cech.inter_le_preimage a hα τ
  have e₂ : T' ≤ b ⁻¹ᵁ T'' := Langlands.Cohomology.Cech.inter_le_preimage b hβ (α ∘ τ)
  have e₃ : T ≤ (a ≫ b) ⁻¹ᵁ T'' :=
    Langlands.Cohomology.Cech.inter_le_preimage (a ≫ b) (actual_comp_le a α hα b β hβ) τ
  have hx : (L.comp M).sections τ i x = N.sections τ j x := by
    change (b.appLE T'' T' e₂ ≫ a.appLE T' T e₁).hom x = ((a ≫ b).appLE T'' T e₃).hom x
    rw [Scheme.Hom.appLE_comp_appLE]
  rw [hx, sub_self]
  exact Ideal.zero_mem _

omit [Smooth h] [IsSeparated h] [Finite W.I₀] in
/-- The ordinary pullback depends only on the morphism and the chart assignment. -/
theorem schemePullbackH1_congr (a a' : X ⟶ Y) (ha : a ≫ g = f) (ha' : a' ≫ g = f) (e : a = a')
    (α α' : U.I₀ → V.I₀) (eα : α = α') (hα : ∀ i, coverOpens U i ≤ a ⁻¹ᵁ coverOpens V (α i))
    (hα' : ∀ i, coverOpens U i ≤ a' ⁻¹ᵁ coverOpens V (α' i)) :
    schemePullbackH1 a ha α hα = schemePullbackH1 a' ha' α' hα' := by
  subst e eα
  rfl

end Actual

section Post

variable {X Y Z : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of R)} {g : Y ⟶ Spec (CommRingCat.of R)}
  {h : Z ⟶ Spec (CommRingCat.of R)}
  {U : Scheme.AffineOpenCover.{u} X} {V : Scheme.AffineOpenCover.{u} Y}
  {W : Scheme.AffineOpenCover.{u} Z}
  [Smooth f] [IsSeparated f] [Finite U.I₀] [Smooth g] [IsSeparated g] [Finite V.I₀]
  [Smooth h] [IsSeparated h] [Finite W.I₀]
  (m : quotientReduction f I ⟶ Y) (hm : m ≫ g = quotientReductionMap f I ≫ f)
  (β : U.I₀ → V.I₀)
  (hβ : ∀ i, quotientReductionMap f I ⁻¹ᵁ coverOpens U i ≤ m ⁻¹ᵁ coverOpens V (β i))
  (ψ : Y ⟶ Z) (hψ : ψ ≫ h = g) (δ : V.I₀ → W.I₀)
  (hδ : ∀ j, coverOpens V j ≤ ψ ⁻¹ᵁ coverOpens W (δ j))

omit [Smooth f] [IsSeparated f] [Finite U.I₀] [Smooth g] [IsSeparated g] [Finite V.I₀]
  [Smooth h] [IsSeparated h] [Finite W.I₀] in
include hβ hδ in
private lemma post_cover_le (i : U.I₀) :
    quotientReductionMap f I ⁻¹ᵁ coverOpens U i ≤ (m ≫ ψ) ⁻¹ᵁ coverOpens W ((δ ∘ β) i) :=
  fun _ hx => hδ (β i) (hβ i hx)

/-- The corrected pullback of a reduced morphism followed by an actual
morphism is the actual pullback followed by the corrected pullback. -/
theorem reductionPullbackH1_comp_actual :
    reductionPullbackH1 f I hI (m ≫ ψ) (by rw [Category.assoc, hψ, hm]) (δ ∘ β)
        (post_cover_le I m β hβ ψ δ hδ) =
      (reductionPullbackH1 f I hI m hm β hβ).comp (schemePullbackH1 ψ hψ δ hδ) := by
  let r := quotientReductionMap f I
  let L := localPullbacksOfReduction f I hI m hm β hβ
  let M := LocalPullbacks.ofMorphism I ψ hψ δ hδ
  let N := localPullbacksOfReduction f I hI (m ≫ ψ) (by rw [Category.assoc, hψ, hm]) (δ ∘ β)
    (post_cover_le I m β hβ ψ δ hδ)
  change N.pullbackH1 hI = (L.pullbackH1 hI).comp (schemePullbackH1 ψ hψ δ hδ)
  rw [← ofMorphism_pullbackH1_eq_schemePullbackH1 I hI ψ hψ δ hδ, ← L.pullbackH1_comp M hI]
  apply N.pullbackH1_eq_of_congruent hI
  intro p τ i j a
  let T := inter (coverOpens U) τ
  let T' := inter (coverOpens V) (β ∘ τ)
  let T'' := inter (coverOpens W) ((δ ∘ β) ∘ τ)
  let T₀ := r ⁻¹ᵁ T
  have e₁ : T₀ ≤ m ⁻¹ᵁ T' := by
    intro x hx
    exact (Langlands.Cohomology.Cech.mem_inter (β ∘ τ) _).2
      fun k => hβ (τ k) ((Langlands.Cohomology.Cech.mem_inter τ _).1 hx k)
  have e₂ : T' ≤ ψ ⁻¹ᵁ T'' := Langlands.Cohomology.Cech.inter_le_preimage ψ hδ (β ∘ τ)
  have e₃ : T₀ ≤ (m ≫ ψ) ⁻¹ᵁ T'' := fun x hx => e₂ (e₁ hx)
  rw [← (quotientReductionMap_appLE f I T (isAffineOpen_inter f U τ)).2,
    RingHom.mem_ker, map_sub, sub_eq_zero]
  refine (localPullbacksOfReduction_reduce_sections f I hI (m ≫ ψ) _ (δ ∘ β) _ τ i a e₃).trans ?_
  refine Eq.trans ?_ (localPullbacksOfReduction_reduce_sections f I hI m hm β hβ τ j
    (M.sections (β ∘ τ) j a) e₁).symm
  change ((m ≫ ψ).appLE T'' T₀ e₃).hom a = (ψ.appLE T'' T' e₂ ≫ m.appLE T' T₀ e₁).hom a
  rw [Scheme.Hom.appLE_comp_appLE]

end Post

section Pre

variable {X' X Y : Scheme.{u}}
  {f' : X' ⟶ Spec (CommRingCat.of R)} {f : X ⟶ Spec (CommRingCat.of R)}
  {g : Y ⟶ Spec (CommRingCat.of R)}
  {U' : Scheme.AffineOpenCover.{u} X'} {U : Scheme.AffineOpenCover.{u} X}
  {V : Scheme.AffineOpenCover.{u} Y}
  [Smooth f'] [IsSeparated f'] [Finite U'.I₀] [Smooth f] [IsSeparated f] [Finite U.I₀]
  [Smooth g] [IsSeparated g] [Finite V.I₀]
  (ψ : X' ⟶ X) (hψ : ψ ≫ f = f') (α : U'.I₀ → U.I₀)
  (hα : ∀ i, coverOpens U' i ≤ ψ ⁻¹ᵁ coverOpens U (α i))
  (n : quotientReduction f' I ⟶ quotientReduction f I)
  (hn : n ≫ quotientReductionMap f I = quotientReductionMap f' I ≫ ψ)
  (m : quotientReduction f I ⟶ Y) (hm : m ≫ g = quotientReductionMap f I ≫ f)
  (β : U.I₀ → V.I₀)
  (hβ : ∀ i, quotientReductionMap f I ⁻¹ᵁ coverOpens U i ≤ m ⁻¹ᵁ coverOpens V (β i))

omit [Smooth f'] [IsSeparated f'] [Finite U'.I₀] [Smooth f] [IsSeparated f] [Finite U.I₀]
  [Smooth g] [IsSeparated g] [Finite V.I₀] in
include hψ hn hm in
private lemma pre_over : (n ≫ m) ≫ g = quotientReductionMap f' I ≫ f' := by
  rw [Category.assoc, hm, ← Category.assoc, hn, Category.assoc, hψ]

omit [Smooth f'] [IsSeparated f'] [Finite U'.I₀] [Smooth f] [IsSeparated f] [Finite U.I₀]
  [Smooth g] [IsSeparated g] [Finite V.I₀] in
include hα hn hβ in
private lemma pre_cover_le (i : U'.I₀) :
    quotientReductionMap f' I ⁻¹ᵁ coverOpens U' i ≤ (n ≫ m) ⁻¹ᵁ coverOpens V ((β ∘ α) i) := by
  intro x hx
  have h₁ : quotientReductionMap f I (n x) ∈ coverOpens U (α i) := by
    change (n ≫ quotientReductionMap f I) x ∈ _
    rw [hn]
    exact hα i hx
  exact hβ (α i) h₁

/-- An actual morphism followed by a corrected pullback: the corrected
pullback of the composite reduced morphism. -/
theorem actual_comp_reductionPullbackH1 :
    reductionPullbackH1 f' I hI (n ≫ m) (pre_over I ψ hψ n hn m hm) (β ∘ α)
        (pre_cover_le I ψ α hα n hn m β hβ) =
      (schemePullbackH1 ψ hψ α hα).comp (reductionPullbackH1 f I hI m hm β hβ) := by
  let r := quotientReductionMap f I
  let r' := quotientReductionMap f' I
  let L := localPullbacksOfReduction f I hI m hm β hβ
  let M := LocalPullbacks.ofMorphism I ψ hψ α hα
  let N := localPullbacksOfReduction f' I hI (n ≫ m) (pre_over I ψ hψ n hn m hm) (β ∘ α)
    (pre_cover_le I ψ α hα n hn m β hβ)
  change N.pullbackH1 hI = (schemePullbackH1 ψ hψ α hα).comp (L.pullbackH1 hI)
  rw [← ofMorphism_pullbackH1_eq_schemePullbackH1 I hI ψ hψ α hα, ← M.pullbackH1_comp L hI]
  apply N.pullbackH1_eq_of_congruent hI
  intro p τ i j a
  let T := inter (coverOpens U') τ
  let T' := inter (coverOpens U) (α ∘ τ)
  let T'' := inter (coverOpens V) ((β ∘ α) ∘ τ)
  let T₀ := r' ⁻¹ᵁ T
  let T₀' := r ⁻¹ᵁ T'
  have e₁ : T ≤ ψ ⁻¹ᵁ T' := Langlands.Cohomology.Cech.inter_le_preimage ψ hα τ
  have e₂ : T₀' ≤ m ⁻¹ᵁ T'' := by
    intro x hx
    exact (Langlands.Cohomology.Cech.mem_inter ((β ∘ α) ∘ τ) _).2
      fun k => hβ (α (τ k)) ((Langlands.Cohomology.Cech.mem_inter (α ∘ τ) _).1 hx k)
  have e₃ : T₀ ≤ (n ≫ m) ⁻¹ᵁ T'' := by
    intro x hx
    exact (Langlands.Cohomology.Cech.mem_inter ((β ∘ α) ∘ τ) _).2
      fun k => pre_cover_le I ψ α hα n hn m β hβ (τ k)
        ((Langlands.Cohomology.Cech.mem_inter τ _).1 hx k)
  have e₄ : T₀ ≤ n ⁻¹ᵁ T₀' := by
    intro x hx
    change quotientReductionMap f I (n x) ∈ T'
    have hx' : (n ≫ quotientReductionMap f I) x = (quotientReductionMap f' I ≫ ψ) x := by rw [hn]
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at hx'
    rw [hx']
    exact e₁ hx
  have e₅ : T₀ ≤ (r' ≫ ψ) ⁻¹ᵁ T' := fun x hx => e₁ hx
  have e₆ : T₀ ≤ (n ≫ r) ⁻¹ᵁ T' := fun x hx => e₄ hx
  rw [← (quotientReductionMap_appLE f' I T (isAffineOpen_inter f' U' τ)).2,
    RingHom.mem_ker, map_sub, sub_eq_zero]
  refine (localPullbacksOfReduction_reduce_sections f' I hI (n ≫ m) _ (β ∘ α) _ τ i a e₃).trans ?_
  change ((n ≫ m).appLE T'' T₀ e₃).hom a =
    (ψ.appLE T' T e₁ ≫ r'.appLE T T₀ le_rfl).hom (L.sections (α ∘ τ) j a)
  rw [Scheme.Hom.appLE_comp_appLE, appLE_eq_of_hom_eq' hn.symm T' T₀ _ e₆,
    ← Scheme.Hom.appLE_comp_appLE n r T' T₀' T₀ le_rfl e₄]
  refine Eq.trans ?_ (congrArg (n.appLE T₀' T₀ e₄).hom
    (localPullbacksOfReduction_reduce_sections f I hI m hm β hβ (α ∘ τ) j a e₂)).symm
  change ((n ≫ m).appLE T'' T₀ e₃).hom a = (m.appLE T'' T₀' e₂ ≫ n.appLE T₀' T₀ e₄).hom a
  rw [Scheme.Hom.appLE_comp_appLE]

end Pre

end Langlands.AlgebraicGeometry.AffineCechDeRham
