import Langlands.AbelianScheme.CurveHilbertSymmetricDescentStatement
import Langlands.AbelianScheme.CurveFiberPowerDistinctLocus

/-! # Proof that symmetric families descend to Hilbert schemes of points of a curve

`Langlands.AbelianScheme.curveHilbertSymmetricDescent` proves
`Langlands.AbelianScheme.CurveHilbertSymmetricDescentStatement`. The morphism `π : C^d ⟶ H` of
`AlgebraicGeometry.exists_iteratedAddition_hilbertPresheaf_curve` is finite, flat and surjective,
so its base change `π ▷ S : C^d ×_k S ⟶ H ×_k S` is an effective epimorphism of schemes. The value
`g` of the family at the universal point of `C^d ×_k S` coequalizes the two projections of
`(C^d ×_k S) ×_{H ×_k S} (C^d ×_k S)`. On the locus where the coordinates of the first factor
have pairwise different graph points, the two tuples differ locally by a permutation. This
locus is the flat pullback of `Langlands.AbelianScheme.fiberPowerDistinctLocus`, so it is
scheme-theoretically dense. Hence `g` descends along `π ▷ S`, and the descended morphism is
unique because `π ▷ S` is an epimorphism. -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory

namespace Langlands.AbelianScheme

namespace CurveHilbertSymmetricDescent

variable {k : Type u} [Field k] {C : Scheme.{u}} (c : C ⟶ Spec (.of k)) {d : ℕ}
  {S Z : Over (Spec (.of k))}
  (G : ∀ (T : Over (Spec (.of k))) (x : Fin d → (T.left ⟶ C)), (∀ i, x i ≫ c = T.hom) →
    (T ⟶ S) → (T ⟶ Z))

/-- Equality of tuples and equality of parameter points give equality of the values of `G`. -/
lemma G_congr {T : Over (Spec (.of k))} {x x' : Fin d → (T.left ⟶ C)}
    (hx : ∀ i, x i ≫ c = T.hom) (hx' : ∀ i, x' i ≫ c = T.hom) {s s' : T ⟶ S} (h : x = x')
    (hs : s = s') : G T x hx s = G T x' hx' s' := by
  subst h hs
  rfl

variable
  (hnat : ∀ (T T' : Over (Spec (.of k))) (f : T' ⟶ T) (x : Fin d → (T.left ⟶ C))
    (hx : ∀ i, x i ≫ c = T.hom) (s : T ⟶ S),
    f ≫ G T x hx s =
      G T' (fun i ↦ f.left ≫ x i) (fun i ↦ by rw [Category.assoc, hx i, Over.w f]) (f ≫ s))
  (hsym : ∀ (T : Over (Spec (.of k))) (x : Fin d → (T.left ⟶ C)) (hx : ∀ i, x i ≫ c = T.hom)
    (s : T ⟶ S) (σ : Equiv.Perm (Fin d)), G T (x ∘ σ) (fun i ↦ hx (σ i)) s = G T x hx s)

include hnat hsym in
/-- On an open subscheme `W` of `T` on which `y` is a permutation of `x`, the morphisms
`G T x s` and `G T y s` agree. -/
lemma G_eq_on_open {T : Over (Spec (.of k))} (x y : Fin d → (T.left ⟶ C))
    (hx : ∀ i, x i ≫ c = T.hom) (hy : ∀ i, y i ≫ c = T.hom) (s : T ⟶ S) (W : T.left.Opens)
    (σ : Equiv.Perm (Fin d)) (hW : ∀ j, W.ι ≫ y j = W.ι ≫ x (σ j)) :
    W.ι ≫ (G T x hx s).left = W.ι ≫ (G T y hy s).left := by
  let Wo : Over (Spec (.of k)) := Over.mk (W.ι ≫ T.hom)
  let ι : Wo ⟶ T := Over.homMk W.ι rfl
  have h₁ := congrArg Over.Hom.left (hnat T Wo ι x hx s)
  have h₂ := congrArg Over.Hom.left (hnat T Wo ι y hy s)
  change (ι ≫ G T x hx s).left = (ι ≫ G T y hy s).left
  rw [h₁, h₂, G_congr c G (x := fun i ↦ ι.left ≫ y i) (x' := (fun i ↦ ι.left ≫ x i) ∘ σ)
    (fun i ↦ by rw [Category.assoc, hy i, Over.w ι])
    (fun i ↦ by rw [Function.comp_apply, Category.assoc, hx (σ i), Over.w ι])
    (funext fun j ↦ hW j) rfl]
  exact congrArg Over.Hom.left (hsym _ _ _ _ σ).symm

include hnat hsym in
/-- If the graph ideals of `x` and `y` have the same product and the graph points of the `xᵢ` are
pairwise different on a scheme-theoretically dense open subscheme `V` of `T`, then
`G T x s = G T y s`. -/
lemma G_eq_of_prod_eq [IsSeparated c] [IsSeparated Z.hom] {T : Over (Spec (.of k))}
    (x y : Fin d → (T.left ⟶ C)) (hx : ∀ i, x i ≫ c = T.hom) (hy : ∀ i, y i ≫ c = T.hom)
    (s : T ⟶ S)
    (hJ : ∏ i, (graphSection c (x i) (hx i)).ker = ∏ i, (graphSection c (y i) (hy i)).ker)
    (V : T.left.Opens) [IsSchemeTheoreticallyDominant V.ι]
    (hV : ∀ t ∈ V, ∀ i i', i ≠ i' →
      graphSection c (x i) (hx i) t ≠ graphSection c (x i') (hx i') t) :
    G T x hx s = G T y hy s := by
  apply Over.OverMorphism.ext
  refine ext_of_isSchemeTheoreticallyDominant Z.hom (by rw [Over.w, Over.w]) V.ι ?_
  refine Scheme.hom_ext_of_forall _ _ fun v ↦ ?_
  obtain ⟨σ, W, hW, hWeq⟩ := exists_perm_open_eq hx hy hJ v.1 (hV v.1 v.2)
  refine ⟨V.ι ⁻¹ᵁ W, hW, ?_⟩
  rw [← Category.assoc, ← Category.assoc, ← morphismRestrict_ι, Category.assoc, Category.assoc,
    G_eq_on_open c G hnat hsym x y hx hy s W σ hWeq]

include hnat hsym in
/-- Let `π : C^d ⟶ H` send each `T`-point `p` of `C^d` to the divisor with ideal sheaf
`AlgebraicGeometry.fiberPowerGraphSum c p`. If two `T`-points `p, q` of `C^d` have the same image
in `H` and `p` is flat, then `G` takes the same value on their coordinates. -/
lemma G_eq_of_comp_eq [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c] [IsSeparated c]
    [IsSeparated Z.hom] {H : Over (Spec (.of k))} (e : (hilbertPresheaf c d).RepresentableBy H)
    (π : fiberPower c d ⟶ H)
    (hπ : ∀ (T : Over (Spec (.of k))) (p : T ⟶ fiberPower c d),
      (e.homEquiv (p ≫ π)).1 = fiberPowerGraphSum c p)
    {T : Over (Spec (.of k))} (p q : T ⟶ fiberPower c d) [Flat p.left] (hpq : p ≫ π = q ≫ π)
    (s : T ⟶ S) :
    G T (fun i ↦ p.left ≫ fiberPowerProj c d i) (fun i ↦ by simp [Over.w p]) s =
      G T (fun i ↦ q.left ≫ fiberPowerProj c d i) (fun i ↦ by simp [Over.w q]) s := by
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  let V := p.left ⁻¹ᵁ fiberPowerDistinctLocus c d
  have : IsSchemeTheoreticallyDominant V.ι :=
    .of_isPullback (isPullback_morphismRestrict p.left (fiberPowerDistinctLocus c d))
  refine G_eq_of_prod_eq c G hnat hsym _ _ _ _ s ?_ V ?_
  · have h₁ := hπ T p
    rw [hpq, hπ T q, fiberPowerGraphSum_eq_prod, fiberPowerGraphSum_eq_prod] at h₁
    exact h₁.symm
  · intro t ht i i' hii'
    exact graphSection_ne_of_comp p (fiberPowerProj_comp c d) ht i i' hii'

end CurveHilbertSymmetricDescent

/-- The ideal sheaf of the graph of a `T`-point depends only on the point. -/
lemma ker_graphSection_congr {X S : Scheme.{u}} {f : X ⟶ S} {T : Over S} {x x' : T.left ⟶ X}
    (hx : x ≫ f = T.hom) (hx' : x' ≫ f = T.hom) (h : x = x') :
    (graphSection f x hx).ker = (graphSection f x' hx').ker := by
  subst h
  rfl

open CurveHilbertSymmetricDescent in
/-- **Symmetric families descend to `Hilb^d`.** For a smooth proper geometrically connected curve
`C` over a field `k`, a `k`-scheme `H` representing `Hilb^d_{C/k}` and `k`-schemes `S`, `Z` with
`Z` separated, a natural symmetric family `G` of morphisms `(x, s) ↦ G T x s` descends to a
unique morphism `H ×_k S ⟶ Z`. -/
theorem curveHilbertSymmetricDescent : CurveHilbertSymmetricDescentStatement.{u} := by
  intro k _ C c _ _ _ d H e S Z _ G hnat hsym
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : GeometricallyIntegral c := .of_smooth_of_geometricallyConnected c
  obtain ⟨π, hfin, hflat, -, hsurj, -, hπ⟩ := exists_iteratedAddition_hilbertPresheaf_curve c d H e
  -- `π ▷ S : C^d ×_k S ⟶ H ×_k S` is a base change of `π`, hence an fpqc covering.
  have hsq : IsPullback (π ▷ S).left (pullback.fst (fiberPower c d).hom S.hom)
      (pullback.fst H.hom S.hom) π.left := by
    refine .of_right (h₁₂ := pullback.snd H.hom S.hom) (h₂₂ := H.hom) ?_
      (Over.whiskerRight_left_fst π) (IsPullback.of_hasPullback H.hom S.hom).flip
    rw [Over.whiskerRight_left_snd, Over.w π]
    exact (IsPullback.of_hasPullback (fiberPower c d).hom S.hom).flip
  have : Flat (π ▷ S).left := MorphismProperty.of_isPullback (P := @Flat) hsq.flip hflat
  have : QuasiCompact (π ▷ S).left :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) hsq.flip inferInstance
  have : Surjective (π ▷ S).left :=
    MorphismProperty.of_isPullback (P := @Surjective) hsq.flip hsurj
  -- The value of `G` at the universal point of `C^d ×_k S`.
  let g : fiberPower c d ⊗ S ⟶ Z := G (fiberPower c d ⊗ S)
    (fun i ↦ (fst (fiberPower c d) S).left ≫ fiberPowerProj c d i)
    (fun i ↦ by rw [Category.assoc, fiberPowerProj_comp, Over.w]) (snd _ S)
  have hg : ∀ {W : Scheme.{u}} (a b : W ⟶ (fiberPower c d ⊗ S).left),
      a ≫ (π ▷ S).left = b ≫ (π ▷ S).left → a ≫ g.left = b ≫ g.left := by
    intro W a b hab
    let P : Over (Spec (.of k)) :=
      Over.mk (pullback.fst (π ▷ S).left (π ▷ S).left ≫ (fiberPower c d ⊗ S).hom)
    let q₁ : P ⟶ fiberPower c d ⊗ S := Over.homMk (pullback.fst _ _) rfl
    let q₂ : P ⟶ fiberPower c d ⊗ S := Over.homMk (pullback.snd (π ▷ S).left (π ▷ S).left) (by
      change pullback.snd _ _ ≫ _ = pullback.fst _ _ ≫ _
      rw [← Over.w (π ▷ S), pullback.condition_assoc])
    have hq : q₁ ≫ π ▷ S = q₂ ≫ π ▷ S := by
      apply Over.OverMorphism.ext
      exact pullback.condition
    have hfst : (q₁ ≫ fst _ S) ≫ π = (q₂ ≫ fst _ S) ≫ π := by
      rw [Category.assoc, Category.assoc, ← whiskerRight_fst, reassoc_of% hq]
    have hsnd : q₁ ≫ snd _ S = q₂ ≫ snd _ S := by
      rw [← whiskerRight_snd π S, reassoc_of% hq]
    have : Flat (q₁ ≫ fst (fiberPower c d) S).left := by
      change Flat (pullback.fst (π ▷ S).left (π ▷ S).left ≫
        pullback.fst (fiberPower c d).hom S.hom)
      have : Subsingleton (Spec (.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
      infer_instance
    have key : q₁ ≫ g = q₂ ≫ g := by
      simp only [g]
      rw [hnat, hnat]
      have e₁ : (fun i ↦ q₁.left ≫ (fst (fiberPower c d) S).left ≫ fiberPowerProj c d i) =
          fun i ↦ (q₁ ≫ fst _ S).left ≫ fiberPowerProj c d i := by
        funext i
        rw [Over.comp_left, Category.assoc]
      have e₂ : (fun i ↦ q₂.left ≫ (fst (fiberPower c d) S).left ≫ fiberPowerProj c d i) =
          fun i ↦ (q₂ ≫ fst _ S).left ≫ fiberPowerProj c d i := by
        funext i
        rw [Over.comp_left, Category.assoc]
      rw [G_congr c G _ (fun i ↦ by rw [Category.assoc, fiberPowerProj_comp, Over.w]) e₁ hsnd,
        G_congr c G _ (fun i ↦ by rw [Category.assoc, fiberPowerProj_comp, Over.w]) e₂ rfl]
      exact G_eq_of_comp_eq c G hnat hsym e π hπ _ _ hfst _
    have key' : pullback.fst (π ▷ S).left (π ▷ S).left ≫ g.left =
        pullback.snd (π ▷ S).left (π ▷ S).left ≫ g.left :=
      congrArg Over.Hom.left key
    calc a ≫ g.left = pullback.lift a b hab ≫ pullback.fst _ _ ≫ g.left := by
          rw [pullback.lift_fst_assoc]
      _ = pullback.lift a b hab ≫ pullback.snd _ _ ≫ g.left := by rw [key']
      _ = b ≫ g.left := by rw [pullback.lift_snd_assoc]
  -- Descend `g` along the effective epimorphism `π ▷ S`.
  have hΨl : (π ▷ S).left ≫ EffectiveEpi.desc (π ▷ S).left g.left hg = g.left :=
    EffectiveEpi.fac _ _ _
  let Ψ : H ⊗ S ⟶ Z := Over.homMk (EffectiveEpi.desc (π ▷ S).left g.left hg) (by
    rw [← cancel_epi (π ▷ S).left, reassoc_of% hΨl, Over.w g, Over.w (π ▷ S)])
  have hΨ : π ▷ S ≫ Ψ = g := by
    apply Over.OverMorphism.ext
    exact hΨl
  refine ⟨Ψ, fun T x hx s D hD ↦ ?_, fun Ψ' hΨ' ↦ ?_⟩
  · let p : T ⟶ fiberPower c d := fiberPowerTuple c d x hx
    have hp : ∀ i, p.left ≫ fiberPowerProj c d i = x i := fiberPowerTuple_proj c d x hx
    have hD' : e.homEquiv.symm D = p ≫ π := by
      rw [Equiv.symm_apply_eq]
      apply Subtype.ext
      rw [hπ, hD, fiberPowerGraphSum_eq_prod]
      exact Finset.prod_congr rfl fun i _ ↦ ker_graphSection_congr (hx i)
        (by rw [Category.assoc, fiberPowerProj_comp, Over.w p]) (hp i).symm
    rw [hD', ← lift_whiskerRight, Category.assoc, hΨ]
    simp only [g]
    rw [hnat]
    exact G_congr c G _ _
      (funext fun i ↦ by rw [← Category.assoc, ← Over.comp_left, lift_fst, hp]) (lift_snd _ _)
  · have h₁ : π ▷ S ≫ Ψ' = g := by
      have := hΨ' (fiberPower c d ⊗ S) (fun i ↦ (fst (fiberPower c d) S).left ≫ fiberPowerProj c d i)
        (fun i ↦ by rw [Category.assoc, fiberPowerProj_comp, Over.w]) (snd _ S)
        (e.homEquiv (fst _ S ≫ π)) (by
          rw [hπ, fiberPowerGraphSum_eq_prod]
          rfl)
      rwa [Equiv.symm_apply_apply, ← lift_whiskerRight, lift_fst_snd, Category.id_comp] at this
    apply Over.OverMorphism.ext
    rw [← cancel_epi (π ▷ S).left]
    exact (congrArg Over.Hom.left h₁).trans (congrArg Over.Hom.left hΨ).symm

end Langlands.AbelianScheme
