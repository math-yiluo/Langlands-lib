import Langlands.MathlibBase
import WeilConjectures.AlgebraicGeometry.Curve.RiemannRoch
import WeilConjectures.AlgebraicGeometry.Curve.RiemannRochCoherent
import WeilConjectures.AlgebraicGeometry.Curve.DivisorPullback
import WeilConjectures.AlgebraicGeometry.Modules.ProjectionFormula
import WeilConjectures.AlgebraicGeometry.Modules.FinitePushforward
import WeilConjectures.AlgebraicGeometry.Modules.HilbertPolynomial
import WeilConjectures.AlgebraicGeometry.Cohomology.Affine.AffineMorphism
import WeilConjectures.AlgebraicGeometry.Hilbert.Curve

/-!
# Degrees of pullbacks of invertible modules along finite morphisms of curves

Let `X` be a smooth proper curve over an arbitrary field `k` with `H⁰(X, 𝒪_X) = k`, and let the
degree of a module be `deg ℒ = χ(ℒ) - χ(𝒪_X)` (`AlgebraicGeometry.Scheme.Modules.degree`).

* `Scheme.Modules.eulerChar_tensorObj_eq_eulerChar_add_rank_mul_degree` shows that for a finite locally
  free `E` of rank `r` and an invertible `ℒ` on `X`, `χ(E ⊗ ℒ) = χ(E) + r deg ℒ` (Stacks Project,
  Lemma 33.44.7, Tag 0AYX, with `V = ℒ`).
* `Scheme.Modules.degree_pullback_eq_rank_mul_degree` gives `deg g^*ℒ = n deg ℒ` for an affine
  morphism `g : Y ⟶ X` over `k` with `g_* 𝒪_Y` finite locally free of rank `n`.
* `Scheme.Hom.flat_of_apply_genericPoint_eq_genericPoint` gives flatness for a morphism of integral
  schemes to a smooth curve that maps the generic point to the generic point.
* `Scheme.Hom.finrank_eq_finrank_functionField_of_apply_genericPoint`,
  `Scheme.Hom.isFiniteLocallyFreeOfDegree_finrank_functionField` and
  `Scheme.Modules.isFiniteLocallyFreeOfRank_pushforward_unit_finrank_functionField` show that
  such a finite morphism is finite locally free of constant degree `[k(Y) : k(X)]`.
* `Scheme.Modules.degree_pullback_eq_finrank_functionField_mul_degree` gives
  `deg f^*ℒ = [k(Y) : k(X)] deg ℒ` when `f : Y ⟶ X` is such a finite morphism over `k`
  (Stacks Project, Lemma 33.44.11, Tag 0AYZ).
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

open scoped AlgebraicGeometry.Scheme.Modules

namespace Langlands.AlgebraicGeometry

section Twist

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
  [Scheme.GlobalSectionsBijective k X]

variable (k) in
/-- **Twisting a vector bundle by a line bundle** (Stacks Project, Lemma 33.44.7, Tag 0AYX, with
`V = ℒ`). On a smooth proper curve `X` over `k` with `H⁰(X, 𝒪_X) = k`, a finite locally free `E`
of rank `r` and an invertible `ℒ` satisfy `χ(E ⊗ ℒ) = χ(E) + r deg ℒ`.

The proof inducts on `r`. A nonzero `E` has a line subbundle `L` with locally free quotient `Q`
of rank `r - 1` (`AlgebraicGeometry.Scheme.Modules.exists_shortExact_of_stalkLinearMap_ne_zero`).
Tensoring with `ℒ` is exact, `χ` is additive and `deg (L ⊗ ℒ) = deg L + deg ℒ`. -/
theorem Scheme.Modules.eulerChar_tensorObj_eq_eulerChar_add_rank_mul_degree (r : ℕ)
    (E ℒ : X.Modules) [E.IsFiniteLocallyFreeOfRank r] [ℒ.IsInvertible] :
    (E ⊗ ℒ).eulerChar k = E.eulerChar k + r * ℒ.degree k := by
  have := AlgebraicGeometry.Scheme.Modules.isIntegral_of_globalSectionsBijective k X
  have := AlgebraicGeometry.Scheme.Modules.isEquivalence_tensorRight ℒ
  induction r generalizing E with
  | zero =>
    have h0 := AlgebraicGeometry.Scheme.Modules.isZero_of_isFiniteLocallyFreeOfRank_zero E
    have h1 : IsZero (E ⊗ ℒ) := (tensorRight ℒ).map_isZero h0
    rw [AlgebraicGeometry.Scheme.Modules.eulerChar_eq_zero_of_isZero k h0,
      AlgebraicGeometry.Scheme.Modules.eulerChar_eq_zero_of_isZero k h1]
    simp
  | succ r ih =>
    have := SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree E (r + 1)
    have := SheafOfModules.IsFiniteLocallyFree.isLocallyFree E
    have := SheafOfModules.IsFiniteLocallyFree.isFinitePresentation E
    have := SheafOfModules.instIsQuasicoherentOfIsLocallyFree E
    have hE0 : ¬ IsZero E := by
      intro h
      have h1 : E.rank = r + 1 :=
        AlgebraicGeometry.Scheme.Modules.rank_eq_of_isFiniteLocallyFreeOfRank E
      have hs := (AlgebraicGeometry.Scheme.Modules.isZero_iff_forall_subsingleton E).1 h
      have : Subsingleton (E.presheaf.stalk (genericPoint X)) := ⟨fun a b ↦ by
        obtain ⟨U, hU, s, rfl⟩ := E.presheaf.exists_germ_eq a
        obtain ⟨V, hV, t, rfl⟩ := E.presheaf.exists_germ_eq b
        rw [Subsingleton.elim s 0, Subsingleton.elim t 0, map_zero, map_zero]⟩
      rw [AlgebraicGeometry.Scheme.Modules.rank, Module.finrank_zero_of_subsingleton] at h1
      omega
    obtain ⟨ℳ, _, φ, hφ⟩ := AlgebraicGeometry.Scheme.Modules.exists_hom_ne_zero k E hE0
    have hφη : φ.stalkLinearMap (genericPoint X) ≠ 0 := fun h ↦
      hφ (AlgebraicGeometry.Scheme.Modules.eq_zero_of_stalkLinearMap_genericPoint_eq_zero
        (fun _ _ hs ↦ AlgebraicGeometry.Scheme.Modules.eq_zero_of_isTorsionSection hs) φ h)
    obtain ⟨L, Q, f, g, w, hS, hL, hQ⟩ :=
      AlgebraicGeometry.Scheme.Modules.exists_shortExact_of_stalkLinearMap_ne_zero k (r := r)
        E ℳ φ hφη
    have : SheafOfModules.IsInvertible.{u, u, u} L :=
      (SheafOfModules.isInvertible_iff_isFiniteLocallyFreeOfRank_one L).2 hL
    have : L.IsInvertible := AlgebraicGeometry.Scheme.Modules.IsInvertible.of_sheafOfModules L
    have := SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree L 1
    have := SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree Q r
    have := SheafOfModules.IsFiniteLocallyFree.isLocallyFree L
    have := SheafOfModules.IsFiniteLocallyFree.isFinitePresentation L
    have := SheafOfModules.instIsQuasicoherentOfIsLocallyFree L
    have := SheafOfModules.IsFiniteLocallyFree.isLocallyFree Q
    have := SheafOfModules.IsFiniteLocallyFree.isFinitePresentation Q
    have := SheafOfModules.instIsQuasicoherentOfIsLocallyFree Q
    have hS' : (ShortComplex.mk (f ▷ ℒ) (g ▷ ℒ)
        (by rw [← comp_whiskerRight, w]; exact (tensorRight ℒ).map_zero L Q)).ShortExact :=
      hS.map_of_exact (tensorRight ℒ)
    have := AlgebraicGeometry.Scheme.Modules.isQuasicoherent_tensorObj L ℒ
    have := AlgebraicGeometry.Scheme.Modules.isFinitePresentation_tensorObj L ℒ
    have := AlgebraicGeometry.Scheme.Modules.isQuasicoherent_tensorObj E ℒ
    have := AlgebraicGeometry.Scheme.Modules.isFinitePresentation_tensorObj E ℒ
    have := AlgebraicGeometry.Scheme.Modules.isQuasicoherent_tensorObj Q ℒ
    have := AlgebraicGeometry.Scheme.Modules.isFinitePresentation_tensorObj Q ℒ
    have hχ := AlgebraicGeometry.Scheme.Modules.eulerChar_eq_add_of_shortExact_of_isCoherent k hS
    have hχ' :=
      AlgebraicGeometry.Scheme.Modules.eulerChar_eq_add_of_shortExact_of_isCoherent k hS'
    have hL' : (L ⊗ ℒ).eulerChar k = L.eulerChar k + ℒ.degree k := by
      have h := AlgebraicGeometry.Scheme.Modules.degree_tensorObj (k := k) L ℒ
      unfold AlgebraicGeometry.Scheme.Modules.degree at h ⊢
      linarith
    rw [hχ', hχ, hL', ih Q]
    push_cast
    ring

variable (k) in
/-- **Degree of a pullback along an affine morphism with locally free pushforward.** Let `X` be a
smooth proper curve over `k` with `H⁰(X, 𝒪_X) = k`, `g : Y ⟶ X` an affine morphism of
`k`-schemes such that `g_* 𝒪_Y` is finite locally free of rank `n`, and `ℒ` invertible on `X`.
Then `deg g^*ℒ = n deg ℒ`, where the degree on `Y` is `χ(Y, g^*ℒ) - χ(Y, 𝒪_Y)`. Pushing forward
along the affine `g` preserves `χ`. The projection formula gives `g_* g^*ℒ ≅ g_* 𝒪_Y ⊗ ℒ`, and
`χ(g_* 𝒪_Y ⊗ ℒ) = χ(g_* 𝒪_Y) + n deg ℒ`. This is the proof of Stacks Project, Lemma 33.44.11
(Tag 0AYZ). -/
theorem Scheme.Modules.degree_pullback_eq_rank_mul_degree {Y : Scheme.{u}}
    [Y.Over (Spec (.of k))] (g : Y ⟶ X) [g.IsOver (Spec (.of k))] [IsAffineHom g] (n : ℕ)
    [((Scheme.Modules.pushforward g).obj (𝟙_ Y.Modules)).IsFiniteLocallyFreeOfRank n]
    (ℒ : X.Modules) [ℒ.IsInvertible] :
    ((Scheme.Modules.pullback g).obj ℒ).degree k = n * ℒ.degree k := by
  obtain ⟨e⟩ := AlgebraicGeometry.Scheme.Modules.nonempty_pushforward_pullback_iso g ℒ
  have := AlgebraicGeometry.Scheme.Modules.IsInvertible.isQuasicoherent
    ((Scheme.Modules.pullback g).obj ℒ)
  have := SheafOfModules.isQuasicoherent_unit (R := Y.ringCatSheaf)
  have h₁ := AlgebraicGeometry.Scheme.Modules.eulerChar_pushforward_of_isAffineHom k g
    ((Scheme.Modules.pullback g).obj ℒ)
  have h₂ : ((Scheme.Modules.pushforward g).obj (𝟙_ Y.Modules)).eulerChar k =
      AlgebraicGeometry.Scheme.Modules.eulerChar (X := Y) k (SheafOfModules.unit Y.ringCatSheaf) :=
    AlgebraicGeometry.Scheme.Modules.eulerChar_pushforward_of_isAffineHom k g _
  have h₃ := eulerChar_tensorObj_eq_eulerChar_add_rank_mul_degree k n
    ((Scheme.Modules.pushforward g).obj (𝟙_ Y.Modules)) ℒ
  rw [AlgebraicGeometry.Scheme.Modules.eulerChar_congr k e] at h₁
  have h₄ : ((Scheme.Modules.pullback g).obj ℒ).degree k =
      ((Scheme.Modules.pullback g).obj ℒ).eulerChar k -
        AlgebraicGeometry.Scheme.Modules.eulerChar (X := Y) k (SheafOfModules.unit Y.ringCatSheaf) := rfl
  rw [h₄]
  linarith

end Twist

section Flat

variable {k : Type u} [Field k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))] [IsIntegral X] [IsIntegral Y]

include k in
/-- **Dominant morphisms to a smooth curve are flat.** Let `X` be an integral scheme smooth of
relative dimension one over a field `k`, `Y` an integral scheme and `f : Y ⟶ X` a morphism
mapping the generic point of `Y` to the generic point of `X`. The local rings of `X` are valuation
rings (`AlgebraicGeometry.Scheme.valuationRing_stalk`), over which every torsion-free module is
flat. The stalk maps `𝒪_{X,f(y)} → 𝒪_{Y,y}` are injective maps into domains because following
them by `𝒪_{Y,y} → k(Y)` gives the injective composite `𝒪_{X,f(y)} → k(X) → k(Y)`. -/
theorem Scheme.Hom.flat_of_apply_genericPoint_eq_genericPoint (f : Y ⟶ X)
    (hgen : f (genericPoint Y) = genericPoint X) : Flat f := by
  refine Flat.of_stalkMap f fun y ↦ ?_
  have hval := AlgebraicGeometry.Scheme.valuationRing_stalk (X ↘ Spec (.of k)) (f y)
  have hinj : Function.Injective (f.stalkMap y) := by
    have h₁ := AlgebraicGeometry.Scheme.Hom.stalkSpecializes_stalkMap f (genericPoint Y) y
      ((genericPoint_spec Y).specializes (Set.mem_univ y))
    have hF : IsField (X.presheaf.stalk (f (genericPoint Y))) :=
      hgen ▸ Field.toIsField X.functionField
    have h₂ : Function.Injective (X.presheaf.stalkSpecializes
        (f.base.hom.map_specializes ((genericPoint_spec Y).specializes (Set.mem_univ y))) ≫
          f.stalkMap (genericPoint Y)) := by
      let := hF.toField
      exact (RingHom.injective (f.stalkMap (genericPoint Y)).hom).comp
        (AlgebraicGeometry.Scheme.injective_stalkSpecializes _)
    rw [h₁] at h₂
    exact fun a b hab ↦ h₂ (by rw [CommRingCat.comp_apply, CommRingCat.comp_apply, hab])
  algebraize [(f.stalkMap y).hom]
  change Module.Flat (X.presheaf.stalk (f y)) (Y.presheaf.stalk y)
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout]
  refine eq_bot_iff.mpr fun m ⟨⟨r, hr⟩, hrm⟩ ↦ ?_
  have hr0 : r ≠ 0 := nonZeroDivisors.ne_zero hr
  have : algebraMap (X.presheaf.stalk (f y)) (Y.presheaf.stalk y) r ≠ 0 := by
    exact fun h ↦ hr0 (hinj (h.trans (f.stalkMap y).hom.map_zero.symm))
  rw [Submonoid.smul_def, Algebra.smul_def] at hrm
  exact (mul_eq_zero.mp hrm).resolve_left this

omit [IsIntegral X] [IsIntegral Y] in
include k in
/-- A finite morphism to a scheme smooth of relative dimension one over a field is locally of
finite presentation, the target being locally noetherian. -/
theorem Scheme.Hom.locallyOfFinitePresentation_of_isFinite (f : Y ⟶ X) [IsFinite f] :
    LocallyOfFinitePresentation f := by
  have : Smooth (X ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 1 _
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  exact LocallyOfFinitePresentation.iff_locallyOfFiniteType.2 inferInstance

include k in
/-- **The rank of a finite dominant morphism to a smooth curve is the degree of the extension of
function fields.** For a finite `f : Y ⟶ X` of integral schemes, `X` smooth of relative dimension
one over `k`, mapping the generic point to the generic point, the rank `f.finrank x` of `f_* 𝒪_Y`
at every point `x` of `X` is `[k(Y) : k(X)]`. The rank of the finite flat, locally finitely
presented `f` is locally constant on the connected `X` and equals `[k(Y) : k(X)]` at the generic
point (`AlgebraicGeometry.Scheme.Hom.finrank_genericPoint_eq_finrank_functionField`). -/
theorem Scheme.Hom.finrank_eq_finrank_functionField_of_apply_genericPoint (f : Y ⟶ X)
    [IsFinite f] (hgen : f (genericPoint Y) = genericPoint X) (x : X) :
    letI := (f.functionFieldMap hgen).hom.toAlgebra
    f.finrank x = Module.finrank X.functionField Y.functionField := by
  have := flat_of_apply_genericPoint_eq_genericPoint (k := k) f hgen
  have := locallyOfFinitePresentation_of_isFinite (k := k) f
  rw [f.isLocallyConstant_finrank.apply_eq_of_preconnectedSpace x (genericPoint X)]
  exact f.finrank_genericPoint_eq_finrank_functionField

include k in
/-- In the setting of
`Scheme.Hom.finrank_eq_finrank_functionField_of_apply_genericPoint`, `f` is finite locally free
of degree `[k(Y) : k(X)]`. -/
theorem Scheme.Hom.isFiniteLocallyFreeOfDegree_finrank_functionField (f : Y ⟶ X)
    [IsFinite f] (hgen : f (genericPoint Y) = genericPoint X) :
    letI := (f.functionFieldMap hgen).hom.toAlgebra
    f.IsFiniteLocallyFreeOfDegree (Module.finrank X.functionField Y.functionField) := by
  have := flat_of_apply_genericPoint_eq_genericPoint (k := k) f hgen
  have := locallyOfFinitePresentation_of_isFinite (k := k) f
  refine { fiberDegree_eq := fun x ↦ ?_ }
  rw [← f.finrank_eq_fiberDegree x]
  exact finrank_eq_finrank_functionField_of_apply_genericPoint (k := k) f hgen x

include k in
/-- In the setting of
`Scheme.Hom.finrank_eq_finrank_functionField_of_apply_genericPoint`, `f_* 𝒪_Y` is a finite
locally free `𝒪_X`-module of rank `[k(Y) : k(X)]`. -/
theorem Scheme.Modules.isFiniteLocallyFreeOfRank_pushforward_unit_finrank_functionField
    (f : Y ⟶ X) [IsFinite f] (hgen : f (genericPoint Y) = genericPoint X) :
    letI := (f.functionFieldMap hgen).hom.toAlgebra
    ((Scheme.Modules.pushforward f).obj (𝟙_ Y.Modules)).IsFiniteLocallyFreeOfRank
      (Module.finrank X.functionField Y.functionField) := by
  let := (f.functionFieldMap hgen).hom.toAlgebra
  have := Scheme.Hom.isFiniteLocallyFreeOfDegree_finrank_functionField (k := k) f hgen
  exact AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFreeOfRank_pushforward_unit f _

end Flat

section Degree

variable {k : Type u} [Field k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
  [Scheme.GlobalSectionsBijective k X] [Y.Over (Spec (.of k))] [IsIntegral X] [IsIntegral Y]

variable (k) in
/-- **Degree of the pullback of an invertible module along a finite morphism of curves**
(Stacks Project, Lemma 33.44.11, Tag 0AYZ). Let `X` be a smooth proper curve over a field `k`
with `H⁰(X, 𝒪_X) = k`, `Y` an integral `k`-scheme and `f : Y ⟶ X` a finite morphism over `k`
mapping the generic point to the generic point. For every invertible `𝒪_X`-module `ℒ`,
`deg f^*ℒ = [k(Y) : k(X)] deg ℒ`, where `deg f^*ℒ = χ(Y, f^*ℒ) - χ(Y, 𝒪_Y)`. -/
theorem Scheme.Modules.degree_pullback_eq_finrank_functionField_mul_degree (f : Y ⟶ X)
    [f.IsOver (Spec (.of k))] [IsFinite f] (hgen : f (genericPoint Y) = genericPoint X)
    (ℒ : X.Modules) [ℒ.IsInvertible] :
    letI := (f.functionFieldMap hgen).hom.toAlgebra
    ((Scheme.Modules.pullback f).obj ℒ).degree k =
      Module.finrank X.functionField Y.functionField * ℒ.degree k := by
  let := (f.functionFieldMap hgen).hom.toAlgebra
  have := isFiniteLocallyFreeOfRank_pushforward_unit_finrank_functionField (k := k) f hgen
  exact degree_pullback_eq_rank_mul_degree k f _ ℒ

end Degree

end Langlands.AlgebraicGeometry
