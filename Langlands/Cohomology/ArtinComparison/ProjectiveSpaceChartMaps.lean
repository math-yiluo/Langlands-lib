import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceTwistFrames
import Langlands.AlgebraicGeometry.ProjectiveSpace.ChartPointCoordinates
import Langlands.AlgebraicGeometry.ProjectiveSpace.PointComparison

/-! # Morphisms into relative projective space through a standard chart -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite HomogeneousLocalization

namespace Langlands.Cohomology.ArtinComparison.TwistFrames

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] MvPolynomial.gradedAlgebra

variable {n : ℕ}

/-- The ring of the standard chart `D₊(X i)` of the integral model: the degree-zero part of
`ℤ[X₀, …, Xₙ][1/X i]`. -/
abbrev ChartRing (n : ℕ) (i : Fin (n + 1)) : Type :=
  Away (𝒜 n) (MvPolynomial.X i)

/-- The unique ring map from `ℤ`, read on `ULift ℤ`. -/
abbrev intCast (B : Type) [CommRing B] : ULift.{0} ℤ →+* B :=
  (Int.castRingHom B).comp ULift.ringEquiv.toRingHom

theorem ringHom_ulift_int_ext {B : Type} [CommRing B] (g h : ULift.{0} ℤ →+* B) : g = h := by
  ext r
  obtain ⟨m⟩ := r
  have := RingHom.congr_fun (RingHom.ext_int (g.comp ULift.ringEquiv.symm.toRingHom)
    (h.comp ULift.ringEquiv.symm.toRingHom)) m
  exact this

/-- A ring map between `ULift ℤ`-algebras is a `ULift ℤ`-algebra map. -/
def toUliftIntAlgHom {A B : Type} [CommRing A] [CommRing B] [Algebra (ULift.{0} ℤ) A]
    [Algebra (ULift.{0} ℤ) B] (f : A →+* B) : A →ₐ[ULift.{0} ℤ] B :=
  { f with
    commutes' := fun r ↦ RingHom.congr_fun
      (ringHom_ulift_int_ext (f.comp (algebraMap (ULift.{0} ℤ) A)) (algebraMap _ B)) r }

section Eval

variable {B : Type} [CommRing B]

/-- Evaluation of the chart ring of `D₊(X i)` at a vector `w` whose `i`-th entry is a unit:
`a / X i ^ k ↦ a(w) / w i ^ k`. -/
def chartEval (i : Fin (n + 1)) (w : Fin (n + 1) → B) (hw : IsUnit (w i)) :
    ChartRing n i →+* B :=
  (Localization.awayLift (MvPolynomial.eval₂Hom (intCast B) w) (MvPolynomial.X i)
    (by simpa using hw)).comp
    (algebraMap (ChartRing n i)
      (Localization.Away (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) (ULift.{0} ℤ))))

theorem chartEval_mk_mul (i : Fin (n + 1)) (w : Fin (n + 1) → B) (hw : IsUnit (w i)) (k : ℕ)
    (a : MvPolynomial (Fin (n + 1)) (ULift.{0} ℤ)) (ha : a ∈ 𝒜 n (k • 1)) :
    chartEval i w hw (Away.mk (𝒜 n) (X_mem_one n i) k a ha) * w i ^ k =
      MvPolynomial.eval₂Hom (intCast B) w a := by
  set θ := Localization.awayLift (MvPolynomial.eval₂Hom (intCast B) w) (MvPolynomial.X i)
    (by simpa using hw)
  have key : (Away.mk (𝒜 n) (X_mem_one n i) k a ha).val *
      algebraMap (MvPolynomial (Fin (n + 1)) (ULift.{0} ℤ)) _ (MvPolynomial.X i ^ k) =
      algebraMap (MvPolynomial (Fin (n + 1)) (ULift.{0} ℤ)) _ a := by
    rw [Away.val_mk, ← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
      Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp [mul_comm]⟩
  have h2 := congrArg θ key
  rw [map_mul, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq, map_pow] at h2
  simpa [chartEval, HomogeneousLocalization.algebraMap_apply] using h2

theorem chartEval_ratio (i : Fin (n + 1)) (w : Fin (n + 1) → B) (hw : IsUnit (w i))
    (l : Fin (n + 1)) :
    chartEval i w hw (ProjSpace.ratio (ULift.{0} ℤ) n i l) * w i = w l := by
  have h := chartEval_mk_mul i w hw 1 (MvPolynomial.X l) (by simpa using X_mem_one n l)
  rw [pow_one, MvPolynomial.eval₂Hom_X'] at h
  exact h

theorem chartEval_comp {B' : Type} [CommRing B'] (f : B →+* B') (i : Fin (n + 1))
    (w : Fin (n + 1) → B) (hw : IsUnit (w i)) :
    f.comp (chartEval i w hw) = chartEval i (f ∘ w) (hw.map f) := by
  ext x
  obtain ⟨k, a, ha, rfl⟩ := Away.mk_surjective (𝒜 n) (X_mem_one n i) x
  apply ((hw.map f).pow k).mul_left_injective
  change f (chartEval i w hw _) * f (w i) ^ k = chartEval i (f ∘ w) (hw.map f) _ * (f ∘ w) i ^ k
  rw [chartEval_mk_mul, ← map_pow, ← map_mul, chartEval_mk_mul, ← RingHom.comp_apply,
    MvPolynomial.comp_eval₂Hom, ringHom_ulift_int_ext (f.comp (intCast B)) (intCast B')]
  rfl

theorem isUnit_ratio_self (i : Fin (n + 1)) (ψ : ChartRing n i →+* B) :
    IsUnit (ψ (ProjSpace.ratio (ULift.{0} ℤ) n i i)) := by
  rw [ProjSpace.ratio_self, map_one]
  exact isUnit_one

/-- A ring map out of the chart ring is the chart evaluation at its values on the ratios
`X l / X i`. -/
theorem eq_chartEval (i : Fin (n + 1)) (ψ : ChartRing n i →+* B) :
    ψ = chartEval i (fun l ↦ ψ (ProjSpace.ratio (ULift.{0} ℤ) n i l)) (isUnit_ratio_self i ψ) := by
  let _ : Algebra (ULift.{0} ℤ) B := (intCast B).toAlgebra
  let _ := ProjSpace.algebraAway (ULift.{0} ℤ) n i
  have h := AlgHom.ext_of_adjoin_eq_top (ProjSpace.adjoin_range_ratio (ULift.{0} ℤ) n i)
    (φ₁ := toUliftIntAlgHom ψ)
    (φ₂ := toUliftIntAlgHom (chartEval i _ (isUnit_ratio_self i ψ))) (by
      rintro _ ⟨l, rfl⟩
      have h := chartEval_ratio i (fun l ↦ ψ (ProjSpace.ratio (ULift.{0} ℤ) n i l))
        (isUnit_ratio_self i ψ) l
      simp only [ProjSpace.ratio_self, map_one, mul_one] at h
      exact h.symm)
  exact RingHom.ext fun x ↦ AlgHom.congr_fun h x

end Eval

section ChartMap

variable {S T T' : Scheme.{0}}

theorem appLE_congr {X Y : Scheme.{0}} {f g : X ⟶ Y} (e : f = g) (U : Y.Opens) (V : X.Opens)
    (h : V ≤ f ⁻¹ᵁ U) : f.appLE U V h = g.appLE U V (e ▸ h) := by
  subst e
  rfl

theorem appLE_top_top {X Y : Scheme.{0}} (f : X ⟶ Y) (h : (⊤ : X.Opens) ≤ f ⁻¹ᵁ ⊤) :
    f.appLE ⊤ ⊤ h = f.appTop := by
  simp [Scheme.Hom.appLE]

theorem awayι_preimage_chartOpen (i : Fin (n + 1)) :
    Proj.awayι (𝒜 n) (MvPolynomial.X i) (X_mem_one n i) one_pos ⁻¹ᵁ
      Proj.basicOpen (𝒜 n) (MvPolynomial.X i) = ⊤ := by
  rw [← Proj.opensRange_awayι (𝒜 n) (MvPolynomial.X i) (X_mem_one n i) one_pos,
    Scheme.Hom.preimage_opensRange]

/-- The morphism `T ⟶ ℙⁿ_S` with first component `a : T ⟶ S` whose second component lands in
`D₊(X i)` through the ring map `ψ` from the chart ring to the global functions of `T`. -/
def chartMap (i : Fin (n + 1)) (a : T ⟶ S) (ψ : ChartRing n i →+* Γ(T, ⊤)) :
    T ⟶ projectiveSpaceOver n S :=
  pullback.lift a (T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ψ) ≫
    Proj.awayι (𝒜 n) (MvPolynomial.X i) (X_mem_one n i) one_pos) (terminal.hom_ext _ _)

@[reassoc (attr := simp)]
theorem chartMap_fst (i : Fin (n + 1)) (a : T ⟶ S) (ψ : ChartRing n i →+* Γ(T, ⊤)) :
    chartMap i a ψ ≫ pullback.fst _ _ = a :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem chartMap_snd (i : Fin (n + 1)) (a : T ⟶ S) (ψ : ChartRing n i →+* Γ(T, ⊤)) :
    chartMap i a ψ ≫ projectiveSpaceOver.toIntegralAtUniverse n S =
      T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ψ) ≫
        Proj.awayι (𝒜 n) (MvPolynomial.X i) (X_mem_one n i) one_pos :=
  pullback.lift_snd _ _ _

theorem comp_chartMap (i : Fin (n + 1)) (g : T' ⟶ T) (a : T ⟶ S)
    (ψ : ChartRing n i →+* Γ(T, ⊤)) :
    g ≫ chartMap i a ψ = chartMap i (g ≫ a) (g.appTop.hom.comp ψ) := by
  apply pullback.hom_ext
  · simp
  · rw [Category.assoc, chartMap_snd, chartMap_snd, Scheme.toSpecΓ_naturality_assoc,
      ← Spec.map_comp_assoc]
    rfl

theorem chartMap_preimage (i : Fin (n + 1)) (a : T ⟶ S) (ψ : ChartRing n i →+* Γ(T, ⊤)) :
    chartMap i a ψ ⁻¹ᵁ (projectiveSpaceOver.toIntegralAtUniverse n S ⁻¹ᵁ chartOpen n i) = ⊤ := by
  rw [← Scheme.Hom.comp_preimage, chartMap_snd]
  change T.toSpecΓ ⁻¹ᵁ (Spec.map (CommRingCat.ofHom ψ) ⁻¹ᵁ (Proj.awayι (𝒜 n) (MvPolynomial.X i)
    (X_mem_one n i) one_pos ⁻¹ᵁ Proj.basicOpen (𝒜 n) (MvPolynomial.X i))) = ⊤
  rw [awayι_preimage_chartOpen]
  rfl

/-- The value of a chart function at a chart map is the image of the chart ring element. -/
theorem chartMap_appLE (i : Fin (n + 1)) (a : T ⟶ S) (ψ : ChartRing n i →+* Γ(T, ⊤))
    (r : ChartRing n i)
    (h : ⊤ ≤ chartMap i a ψ ⁻¹ᵁ
      (projectiveSpaceOver.toIntegralAtUniverse n S ⁻¹ᵁ chartOpen n i)) :
    (chartMap i a ψ).appLE _ ⊤ h
        ((projectiveSpaceOver.toIntegralAtUniverse n S).app (chartOpen n i)
          (Proj.awayToSection (𝒜 n) (MvPolynomial.X i) r)) = ψ r := by
  have e := chartMap_snd i a ψ
  have hι : ⊤ ≤ (Spec.map (CommRingCat.ofHom ψ) ≫
      Proj.awayι (𝒜 n) (MvPolynomial.X i) (X_mem_one n i) one_pos) ⁻¹ᵁ
        Proj.basicOpen (𝒜 n) (MvPolynomial.X i) := by
    rw [Scheme.Hom.comp_preimage, awayι_preimage_chartOpen]
    rfl
  have hv := Langlands.AlgebraicGeometry.ProjectiveSpace.appLE_awayToSection_specMap (𝒜 n)
    (X_mem_one n i) one_pos (CommRingCat.ofHom ψ) hι r
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appLE, appLE_congr e,
    ← Scheme.Hom.appLE_comp_appLE _ _ _ ⊤ ⊤ hι le_rfl, CommRingCat.comp_apply, appLE_top_top,
    Scheme.toSpecΓ_appTop]
  exact hv

/-- A point with homogeneous coordinates `w` is the same whether read in the chart of `X i` or of
`X j`, as long as both coordinates are units. -/
theorem chartMap_chartEval_eq (a : T ⟶ S) (w : Fin (n + 1) → Γ(T, ⊤)) (i j : Fin (n + 1))
    (hi : IsUnit (w i)) (hj : IsUnit (w j)) :
    chartMap i a (chartEval i w hi) = chartMap j a (chartEval j w hj) := by
  let _ : Algebra (ULift.{0} ℤ) Γ(T, ⊤) := (intCast _).toAlgebra
  let _ := ProjSpace.algebraAway (ULift.{0} ℤ) n i
  let _ := ProjSpace.algebraAway (ULift.{0} ℤ) n j
  have he := ProjSpace.specMap_comp_awayInclusion_eq_of_forall_apply_ratio_mul_eq (ULift.{0} ℤ) n
    Γ(T, ⊤) w i j hi hj (toUliftIntAlgHom (chartEval i w hi)) (toUliftIntAlgHom (chartEval j w hj))
    (chartEval_ratio i w hi) (chartEval_ratio j w hj)
  apply pullback.hom_ext
  · simp
  · rw [chartMap_snd, chartMap_snd]
    exact congrArg (T.toSpecΓ ≫ ·) he

/-- A morphism into `ℙⁿ_S` landing in the chart of `X i` is a chart map. -/
theorem exists_eq_chartMap (i : Fin (n + 1)) (p : T ⟶ projectiveSpaceOver n S)
    (hp : ⊤ ≤ p ⁻¹ᵁ (projectiveSpaceOver.toIntegralAtUniverse n S ⁻¹ᵁ chartOpen n i)) :
    ∃ ψ : ChartRing n i →+* Γ(T, ⊤), p = chartMap i (p ≫ pullback.fst _ _) ψ := by
  let ι := Proj.awayι (𝒜 n) (MvPolynomial.X i) (X_mem_one n i) one_pos
  have hr : Set.range (p ≫ projectiveSpaceOver.toIntegralAtUniverse n S) ⊆ Set.range ι := by
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ p ⁻¹ᵁ (projectiveSpaceOver.toIntegralAtUniverse n S ⁻¹ᵁ chartOpen n i) :=
      hp trivial
    have : (p ≫ projectiveSpaceOver.toIntegralAtUniverse n S) x ∈ ι.opensRange := by
      rw [Proj.opensRange_awayι]
      exact hx
    exact this
  let l := IsOpenImmersion.lift ι _ hr
  have hl : l ≫ ι = p ≫ projectiveSpaceOver.toIntegralAtUniverse n S := IsOpenImmersion.lift_fac _ _ _
  refine ⟨((Scheme.ΓSpecIso (CommRingCat.of (ChartRing n i))).inv ≫ l.appTop).hom, ?_⟩
  apply pullback.hom_ext
  · simp
  · rw [chartMap_snd, ← hl]
    have hl' : T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        ((Scheme.ΓSpecIso (CommRingCat.of (ChartRing n i))).inv ≫ l.appTop).hom) = l := by
      rw [CommRingCat.ofHom_hom, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc,
        toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
    rw [← Category.assoc, hl']

end ChartMap

end Langlands.Cohomology.ArtinComparison.TwistFrames
