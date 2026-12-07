import Langlands.Shimura.Unitary.HarrisNormalizedFullHecke
import Langlands.Shimura.Unitary.SimilitudeCoefficientCharacterSplitting

/-! # Rational structure on the full similitude comparison -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

namespace Langlands.Shimura.CentralSimpleUnitaryData

open NumberField _root_.Algebra _root_.CategoryTheory KottwitzReal
  Langlands.Archimedean HarishChandraPair Langlands.Cohomology groupCohomology
  Langlands.Shimura.LevelHecke
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

section Subsingleton

variable {Kp Lp V : Type*} [Group Kp] [LieRing Lp] [LieAlgebra ℂ Lp]
  [AddCommGroup V] [Module ℂ V]

/-- Relative cohomology with coefficients in a zero space vanishes. -/
theorem subsingleton_relativeCohomology_of_subsingleton [Subsingleton V]
    (P : HarishChandraPair Kp Lp) (ρ : Representation ℂ Kp V)
    (π : Lp →ₗ⁅ℂ⁆ Module.End ℂ V) (q : ℕ) : Subsingleton (P.cohomology ρ π q) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have hab : a = b := by
    apply Subtype.ext
    apply AlternatingMap.ext
    intro v
    exact Subsingleton.elim _ _
  rw [hab]

end Subsingleton

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [Ring A] [Algebra F A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [IsScalarTower E F A]
  [Module.Finite ℚ A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1) Φ)

local notation "σ" => D.rationalInvolution
local notation "Gℚ" => (σ).similitudes
local notation "Gf" => (σ).FiniteAdelicPoints

section Sections

variable {k : Type} [Field k] [CharZero k]
  (U : CompactOpenLevel D.rationalInvolution.FiniteAdelicPoints)

/-- Pointwise composition with an intertwiner of coefficient representations, as a map of
normalized section representations. -/
def normalizedLevelSectionsMap {P₁ P₂ : Rep k Gℚ} (φ : P₁ ⟶ P₂) :
    D.normalizedLevelSections U P₁ ⟶ D.normalizedLevelSections U P₂ :=
  Rep.ofHom ⟨LinearMap.pi fun s => φ.hom.toLinearMap ∘ₗ LinearMap.proj s, fun γ => by
    apply LinearMap.ext
    intro f
    funext s
    exact Rep.hom_comm_apply φ γ (f (γ⁻¹ • s))⟩

omit [IsScalarTower ℚ F A] [IsScalarTower E F A] [Module.Finite ℚ A] [CharZero k] in
theorem normalizedLevelSectionsMap_apply {P₁ P₂ : Rep k Gℚ} (φ : P₁ ⟶ P₂)
    (f : D.normalizedLevelSections U P₁) (s : D.NormalizedLevelSet U) :
    ((D.normalizedLevelSectionsMap U φ).hom f : D.NormalizedLevelSet U → P₂) s = φ.hom (f s) :=
  rfl

/-- Pointwise composition with an isomorphism of coefficient representations. -/
def normalizedLevelSectionsIso {P₁ P₂ : Rep k Gℚ} (φ : P₁ ≅ P₂) :
    D.normalizedLevelSections U P₁ ≅ D.normalizedLevelSections U P₂ where
  hom := D.normalizedLevelSectionsMap U φ.hom
  inv := D.normalizedLevelSectionsMap U φ.inv
  hom_inv_id := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro f
    funext s
    exact LinearMap.congr_fun (congrArg (fun a => a.hom.toLinearMap) φ.hom_inv_id) (f s)
  inv_hom_id := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro f
    funext s
    exact LinearMap.congr_fun (congrArg (fun a => a.hom.toLinearMap) φ.inv_hom_id) (f s)

omit [IsScalarTower ℚ F A] [IsScalarTower E F A] [CharZero k] in
private theorem sectionsMap_heckeHom {P₁ P₂ : Rep k Gℚ} (φ : P₁ ⟶ P₂) (g : Gf) :
    D.normalizedLevelSectionsMap U φ ≫
        D.normalizedLevelHeckeHom U g (OrbitLinearTransport.constant P₂.ρ) (fun _ _ _ _ => rfl) =
      D.normalizedLevelHeckeHom U g (OrbitLinearTransport.constant P₁.ρ) (fun _ _ _ _ => rfl) ≫
        D.normalizedLevelSectionsMap U φ := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  funext s
  exact D.normalizedLevelHecke_pointwise U g (fun _ => φ.hom.toLinearMap) f s

omit [IsScalarTower ℚ F A] [IsScalarTower E F A] [CharZero k] in
/-- The map on section cohomology induced by an intertwiner of coefficients commutes with the
cohomology double-coset operators. -/
theorem normalizedLevelCohomologyHecke_sectionsMap {P₁ P₂ : Rep k Gℚ} (φ : P₁ ⟶ P₂) (q : ℕ)
    (g : Gf) :
    ((groupCohomology.functor k Gℚ q).map (D.normalizedLevelSectionsMap U φ)).hom ∘ₗ
        D.normalizedLevelCohomologyHecke U P₁ q g =
      D.normalizedLevelCohomologyHecke U P₂ q g ∘ₗ
        ((groupCohomology.functor k Gℚ q).map (D.normalizedLevelSectionsMap U φ)).hom := by
  have h := congrArg (fun a => ((groupCohomology.functor k Gℚ q).map a).hom)
    (D.sectionsMap_heckeHom U φ g)
  simp only [Functor.map_comp, ModuleCat.hom_comp] at h
  exact h.symm

end Sections

section Rational

variable {K : Type} [Field K] [Algebra ℚ K] [Algebra K ℂ]
  {W : Type} [AddCommGroup W] [Module K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

local notation "τ" => D.coefficientRepresentation ρ

/-- The rational coefficient representation: `γ ∈ G(ℚ)` acts on `W` through its diagonal point
in `G(K)`. -/
def coefficientRationalRep : Rep K Gℚ :=
  Rep.of (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
    (ρ.rationalAction.comp ((σ).diagonalPoints K)))

omit [IsScalarTower ℚ F A] [IsScalarTower E F A] [Module.Finite ℚ A] in
/-- On the real image of a rational point, the real coefficient action is the scalar extension of
the rational action on `W`. -/
theorem coefficientRepresentation_diagonalPoints_tmul (γ : Gℚ) (a : ℂ) (w : W) :
    τ ((σ).diagonalPoints ℝ γ) (a ⊗ₜ[K] w) =
      a ⊗ₜ[K] ρ.rationalAction ((σ).diagonalPoints K γ) w := by
  change ρ.act ℂ ((σ).towerPoints K ℂ ((σ).pointsMap ((Algebra.ofId ℝ ℂ).restrictScalars ℚ)
    ((σ).diagonalPoints ℝ γ))) (a ⊗ₜ[K] w) = _
  rw [AlgebraInvolution.pointsMap_diagonalPoints, (σ).towerPoints_diagonalPoints K ℂ γ]
  exact (congrArg (fun e : (ℂ ⊗[K] W) ≃ₗ[ℂ] (ℂ ⊗[K] W) => e (a ⊗ₜ[K] w))
    (ρ.act_diagonalPoints ℂ ((σ).diagonalPoints K γ))).trans (by simp)

omit [IsScalarTower ℚ F A] [IsScalarTower E F A] [Module.Finite ℚ A] in
theorem coefficientRepresentation_diagonalPoints (γ : Gℚ) :
    τ ((σ).diagonalPoints ℝ γ) =
      baseChangeRepresentation ℂ (D.coefficientRationalRep ρ).ρ γ := by
  apply LinearMap.ext
  intro u
  induction u using TensorProduct.inductionOn with
  | tmul a w => exact D.coefficientRepresentation_diagonalPoints_tmul ρ γ a w
  | add x y hx hy => rw [map_add, map_add, hx, hy]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V] [Module.Finite K W]
  (e : ℂ ⊗[K] W ≃ₗ[ℂ] V)

local notation "τn" => D.normalizedRationalCoefficientRep (D.coefficientRepresentation ρ) e
local notation "P" => D.coefficientRationalRep ρ
local notation "Pc" => (repExtendScalars K ℂ Gℚ).obj (D.coefficientRationalRep ρ)

omit [IsScalarTower ℚ F A] [IsScalarTower E F A] [Module.Finite ℚ A] in
/-- The normalized rational coefficient representation is the scalar extension of the rational
coefficient representation. -/
def coefficientRationalIso : Rep.of τn ≅ Pc where
  hom := Rep.ofHom ⟨e.symm.toLinearMap, fun γ => by
    apply LinearMap.ext
    intro v
    change e.symm (e (τ ((σ).diagonalPoints ℝ γ) (e.symm v))) =
      baseChangeRepresentation ℂ (P).ρ γ (e.symm v)
    rw [e.symm_apply_apply]
    exact LinearMap.congr_fun (D.coefficientRepresentation_diagonalPoints ρ γ) (e.symm v)⟩
  inv := Rep.ofHom ⟨e.toLinearMap, fun γ => by
    apply LinearMap.ext
    intro u
    change e (baseChangeRepresentation ℂ (P).ρ γ u) =
      e (τ ((σ).diagonalPoints ℝ γ) (e.symm (e u)))
    rw [e.symm_apply_apply]
    exact congrArg e (LinearMap.congr_fun (D.coefficientRepresentation_diagonalPoints ρ γ) u).symm⟩
  hom_inv_id := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    exact e.apply_symm_apply v
  inv_hom_id := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro u
    exact e.symm_apply_apply u

end Rational

section Comparison

variable {K : Type} [Field K] [Algebra ℚ K] [Algebra K ℂ] [CharZero K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (χ : positiveRealScalars →* ℂˣ) (U : CompactOpenLevel D.rationalInvolution.FiniteAdelicPoints)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V]
  (e : ℂ ⊗[K] W ≃ₗ[ℂ] V)
  (htop : D.coefficientCharacterVectors C (D.positiveRealScalarStabilizer C) χ⁻¹ ρ = ⊤)
  (hD : D.IsDivision)

local notation "z" => D.positiveRealScalarStabilizer C
local notation "hz" => D.positiveRealScalarStabilizer_commute C
local notation "had" => D.positiveRealScalarStabilizer_ad C
local notation "Pr" => D.coefficientRationalRep ρ
local notation "Pc" => (repExtendScalars K ℂ Gℚ).obj (D.coefficientRationalRep ρ)
local notation "τn" => D.normalizedRationalCoefficientRep (D.coefficientRepresentation ρ) e
local notation "Hk(" g ")" => (doubleCoset U g : LevelHeckeAlgebra ℂ U.subgroup)

/-- The scalar comparison for the normalized section cohomology of the rational coefficients, as a
linear equivalence. -/
def coefficientRationalScalarEquiv (i : ℕ) :
    ℂ ⊗[K] groupCohomology (D.normalizedLevelSections U Pr) i ≃ₗ[ℂ]
      groupCohomology (D.normalizedLevelSections U Pc) i :=
  LinearEquiv.ofBijective
    (OrbitLinearTransport.sectionsScalarComparison ℂ (D.NormalizedLevelSet U) Pr i)
    (D.normalizedLevelSections_scalarComparison (L := ℂ) C hD U Pr i).1

/-- The comparison from the full-pair relative cohomology of fixed forms of positive scalar
character `χ` to the scalar extension of the normalized section cohomology of the rational
coefficients. -/
def normalizedFullToRationalCohomology (i : ℕ) :
    D.automorphicCharacterLevelCohomology C z χ hz had U.subgroup ρ i →ₗ[ℂ]
      ℂ ⊗[K] groupCohomology (D.normalizedLevelSections U Pr) i :=
  (D.coefficientRationalScalarEquiv C ρ U hD i).symm.toLinearMap ∘ₗ
    ((groupCohomology.functor ℂ Gℚ i).map
      (D.normalizedLevelSectionsMap U (D.coefficientRationalIso ρ e).hom)).hom ∘ₗ
    D.normalizedFullToSectionCohomology C ρ χ U e htop hD i

theorem normalizedFullToRationalCohomology_injective (i : ℕ) :
    Function.Injective (D.normalizedFullToRationalCohomology C ρ χ U e htop hD i) := by
  have h1 := D.normalizedFullToSectionCohomology_injective C ρ χ U e htop hD i
  have h2 : Function.Injective ((groupCohomology.functor ℂ Gℚ i).map
      (D.normalizedLevelSectionsMap U (D.coefficientRationalIso ρ e).hom)).hom :=
    ((groupCohomology.functor ℂ Gℚ i).mapIso
      (D.normalizedLevelSectionsIso U (D.coefficientRationalIso ρ e))).toLinearEquiv.injective
  exact (D.coefficientRationalScalarEquiv C ρ U hD i).symm.injective.comp (h2.comp h1)

/-- The comparison `normalizedFullToRationalCohomology` carries the double-coset operator
`[U g U]` to the scalar extension of the rational cohomology double-coset operator. -/
theorem normalizedFullToRationalCohomology_hecke (i : ℕ) (g : Gf)
    (c : D.automorphicCharacterLevelCohomology C z χ hz had U.subgroup ρ i) :
    letI := D.automorphicCharacterLevelCohomologyModule C z χ hz had U.subgroup ρ i
    D.normalizedFullToRationalCohomology C ρ χ U e htop hD i (Hk(g) • c) =
      (D.normalizedLevelCohomologyHecke U Pr i g).baseChange ℂ
        (D.normalizedFullToRationalCohomology C ρ χ U e htop hD i c) := by
  let := D.automorphicCharacterLevelCohomologyModule C z χ hz had U.subgroup ρ i
  let S := D.coefficientRationalScalarEquiv C ρ U hD i
  let Φm := ((groupCohomology.functor ℂ Gℚ i).map
    (D.normalizedLevelSectionsMap U (D.coefficientRationalIso ρ e).hom)).hom
  let Fm := D.normalizedFullToSectionCohomology C ρ χ U e htop hD i
  let T := D.normalizedLevelCohomologyHecke U Pr i g
  let Hc := D.normalizedLevelCohomologyHecke U Pc i g
  have h1 : Fm (Hk(g) • c) = D.normalizedLevelCohomologyHecke U (Rep.of τn) i g (Fm c) :=
    D.normalizedFullToSectionCohomology_hecke C ρ χ U e htop hD i g c
  have h2 : Φm (D.normalizedLevelCohomologyHecke U (Rep.of τn) i g (Fm c)) = Hc (Φm (Fm c)) :=
    LinearMap.congr_fun
      (D.normalizedLevelCohomologyHecke_sectionsMap U (D.coefficientRationalIso ρ e).hom i g)
      (Fm c)
  have h3 (y : groupCohomology (D.normalizedLevelSections U Pc) i) :
      S.symm (Hc y) = T.baseChange ℂ (S.symm y) := by
    refine S.injective ((S.apply_symm_apply _).trans ?_)
    have h := LinearMap.congr_fun
      (D.normalizedLevelCohomologyHecke_scalarComparison (L := ℂ) U Pr i g) (S.symm y)
    exact (congrArg Hc (S.apply_symm_apply y)).symm.trans h
  calc D.normalizedFullToRationalCohomology C ρ χ U e htop hD i (Hk(g) • c)
      = S.symm (Φm (Fm (Hk(g) • c))) := rfl
    _ = S.symm (Φm (D.normalizedLevelCohomologyHecke U (Rep.of τn) i g (Fm c))) :=
        congrArg (fun y => S.symm (Φm y)) h1
    _ = S.symm (Hc (Φm (Fm c))) := congrArg S.symm h2
    _ = T.baseChange ℂ (S.symm (Φm (Fm c))) := h3 _
    _ = T.baseChange ℂ (D.normalizedFullToRationalCohomology C ρ χ U e htop hD i c) := rfl

omit [CharZero K] [IsScalarTower ℚ F A] [Module.Finite ℚ A] [Module.Finite K W] in
/-- If no coefficient vector has the inverse positive scalar character, the full-pair relative
cohomology of fixed forms of character `χ` vanishes. -/
theorem subsingleton_automorphicCharacterLevelCohomology_of_eq_bot
    (hbot : D.coefficientCharacterVectors C (D.positiveRealScalarStabilizer C) χ⁻¹ ρ = ⊥)
    (i : ℕ) : Subsingleton (D.automorphicCharacterLevelCohomology C z χ hz had U.subgroup ρ i) := by
  let Aχ := D.automorphicCharacterForms C z χ
  let : AddCommGroup Aχ := Aχ.addCommGroup
  let : Module ℂ Aχ := Aχ.module
  let S : Submodule ℂ Aχ := fixedVectors (D.automorphicCharacterFiniteAction C z χ) U.subgroup
  let : AddCommGroup S := S.addCommGroup
  let : Module ℂ S := S.module
  let Wχ := D.coefficientCharacterVectors C z χ⁻¹ ρ
  let : AddCommGroup Wχ := Wχ.addCommGroup
  let : Module ℂ Wχ := Wχ.module
  have : Subsingleton Wχ := ⟨fun a b => Subtype.ext
    (((Submodule.eq_bot_iff _).mp hbot _ a.2).trans ((Submodule.eq_bot_iff _).mp hbot _ b.2).symm)⟩
  exact subsingleton_relativeCohomology_of_subsingleton (D.archimedeanPair C) _ _ i

include hD in
/-- For absolutely irreducible algebraic coefficients, the full-pair relative cohomology of fixed
forms of positive scalar character `χ` at level `U` embeds, compatibly with the double-coset
operators, into the scalar extension of a finite-dimensional `K`-vector space with `K`-linear
operators. -/
theorem exists_rationalLevelComparison
    (hirr : (ρ.pointRepresentation (AlgebraicClosure K)).IsIrreducible) (i : ℕ) :
    letI := D.automorphicCharacterLevelCohomologyModule C z χ hz had U.subgroup ρ i
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module K M) (_ : Module.Finite K M)
      (T : Gf → Module.End K M)
      (f : D.automorphicCharacterLevelCohomology C z χ hz had U.subgroup ρ i →ₗ[ℂ] ℂ ⊗[K] M),
      Function.Injective f ∧ ∀ g v,
        f ((doubleCoset U g : LevelHeckeAlgebra ℂ U.subgroup) • v) = (T g).baseChange ℂ (f v) := by
  have hbt : D.coefficientCharacterVectors C z χ⁻¹ ρ = ⊥ ∨
      D.coefficientCharacterVectors C z χ⁻¹ ρ = ⊤ :=
    D.coefficientPositiveScalarCharacter_eq_bot_or_top C ρ χ⁻¹ hirr
  let := D.automorphicCharacterLevelCohomologyModule C z χ hz had U.subgroup ρ i
  rcases hbt with hbot | htop
  · have := D.subsingleton_automorphicCharacterLevelCohomology_of_eq_bot C ρ χ U hbot i
    refine ⟨(⊥ : Submodule K K), inferInstance, inferInstance, inferInstance, 0, 0,
      fun x y _ => Subsingleton.elim x y, fun g v => ?_⟩
    simp
  · let e : ℂ ⊗[K] W ≃ₗ[ℂ] (Module.Free.ChooseBasisIndex K W → ℂ) :=
      (Algebra.TensorProduct.basis ℂ (Module.Free.chooseBasis K W)).equivFun
    have hfin : Module.Finite K (groupCohomology (D.normalizedLevelSections U Pr) i) :=
      (D.normalizedLevelSections_scalarComparison (L := ℂ) C hD U Pr i).2
        (inferInstanceAs (Module.Finite K W))
    exact ⟨groupCohomology (D.normalizedLevelSections U Pr) i, inferInstance, inferInstance, hfin,
      fun g => D.normalizedLevelCohomologyHecke U Pr i g,
      D.normalizedFullToRationalCohomology C ρ χ U e htop hD i,
      D.normalizedFullToRationalCohomology_injective C ρ χ U e htop hD i,
      fun g v => D.normalizedFullToRationalCohomology_hecke C ρ χ U e htop hD i g v⟩

end Comparison

end Langlands.Shimura.CentralSimpleUnitaryData
