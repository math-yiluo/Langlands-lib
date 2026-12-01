import Langlands.AlgebraicGeometry.AffineDeRhamProductSections
import Langlands.AlgebraicGeometry.AffineDeRhamAlexanderWhitney
import Langlands.AlgebraicGeometry.AffineDeRhamProductCupPullback

/-! # A pairing on degree-two function cochains of a product cover -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

open Langlands.AlgebraicGeometry.Picard.FieldTwoAxisH1Injectivity
  (prodOpen secHom_comp_fst secHom_comp_snd isPushout_appLE)
open Langlands.AlgebraicGeometry.SmoothProperConnectedGlobalFunctionsProof (secHom)
open Langlands.AlgebraicGeometry.Modules.CechResolution.AllSeq (inter inter_le_comp)

variable {R : Type u} [CommRing R] {X Y P : Scheme.{u}}
  {πX : X ⟶ Spec (CommRingCat.of R)} {πY : Y ⟶ Spec (CommRingCat.of R)}
  {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {πP : P ⟶ Spec (CommRingCat.of R)}
  (hπ : p₁ ≫ πX = πP) (hP : IsPullback p₁ p₂ πX πY)

section Sections

variable (U : X.Opens) (V : Y.Opens)

@[instance_reducible]
private def leftAlgebra :
    Algebra ((sectionAlgebras πX).obj (op U)) ((sectionAlgebras πP).obj (op (prodOpen p₁ p₂ U V))) :=
  (p₁.appLE U (prodOpen p₁ p₂ U V) inf_le_left).hom.toAlgebra

@[instance_reducible]
private def rightAlgebra :
    Algebra ((sectionAlgebras πY).obj (op V)) ((sectionAlgebras πP).obj (op (prodOpen p₁ p₂ U V))) :=
  (p₂.appLE V (prodOpen p₁ p₂ U V) inf_le_right).hom.toAlgebra

include hπ in
private lemma leftTower :
    letI := leftAlgebra (πX := πX) (πP := πP) (p₁ := p₁) (p₂ := p₂) U V
    IsScalarTower R ((sectionAlgebras πX).obj (op U))
      ((sectionAlgebras πP).obj (op (prodOpen p₁ p₂ U V))) := by
  let := leftAlgebra (πX := πX) (πP := πP) (p₁ := p₁) (p₂ := p₂) U V
  apply IsScalarTower.of_algebraMap_eq
  intro r
  change (secHom πP (prodOpen p₁ p₂ U V)).hom r =
    (secHom πX U ≫ p₁.appLE U (prodOpen p₁ p₂ U V) inf_le_left).hom r
  rw [secHom_comp_fst, hπ]

include hπ hP in
private lemma rightTower :
    letI := rightAlgebra (πY := πY) (πP := πP) (p₁ := p₁) (p₂ := p₂) U V
    IsScalarTower R ((sectionAlgebras πY).obj (op V))
      ((sectionAlgebras πP).obj (op (prodOpen p₁ p₂ U V))) := by
  let := rightAlgebra (πY := πY) (πP := πP) (p₁ := p₁) (p₂ := p₂) U V
  apply IsScalarTower.of_algebraMap_eq
  intro r
  change (secHom πP (prodOpen p₁ p₂ U V)).hom r =
    (secHom πY V ≫ p₂.appLE V (prodOpen p₁ p₂ U V) inf_le_right).hom r
  rw [secHom_comp_snd, ← hP.w, hπ]

include hπ hP in
private lemma sectionPushout (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    letI := leftAlgebra (πX := πX) (πP := πP) (p₁ := p₁) (p₂ := p₂) U V
    letI := rightAlgebra (πY := πY) (πP := πP) (p₁ := p₁) (p₂ := p₂) U V
    letI := leftTower (p₂ := p₂) hπ U V
    letI := rightTower hπ hP U V
    Algebra.IsPushout R ((sectionAlgebras πX).obj (op U)) ((sectionAlgebras πY).obj (op V))
      ((sectionAlgebras πP).obj (op (prodOpen p₁ p₂ U V))) := by
  let := leftAlgebra (πX := πX) (πP := πP) (p₁ := p₁) (p₂ := p₂) U V
  let := rightAlgebra (πY := πY) (πP := πP) (p₁ := p₁) (p₂ := p₂) U V
  let := leftTower (p₂ := p₂) hπ U V
  let := rightTower hπ hP U V
  exact CommRingCat.isPushout_iff_isPushout.mp (isPushout_appLE hP hU hV)

include hπ hP in
/-- The section ring of the product of two affine opens is the tensor product
of their section rings. -/
def functionsProductEquiv (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    ((sectionAlgebras πX).obj (op U)) ⊗[R] ((sectionAlgebras πY).obj (op V)) ≃ₗ[R]
      (sectionAlgebras πP).obj (op (prodOpen p₁ p₂ U V)) := by
  let := leftAlgebra (πX := πX) (πP := πP) (p₁ := p₁) (p₂ := p₂) U V
  let := rightAlgebra (πY := πY) (πP := πP) (p₁ := p₁) (p₂ := p₂) U V
  let := leftTower (p₂ := p₂) hπ U V
  let := rightTower hπ hP U V
  let := sectionPushout hπ hP U V hU hV
  exact (Algebra.IsPushout.equiv R ((sectionAlgebras πX).obj (op U))
    ((sectionAlgebras πY).obj (op V))
    ((sectionAlgebras πP).obj (op (prodOpen p₁ p₂ U V)))).restrictScalars R |>.toLinearEquiv

lemma functionsProductEquiv_tmul (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (a : (sectionAlgebras πX).obj (op U)) (b : (sectionAlgebras πY).obj (op V)) :
    functionsProductEquiv hπ hP U V hU hV (a ⊗ₜ[R] b) =
      (p₁.appLE U (prodOpen p₁ p₂ U V) inf_le_left).hom a *
        (p₂.appLE V (prodOpen p₁ p₂ U V) inf_le_right).hom b := by
  let := leftAlgebra (πX := πX) (πP := πP) (p₁ := p₁) (p₂ := p₂) U V
  let := rightAlgebra (πY := πY) (πP := πP) (p₁ := p₁) (p₂ := p₂) U V
  let := leftTower (p₂ := p₂) hπ U V
  let := rightTower hπ hP U V
  let := sectionPushout hπ hP U V hU hV
  exact Algebra.IsPushout.equiv_tmul (R := R) (S := (sectionAlgebras πX).obj (op U))
    (R' := (sectionAlgebras πY).obj (op V))
    (S' := (sectionAlgebras πP).obj (op (prodOpen p₁ p₂ U V))) a b

/-- Restriction on the product of two affine opens is restriction on both
factors of a tensor. -/
lemma functionsProductEquiv_restrict_tmul {U' : X.Opens} {V' : Y.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hU' : IsAffineOpen U') (hV' : IsAffineOpen V')
    (h₁ : U' ≤ U) (h₂ : V' ≤ V) (h : prodOpen p₁ p₂ U' V' ≤ prodOpen p₁ p₂ U V)
    (a : (sectionAlgebras πX).obj (op U)) (b : (sectionAlgebras πY).obj (op V)) :
    restrictSectionAlgebra πP h (functionsProductEquiv hπ hP U V hU hV (a ⊗ₜ[R] b)) =
      functionsProductEquiv hπ hP U' V' hU' hV'
        (restrictSectionAlgebra πX h₁ a ⊗ₜ[R] restrictSectionAlgebra πY h₂ b) := by
  rw [functionsProductEquiv_tmul, functionsProductEquiv_tmul, map_mul]
  congr 1
  · change ((p₁.appLE U (prodOpen p₁ p₂ U V) inf_le_left ≫ P.presheaf.map (homOfLE h).op).hom a) =
      ((X.presheaf.map (homOfLE h₁).op ≫ p₁.appLE U' (prodOpen p₁ p₂ U' V') inf_le_left).hom a)
    rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
  · change ((p₂.appLE V (prodOpen p₁ p₂ U V) inf_le_right ≫ P.presheaf.map (homOfLE h).op).hom b) =
      ((Y.presheaf.map (homOfLE h₂).op ≫ p₂.appLE V' (prodOpen p₁ p₂ U' V') inf_le_right).hom b)
    rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]

/-- Contraction of the second factor of a function on the product of two
affine opens against a functional on the functions of the second open. -/
def slantRight (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (ψ : Module.Dual R ((sectionAlgebras πY).obj (op V))) :
    (sectionAlgebras πP).obj (op (prodOpen p₁ p₂ U V)) →ₗ[R] (sectionAlgebras πX).obj (op U) :=
  (TensorProduct.rid R _).toLinearMap ∘ₗ TensorProduct.map LinearMap.id ψ ∘ₗ
    (functionsProductEquiv hπ hP U V hU hV).symm.toLinearMap

/-- Contraction of the first factor of a function on the product of two
affine opens against a functional on the functions of the first open. -/
def slantLeft (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (φ : Module.Dual R ((sectionAlgebras πX).obj (op U))) :
    (sectionAlgebras πP).obj (op (prodOpen p₁ p₂ U V)) →ₗ[R] (sectionAlgebras πY).obj (op V) :=
  (TensorProduct.lid R _).toLinearMap ∘ₗ TensorProduct.map φ LinearMap.id ∘ₗ
    (functionsProductEquiv hπ hP U V hU hV).symm.toLinearMap

lemma slantRight_tmul (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (ψ : Module.Dual R ((sectionAlgebras πY).obj (op V)))
    (a : (sectionAlgebras πX).obj (op U)) (b : (sectionAlgebras πY).obj (op V)) :
    slantRight hπ hP U V hU hV ψ (functionsProductEquiv hπ hP U V hU hV (a ⊗ₜ[R] b)) = ψ b • a := by
  simp only [slantRight, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.rid_tmul]

lemma slantLeft_tmul (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (φ : Module.Dual R ((sectionAlgebras πX).obj (op U)))
    (a : (sectionAlgebras πX).obj (op U)) (b : (sectionAlgebras πY).obj (op V)) :
    slantLeft hπ hP U V hU hV φ (functionsProductEquiv hπ hP U V hU hV (a ⊗ₜ[R] b)) = φ a • b := by
  simp only [slantLeft, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul]

/-- The two contractions against a pair of functionals agree. -/
lemma dual_slantRight (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (φ : Module.Dual R ((sectionAlgebras πX).obj (op U)))
    (ψ : Module.Dual R ((sectionAlgebras πY).obj (op V)))
    (x : (sectionAlgebras πP).obj (op (prodOpen p₁ p₂ U V))) :
    φ (slantRight hπ hP U V hU hV ψ x) = ψ (slantLeft hπ hP U V hU hV φ x) := by
  obtain ⟨s, rfl⟩ := (functionsProductEquiv hπ hP U V hU hV).surjective x
  induction s using TensorProduct.inductionOn with
  | tmul a b =>
    rw [slantRight_tmul, slantLeft_tmul, φ.map_smul, ψ.map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  | add s t hs ht =>
    rw [(functionsProductEquiv hπ hP U V hU hV).map_add, (slantRight hπ hP U V hU hV ψ).map_add,
      (slantLeft hπ hP U V hU hV φ).map_add, φ.map_add, ψ.map_add, hs, ht]

/-- Contraction of the second factor commutes with restriction in the first factor. -/
lemma slantRight_restrict {U' : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hU' : IsAffineOpen U') (h₁ : U' ≤ U) (h : prodOpen p₁ p₂ U' V ≤ prodOpen p₁ p₂ U V)
    (ψ : Module.Dual R ((sectionAlgebras πY).obj (op V)))
    (x : (sectionAlgebras πP).obj (op (prodOpen p₁ p₂ U V))) :
    slantRight hπ hP U' V hU' hV ψ (restrictSectionAlgebra πP h x) =
      restrictSectionAlgebra πX h₁ (slantRight hπ hP U V hU hV ψ x) := by
  obtain ⟨s, rfl⟩ := (functionsProductEquiv hπ hP U V hU hV).surjective x
  induction s using TensorProduct.inductionOn with
  | tmul a b =>
    have hb : restrictSectionAlgebra πY (le_refl V) b = b := by
      change (Y.presheaf.map (homOfLE (le_refl V)).op).hom b = b
      rw [show (homOfLE (le_refl V)).op = 𝟙 (op V) from rfl, Y.presheaf.map_id]
      rfl
    rw [functionsProductEquiv_restrict_tmul hπ hP U V hU hV hU' hV h₁ (le_refl V) h, hb,
      slantRight_tmul, slantRight_tmul, map_smul]
  | add s t hs ht =>
    rw [(functionsProductEquiv hπ hP U V hU hV).map_add, map_add, map_add, hs, ht, map_add,
      map_add]

/-- Contraction of the first factor commutes with restriction in the second factor. -/
lemma slantLeft_restrict {V' : Y.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hV' : IsAffineOpen V') (h₂ : V' ≤ V) (h : prodOpen p₁ p₂ U V' ≤ prodOpen p₁ p₂ U V)
    (φ : Module.Dual R ((sectionAlgebras πX).obj (op U)))
    (x : (sectionAlgebras πP).obj (op (prodOpen p₁ p₂ U V))) :
    slantLeft hπ hP U V' hU hV' φ (restrictSectionAlgebra πP h x) =
      restrictSectionAlgebra πY h₂ (slantLeft hπ hP U V hU hV φ x) := by
  obtain ⟨s, rfl⟩ := (functionsProductEquiv hπ hP U V hU hV).surjective x
  induction s using TensorProduct.inductionOn with
  | tmul a b =>
    have ha : restrictSectionAlgebra πX (le_refl U) a = a := by
      change (X.presheaf.map (homOfLE (le_refl U)).op).hom a = a
      rw [show (homOfLE (le_refl U)).op = 𝟙 (op U) from rfl, X.presheaf.map_id]
      rfl
    rw [functionsProductEquiv_restrict_tmul hπ hP U V hU hV hU hV' (le_refl U) h₂ h, ha,
      slantLeft_tmul, slantLeft_tmul, map_smul]
  | add s t hs ht =>
    rw [(functionsProductEquiv hπ hP U V hU hV).map_add, map_add, map_add, hs, ht, map_add,
      map_add]

end Sections

section Pairing

variable (U : Scheme.AffineOpenCover.{u} X) (V : Scheme.AffineOpenCover.{u} Y)

local notation "W" => productAffineCover hP U V

variable (p₁ p₂) in
/-- The product of the intersections of two tuples of charts. -/
abbrev productChart {m k : ℕ} (σ : Fin m → U.I₀) (τ : Fin k → V.I₀) : P.Opens :=
  prodOpen p₁ p₂ (inter (coverOpens U) σ) (inter (coverOpens V) τ)

/-- A product of tuple intersections lies in the intersection of every tuple
of product charts whose coordinates are taken from the two tuples. -/
lemma productChart_le_inter {m k n : ℕ} (σ : Fin m → U.I₀) (τ : Fin k → V.I₀)
    (w : Fin n → U.I₀ × V.I₀) (h₁ : ∀ j, ∃ a, (w j).1 = σ a) (h₂ : ∀ j, ∃ b, (w j).2 = τ b) :
    productChart p₁ p₂ U V σ τ ≤ inter (coverOpens (W)) w := by
  refine le_iInf fun j => ?_
  rw [coverOpens_productAffineCover]
  obtain ⟨a, ha⟩ := h₁ j
  obtain ⟨b, hb⟩ := h₂ j
  rw [ha, hb]
  exact inf_le_inf (p₁.preimage_mono (Langlands.Cohomology.Cech.inter_le_apply σ a))
    (p₂.preimage_mono (Langlands.Cohomology.Cech.inter_le_apply τ b))

/-- Restriction of products of tuple intersections. -/
lemma productChart_mono {m k m' k' : ℕ} {σ : Fin m → U.I₀} {τ : Fin k → V.I₀}
    {σ' : Fin m' → U.I₀} {τ' : Fin k' → V.I₀} (h₁ : inter (coverOpens U) σ ≤ inter (coverOpens U) σ')
    (h₂ : inter (coverOpens V) τ ≤ inter (coverOpens V) τ') :
    productChart p₁ p₂ U V σ τ ≤ productChart p₁ p₂ U V σ' τ' :=
  inf_le_inf (p₁.preimage_mono h₁) (p₂.preimage_mono h₂)

open Classical in
/-- The restriction of a cochain value to a product of tuple intersections,
and zero when the product does not lie in the intersection of the tuple. -/
def onChart {n m k : ℕ} (g : Cochains (W) (functions πP) n) (σ : Fin m → U.I₀) (τ : Fin k → V.I₀)
    (w : Fin (n + 1) → U.I₀ × V.I₀) : (sectionAlgebras πP).obj (op (productChart p₁ p₂ U V σ τ)) :=
  if h : productChart p₁ p₂ U V σ τ ≤ inter (coverOpens (W)) w then
    restrictSectionAlgebra πP h (g w) else 0

lemma onChart_eq {n m k : ℕ} (g : Cochains (W) (functions πP) n) (σ : Fin m → U.I₀)
    (τ : Fin k → V.I₀) (w : Fin (n + 1) → U.I₀ × V.I₀)
    (h : productChart p₁ p₂ U V σ τ ≤ inter (coverOpens (W)) w) :
    onChart hP U V g σ τ w = restrictSectionAlgebra πP h (g w) := by
  unfold onChart
  simp only [h, ↓reduceDIte]

private lemma restrictSectionAlgebra_restrict {Z : Scheme.{u}} {f : Z ⟶ Spec (CommRingCat.of R)}
    {O O' O'' : Z.Opens} (h : O' ≤ O) (h' : O'' ≤ O') (x : (sectionAlgebras f).obj (op O)) :
    restrictSectionAlgebra f h' (restrictSectionAlgebra f h x) =
      restrictSectionAlgebra f (h'.trans h) x := by
  change (Z.presheaf.map (homOfLE h).op ≫ Z.presheaf.map (homOfLE h').op).hom x = _
  rw [← Functor.map_comp]
  rfl

lemma onChart_restrict {n m k m' k' : ℕ} (g : Cochains (W) (functions πP) n)
    {σ : Fin m → U.I₀} {τ : Fin k → V.I₀} {σ' : Fin m' → U.I₀} {τ' : Fin k' → V.I₀}
    (w : Fin (n + 1) → U.I₀ × V.I₀)
    (hw : productChart p₁ p₂ U V σ' τ' ≤ inter (coverOpens (W)) w)
    (h : productChart p₁ p₂ U V σ τ ≤ productChart p₁ p₂ U V σ' τ') :
    restrictSectionAlgebra πP h (onChart hP U V g σ' τ' w) = onChart hP U V g σ τ w := by
  rw [onChart_eq hP U V g σ' τ' w hw, onChart_eq hP U V g σ τ w (h.trans hw),
    restrictSectionAlgebra_restrict]

lemma onChart_restrictCochain {n q m k : ℕ} (g : Cochains (W) (functions πP) n)
    (σ : Fin m → U.I₀) (τ : Fin k → V.I₀) (w : Fin (q + 1) → U.I₀ × V.I₀)
    (θ : Fin (n + 1) → Fin (q + 1))
    (h : productChart p₁ p₂ U V σ τ ≤ inter (coverOpens (W)) w) :
    restrictSectionAlgebra πP h (restrictCochain (functions πP) g w θ) =
      onChart hP U V g σ τ (w ∘ θ) := by
  rw [onChart_eq hP U V g σ τ (w ∘ θ) (h.trans (inter_le_comp w θ))]
  exact restrictSectionAlgebra_restrict (inter_le_comp w θ) h (g (w ∘ θ))

/-- The first shuffle path from `(σ₀, τ₀)` to `(σ₁, τ₁)`. -/
def pathOne (σ : Fin 2 → U.I₀) (τ : Fin 2 → V.I₀) : Fin 3 → U.I₀ × V.I₀ :=
  ![(σ 0, τ 0), (σ 1, τ 0), (σ 1, τ 1)]

/-- The second shuffle path from `(σ₀, τ₀)` to `(σ₁, τ₁)`. -/
def pathTwo (σ : Fin 2 → U.I₀) (τ : Fin 2 → V.I₀) : Fin 3 → U.I₀ × V.I₀ :=
  ![(σ 0, τ 0), (σ 0, τ 1), (σ 1, τ 1)]

lemma productChart_le_pathOne (σ : Fin 2 → U.I₀) (τ : Fin 2 → V.I₀) :
    productChart p₁ p₂ U V σ τ ≤ inter (coverOpens (W)) (pathOne U V σ τ) :=
  productChart_le_inter hP U V σ τ _ (fun j => by fin_cases j <;> simp [pathOne])
    (fun j => by fin_cases j <;> simp [pathOne])

lemma productChart_le_pathTwo (σ : Fin 2 → U.I₀) (τ : Fin 2 → V.I₀) :
    productChart p₁ p₂ U V σ τ ≤ inter (coverOpens (W)) (pathTwo U V σ τ) :=
  productChart_le_inter hP U V σ τ _ (fun j => by fin_cases j <;> simp [pathTwo])
    (fun j => by fin_cases j <;> simp [pathTwo])

/-- The difference of the values of a degree-two cochain along the two
shuffle paths, restricted to the product of the two edge intersections. -/
def pathDifference (σ : Fin 2 → U.I₀) (τ : Fin 2 → V.I₀) :
    Cochains (W) (functions πP) 2 →ₗ[R]
      (sectionAlgebras πP).obj (op (productChart p₁ p₂ U V σ τ)) :=
  (restrictSectionAlgebra πP (productChart_le_pathOne hP U V σ τ)).toLinearMap ∘ₗ
      LinearMap.proj (R := R) (φ := fun w : Fin 3 → (W).I₀ =>
        (functions πP).obj (op (inter (coverOpens (W)) w))) (pathOne U V σ τ) -
    (restrictSectionAlgebra πP (productChart_le_pathTwo hP U V σ τ)).toLinearMap ∘ₗ
      LinearMap.proj (R := R) (φ := fun w : Fin 3 → (W).I₀ =>
        (functions πP).obj (op (inter (coverOpens (W)) w))) (pathTwo U V σ τ)

lemma pathDifference_apply (σ : Fin 2 → U.I₀) (τ : Fin 2 → V.I₀)
    (g : Cochains (W) (functions πP) 2) :
    pathDifference hP U V σ τ g =
      onChart hP U V g σ τ (pathOne U V σ τ) - onChart hP U V g σ τ (pathTwo U V σ τ) := by
  rw [onChart_eq hP U V g σ τ _ (productChart_le_pathOne hP U V σ τ),
    onChart_eq hP U V g σ τ _ (productChart_le_pathTwo hP U V σ τ)]
  rfl

/-- The path difference of a coboundary is the difference of the vertical
and the horizontal edge coboundaries. -/
lemma pathDifference_cechD (g : Cochains (W) (functions πP) 1) (σ : Fin 2 → U.I₀)
    (τ : Fin 2 → V.I₀) :
    pathDifference hP U V σ τ (cechD (W) (functions πP) 1 g) =
      (onChart hP U V g σ τ (fun k => (σ 1, τ k)) - onChart hP U V g σ τ (fun k => (σ 0, τ k))) -
        (onChart hP U V g σ τ (fun k => (σ k, τ 1)) -
          onChart hP U V g σ τ (fun k => (σ k, τ 0))) := by
  rw [pathDifference_apply, onChart_eq hP U V _ σ τ _ (productChart_le_pathOne hP U V σ τ),
    onChart_eq hP U V _ σ τ _ (productChart_le_pathTwo hP U V σ τ)]
  have e₁ := cechD_one_apply (U := W) (functions πP) g (pathOne U V σ τ)
  have e₂ := cechD_one_apply (U := W) (functions πP) g (pathTwo U V σ τ)
  rw [e₁, e₂]
  simp only [map_add, map_sub]
  simp only [onChart_restrictCochain]
  have t₁ : pathOne U V σ τ ∘ (0 : Fin 3).succAbove = fun k => (σ 1, τ k) := by
    funext k; fin_cases k <;> rfl
  have t₂ : pathOne U V σ τ ∘ (1 : Fin 3).succAbove = pathTwo U V σ τ ∘ (1 : Fin 3).succAbove := by
    funext k; fin_cases k <;> rfl
  have t₃ : pathOne U V σ τ ∘ (2 : Fin 3).succAbove = fun k => (σ k, τ 0) := by
    funext k; fin_cases k <;> rfl
  have t₄ : pathTwo U V σ τ ∘ (0 : Fin 3).succAbove = fun k => (σ k, τ 1) := by
    funext k; fin_cases k <;> rfl
  have t₅ : pathTwo U V σ τ ∘ (2 : Fin 3).succAbove = fun k => (σ 0, τ k) := by
    funext k; fin_cases k <;> rfl
  rw [t₁, t₂, t₃, t₄, t₅]
  abel

/-- The value of a restricted cochain, regarded in the section algebra. -/
private abbrev restrictedSection {n q : ℕ} (c : Cochains (W) (functions πP) n)
    (w : Fin (q + 1) → (W).I₀) (θ : Fin (n + 1) → Fin (q + 1)) : tupleSections πP (W) w :=
  restrictCochain (functions πP) c w θ

/-- The front-back product of the pullbacks of two degree-one function
cochains along the two projections. -/
def crossCochain (a : Cochains U (functions πX) 1) (b : Cochains V (functions πY) 1) :
    Cochains (W) (functions πP) 2 := fun w =>
  restrictedSection hP U V (pullFunctions (U := W) (V := U) p₁ hπ Prod.fst
      (productAffineCover_le_fstPreimage hP U V) 1 a) w (2 : Fin 3).succAbove *
    restrictedSection hP U V (pullFunctions (U := W) (V := V) p₂ (hP.w.symm.trans hπ)
      Prod.snd (productAffineCover_le_sndPreimage hP U V) 1 b) w (0 : Fin 3).succAbove

private lemma restrictedSection_zero {n q : ℕ} (w : Fin (q + 1) → (W).I₀)
    (θ : Fin (n + 1) → Fin (q + 1)) :
    restrictedSection hP U V (0 : Cochains (W) (functions πP) n) w θ = 0 := by
  show ((functions πP).map (homOfLE (inter_le_comp w θ)).op).hom 0 = 0
  exact map_zero _

lemma crossCochain_zero_right (a : Cochains U (functions πX) 1) :
    crossCochain hπ hP U V a 0 = 0 := by
  funext w
  have h : restrictedSection hP U V (pullFunctions (U := W) (V := V) p₂ (hP.w.symm.trans hπ)
      Prod.snd (productAffineCover_le_sndPreimage hP U V) 1 0) w (0 : Fin 3).succAbove = 0 := by
    rw [map_zero]
    exact restrictedSection_zero hP U V w _
  change _ * _ = (0 : tupleSections πP (W) w)
  rw [h, mul_zero]

lemma crossCochain_zero_left (b : Cochains V (functions πY) 1) :
    crossCochain hπ hP U V 0 b = 0 := by
  funext w
  have h : restrictedSection hP U V (pullFunctions (U := W) (V := U) p₁ hπ
      Prod.fst (productAffineCover_le_fstPreimage hP U V) 1 0) w (2 : Fin 3).succAbove = 0 := by
    rw [map_zero]
    exact restrictedSection_zero hP U V w _
  change _ * _ = (0 : tupleSections πP (W) w)
  rw [h, zero_mul]

lemma restrict_pullFunctions_fst {n q : ℕ} (c : Cochains U (functions πX) n)
    (w : Fin (q + 1) → U.I₀ × V.I₀) (θ : Fin (n + 1) → Fin (q + 1)) {O : P.Opens}
    (h : O ≤ inter (coverOpens (W)) w) (σ : Fin (n + 1) → U.I₀) (hσ : Prod.fst ∘ (w ∘ θ) = σ)
    (e : O ≤ p₁ ⁻¹ᵁ inter (coverOpens U) σ) :
    restrictSectionAlgebra πP h (restrictCochain (functions πP)
      (pullFunctions (U := W) (V := U) p₁ hπ Prod.fst
        (productAffineCover_le_fstPreimage hP U V) n c) w θ) =
      (p₁.appLE (inter (coverOpens U) σ) O e).hom (c σ) := by
  subst hσ
  change ((p₁.appLE (inter (coverOpens U) (Prod.fst ∘ (w ∘ θ))) (inter (coverOpens (W)) (w ∘ θ)) _ ≫
      P.presheaf.map (homOfLE (inter_le_comp w θ)).op) ≫ P.presheaf.map (homOfLE h).op).hom
      (c (Prod.fst ∘ (w ∘ θ))) = _
  rw [Scheme.Hom.appLE_map, Scheme.Hom.appLE_map]

lemma restrict_pullFunctions_snd {n q : ℕ} (c : Cochains V (functions πY) n)
    (w : Fin (q + 1) → U.I₀ × V.I₀) (θ : Fin (n + 1) → Fin (q + 1)) {O : P.Opens}
    (h : O ≤ inter (coverOpens (W)) w) (τ : Fin (n + 1) → V.I₀) (hτ : Prod.snd ∘ (w ∘ θ) = τ)
    (e : O ≤ p₂ ⁻¹ᵁ inter (coverOpens V) τ) :
    restrictSectionAlgebra πP h (restrictCochain (functions πP)
      (pullFunctions (U := W) (V := V) p₂ (hP.w.symm.trans hπ) Prod.snd
        (productAffineCover_le_sndPreimage hP U V) n c) w θ) =
      (p₂.appLE (inter (coverOpens V) τ) O e).hom (c τ) := by
  subst hτ
  change ((p₂.appLE (inter (coverOpens V) (Prod.snd ∘ (w ∘ θ))) (inter (coverOpens (W)) (w ∘ θ)) _ ≫
      P.presheaf.map (homOfLE (inter_le_comp w θ)).op) ≫ P.presheaf.map (homOfLE h).op).hom
      (c (Prod.snd ∘ (w ∘ θ))) = _
  rw [Scheme.Hom.appLE_map, Scheme.Hom.appLE_map]

end Pairing

section Functional

variable [IsSeparated πX] [IsSeparated πY]
  (U : Scheme.AffineOpenCover.{u} X) (V : Scheme.AffineOpenCover.{u} Y)
  [Fintype U.I₀] [DecidableEq U.I₀] [Fintype V.I₀] [DecidableEq V.I₀]

local notation "W" => productAffineCover hP U V

/-- A functional on cochains, restricted to the entry of one tuple. -/
abbrev tupleFunctional {Z : Scheme.{u}} {f : Z ⟶ Spec (CommRingCat.of R)}
    (T : Scheme.AffineOpenCover.{u} Z) [DecidableEq T.I₀] {p : ℕ}
    (φ : Module.Dual R (Cochains T (functions f) p)) (σ : Fin (p + 1) → T.I₀) :
    Module.Dual R ((sectionAlgebras f).obj (op (inter (coverOpens T) σ))) :=
  φ ∘ₗ LinearMap.single R (fun σ => (functions f).obj (op (inter (coverOpens T) σ))) σ

lemma sum_tupleFunctional {Z : Scheme.{u}} {f : Z ⟶ Spec (CommRingCat.of R)}
    (T : Scheme.AffineOpenCover.{u} Z) [Fintype T.I₀] [DecidableEq T.I₀] {p : ℕ}
    (φ : Module.Dual R (Cochains T (functions f) p)) (c : Cochains T (functions f) p) :
    ∑ σ, tupleFunctional T φ σ (c σ) = φ c := by
  simp only [tupleFunctional, LinearMap.comp_apply]
  rw [← map_sum]
  exact congrArg φ (Finset.univ_sum_single c)

/-- The pairing of a degree-two function cochain on the product cover with
two functionals on degree-one function cochains of the factors: on each pair
of edges, the Eilenberg–Zilber difference of the two shuffle paths is
contracted against both functionals. -/
def crossPairing (φ : Module.Dual R (Cochains U (functions πX) 1))
    (ψ : Module.Dual R (Cochains V (functions πY) 1)) :
    Module.Dual R (Cochains (W) (functions πP) 2) :=
  ∑ σ : Fin 2 → U.I₀, ∑ τ : Fin 2 → V.I₀,
    tupleFunctional U φ σ ∘ₗ
      slantRight hπ hP (inter (coverOpens U) σ) (inter (coverOpens V) τ)
        (isAffineOpen_inter πX U σ) (isAffineOpen_inter πY V τ) (tupleFunctional V ψ τ) ∘ₗ
      pathDifference hP U V σ τ

lemma crossPairing_apply (φ : Module.Dual R (Cochains U (functions πX) 1))
    (ψ : Module.Dual R (Cochains V (functions πY) 1)) (g : Cochains (W) (functions πP) 2) :
    crossPairing hπ hP U V φ ψ g = ∑ σ : Fin 2 → U.I₀, ∑ τ : Fin 2 → V.I₀,
      tupleFunctional U φ σ
        (slantRight hπ hP (inter (coverOpens U) σ) (inter (coverOpens V) τ)
          (isAffineOpen_inter πX U σ) (isAffineOpen_inter πY V τ) (tupleFunctional V ψ τ)
          (pathDifference hP U V σ τ g)) := by
  simp only [crossPairing, LinearMap.sum_apply, LinearMap.comp_apply]

/-- The vertical edges of a degree-one cochain, contracted in the second factor. -/
def verticalSlant (ψ : Module.Dual R (Cochains V (functions πY) 1))
    (g : Cochains (W) (functions πP) 1) (τ : Fin 2 → V.I₀) : Cochains U (functions πX) 0 :=
  fun σ => slantRight hπ hP (inter (coverOpens U) σ) (inter (coverOpens V) τ)
    (isAffineOpen_inter πX U σ) (isAffineOpen_inter πY V τ) (tupleFunctional V ψ τ)
    (onChart hP U V g σ τ (fun k => (σ 0, τ k)))

/-- The horizontal edges of a degree-one cochain, contracted in the first factor. -/
def horizontalSlant (φ : Module.Dual R (Cochains U (functions πX) 1))
    (g : Cochains (W) (functions πP) 1) (σ : Fin 2 → U.I₀) : Cochains V (functions πY) 0 :=
  fun τ => slantLeft hπ hP (inter (coverOpens U) σ) (inter (coverOpens V) τ)
    (isAffineOpen_inter πX U σ) (isAffineOpen_inter πY V τ) (tupleFunctional U φ σ)
    (onChart hP U V g σ τ (fun k => (σ k, τ 0)))

omit [Fintype U.I₀] [DecidableEq U.I₀] [Fintype V.I₀] in
lemma cechD_verticalSlant (ψ : Module.Dual R (Cochains V (functions πY) 1))
    (g : Cochains (W) (functions πP) 1) (τ : Fin 2 → V.I₀) (σ : Fin 2 → U.I₀) :
    cechD U (functions πX) 0 (verticalSlant hπ hP U V ψ g τ) σ =
      slantRight hπ hP (inter (coverOpens U) σ) (inter (coverOpens V) τ)
        (isAffineOpen_inter πX U σ) (isAffineOpen_inter πY V τ) (tupleFunctional V ψ τ)
        (onChart hP U V g σ τ (fun k => (σ 1, τ k)) -
          onChart hP U V g σ τ (fun k => (σ 0, τ k))) := by
  rw [cechD_zero_apply, map_sub]
  have key : ∀ i : Fin 2, restrictCochain (functions πX) (verticalSlant hπ hP U V ψ g τ) σ
      (vertex i) = slantRight hπ hP (inter (coverOpens U) σ) (inter (coverOpens V) τ)
        (isAffineOpen_inter πX U σ) (isAffineOpen_inter πY V τ) (tupleFunctional V ψ τ)
        (onChart hP U V g σ τ (fun k => (σ i, τ k))) := by
    intro i
    have hle := inter_le_comp (U := coverOpens U) σ (vertex i)
    change restrictSectionAlgebra πX hle (slantRight hπ hP _ _ _ _ _ _) = _
    rw [← slantRight_restrict hπ hP _ _ _ _ _ hle (productChart_mono U V hle le_rfl)]
    exact congrArg _ (onChart_restrict hP U V g (fun k => ((σ ∘ vertex i) 0, τ k))
      (productChart_le_inter hP U V (σ ∘ vertex i) τ _ (fun _ => ⟨0, rfl⟩) (fun j => ⟨j, rfl⟩))
      (productChart_mono U V hle le_rfl))
  rw [key 1, key 0]

omit [Fintype U.I₀] [Fintype V.I₀] [DecidableEq V.I₀] in
lemma cechD_horizontalSlant (φ : Module.Dual R (Cochains U (functions πX) 1))
    (g : Cochains (W) (functions πP) 1) (σ : Fin 2 → U.I₀) (τ : Fin 2 → V.I₀) :
    cechD V (functions πY) 0 (horizontalSlant hπ hP U V φ g σ) τ =
      slantLeft hπ hP (inter (coverOpens U) σ) (inter (coverOpens V) τ)
        (isAffineOpen_inter πX U σ) (isAffineOpen_inter πY V τ) (tupleFunctional U φ σ)
        (onChart hP U V g σ τ (fun k => (σ k, τ 1)) -
          onChart hP U V g σ τ (fun k => (σ k, τ 0))) := by
  rw [cechD_zero_apply, map_sub]
  have key : ∀ i : Fin 2, restrictCochain (functions πY) (horizontalSlant hπ hP U V φ g σ) τ
      (vertex i) = slantLeft hπ hP (inter (coverOpens U) σ) (inter (coverOpens V) τ)
        (isAffineOpen_inter πX U σ) (isAffineOpen_inter πY V τ) (tupleFunctional U φ σ)
        (onChart hP U V g σ τ (fun k => (σ k, τ i))) := by
    intro i
    have hle := inter_le_comp (U := coverOpens V) τ (vertex i)
    change restrictSectionAlgebra πY hle (slantLeft hπ hP _ _ _ _ _ _) = _
    rw [← slantLeft_restrict hπ hP _ _ _ _ _ hle (productChart_mono U V le_rfl hle)]
    exact congrArg _ (onChart_restrict hP U V g (fun k => (σ k, (τ ∘ vertex i) 0))
      (productChart_le_inter hP U V σ (τ ∘ vertex i) _ (fun j => ⟨j, rfl⟩) (fun _ => ⟨0, rfl⟩))
      (productChart_mono U V le_rfl hle))
  rw [key 1, key 0]

/-- The pairing vanishes on coboundaries when both functionals vanish on
coboundaries. -/
theorem crossPairing_cechD (φ : Module.Dual R (Cochains U (functions πX) 1))
    (ψ : Module.Dual R (Cochains V (functions πY) 1))
    (hφ : φ ∘ₗ cechD U (functions πX) 0 = 0) (hψ : ψ ∘ₗ cechD V (functions πY) 0 = 0)
    (g : Cochains (W) (functions πP) 1) :
    crossPairing hπ hP U V φ ψ (cechD (W) (functions πP) 1 g) = 0 := by
  rw [crossPairing_apply]
  have key : ∀ (σ : Fin 2 → U.I₀) (τ : Fin 2 → V.I₀),
      tupleFunctional U φ σ
        (slantRight hπ hP (inter (coverOpens U) σ) (inter (coverOpens V) τ)
          (isAffineOpen_inter πX U σ) (isAffineOpen_inter πY V τ) (tupleFunctional V ψ τ)
          (pathDifference hP U V σ τ (cechD (W) (functions πP) 1 g))) =
        tupleFunctional U φ σ (cechD U (functions πX) 0 (verticalSlant hπ hP U V ψ g τ) σ) -
          tupleFunctional V ψ τ (cechD V (functions πY) 0 (horizontalSlant hπ hP U V φ g σ) τ) := by
    intro σ τ
    rw [pathDifference_cechD, map_sub, map_sub, cechD_verticalSlant, cechD_horizontalSlant]
    congr 1
    exact dual_slantRight hπ hP _ _ _ _ _ _ _
  simp only [key, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun σ τ => tupleFunctional U φ σ
    (cechD U (functions πX) 0 (verticalSlant hπ hP U V ψ g τ) σ))]
  simp only [sum_tupleFunctional]
  have h₁ : ∀ τ, φ (cechD U (functions πX) 0 (verticalSlant hπ hP U V ψ g τ)) = 0 :=
    fun τ => LinearMap.congr_fun hφ _
  have h₂ : ∀ σ, ψ (cechD V (functions πY) 0 (horizontalSlant hπ hP U V φ g σ)) = 0 :=
    fun σ => LinearMap.congr_fun hψ _
  simp only [h₁, h₂, Finset.sum_const_zero, sub_zero]

/-- On the front-back product of two cochains with vanishing diagonal entries
in the first factor, the pairing is the product of the two functionals. -/
theorem crossPairing_crossCochain (φ : Module.Dual R (Cochains U (functions πX) 1))
    (ψ : Module.Dual R (Cochains V (functions πY) 1)) (a : Cochains U (functions πX) 1)
    (b : Cochains V (functions πY) 1) (ha : ∀ i, a (fun _ => i) = 0) :
    crossPairing hπ hP U V φ ψ (crossCochain hπ hP U V a b) = φ a * ψ b := by
  have key : ∀ (σ : Fin 2 → U.I₀) (τ : Fin 2 → V.I₀),
      pathDifference hP U V σ τ (crossCochain hπ hP U V a b) =
        functionsProductEquiv hπ hP (inter (coverOpens U) σ) (inter (coverOpens V) τ)
          (isAffineOpen_inter πX U σ) (isAffineOpen_inter πY V τ) (a σ ⊗ₜ[R] b τ) := by
    intro σ τ
    rw [pathDifference_apply, onChart_eq hP U V _ σ τ _ (productChart_le_pathOne hP U V σ τ),
      onChart_eq hP U V _ σ τ _ (productChart_le_pathTwo hP U V σ τ)]
    unfold crossCochain
    rw [map_mul, map_mul]
    rw [restrict_pullFunctions_fst hπ hP U V a _ _ _ σ
        (funext fun k => by fin_cases k <;> rfl) inf_le_left,
      restrict_pullFunctions_snd hπ hP U V b _ _ _ τ
        (funext fun k => by fin_cases k <;> rfl) inf_le_right,
      restrict_pullFunctions_fst hπ hP U V a _ _ _ (fun _ => σ 0)
        (funext fun k => by fin_cases k <;> rfl)
        (inf_le_left.trans (p₁.preimage_mono (Langlands.Cohomology.Cech.inter_le_apply σ 0 |>.trans
          (le_iInf fun _ => le_rfl)))),
      ha, map_zero, zero_mul, sub_zero, functionsProductEquiv_tmul]
  rw [crossPairing_apply, ← sum_tupleFunctional U φ a, ← sum_tupleFunctional V ψ b,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  rw [key, slantRight_tmul, LinearMap.map_smul, smul_eq_mul, mul_comm]

end Functional

end Langlands.AlgebraicGeometry.AffineCechDeRham
