import Langlands.AbelianVariety.FiniteField.RationalTateIntertwinerTransport
import Langlands.AbelianScheme.VirtualFrobeniusFiniteModel
import Langlands.AbelianScheme.ProductAbelianScheme
import Langlands.GroupScheme.Torus.InducedProducts

/-! # Mixed virtual Frobenius intertwiners on Tate modules -/

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
noncomputable section

namespace Langlands.AbelianScheme

open Tate.PrimeAdic AbelianVariety

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem twist_sum {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] (G : C ⥤ D) [G.Additive] (F : D ⥤ D) [F.Additive]
    {A B P : C} (i : A ⟶ P) (j : B ⟶ P) (a : P ⟶ A) (b : P ⟶ B)
    (hia : i ≫ a = 𝟙 A) (hib : i ≫ b = 0) (hja : j ≫ a = 0) (hjb : j ≫ b = 𝟙 B)
    (ht : a ≫ i + b ≫ j = 𝟙 P)
    (u : F.obj (G.obj A) ≅ G.obj A) (v : F.obj (G.obj B) ≅ G.obj B) :
    ∃ w : F.obj (G.obj P) ≅ G.obj P,
      w.hom ≫ G.map a = F.map (G.map a) ≫ u.hom ∧
      F.map (G.map j) ≫ w.hom = v.hom ≫ G.map j := by
  let f := F.map (G.map a) ≫ u.hom ≫ G.map i + F.map (G.map b) ≫ v.hom ≫ G.map j
  let g := G.map a ≫ u.inv ≫ F.map (G.map i) + G.map b ≫ v.inv ≫ F.map (G.map j)
  have h₁ : f ≫ G.map a = F.map (G.map a) ≫ u.hom := by
    simp [f, ← G.map_comp, hia, hja]
  have h₂ : f ≫ G.map b = F.map (G.map b) ≫ v.hom := by
    simp [f, ← G.map_comp, hib, hjb]
  have h₃ : F.map (G.map i) ≫ f = u.hom ≫ G.map i := by
    simp [f, ← Category.assoc, ← F.map_comp, ← G.map_comp, hia, hib]
  have h₄ : F.map (G.map j) ≫ f = v.hom ≫ G.map j := by
    simp [f, ← Category.assoc, ← F.map_comp, ← G.map_comp, hja, hjb]
  refine ⟨⟨f, g, ?_, ?_⟩, h₁, h₄⟩
  · dsimp only [g]
    rw [Preadditive.comp_add, ← Category.assoc, h₁, ← Category.assoc f, h₂]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← F.map_comp, ← G.map_comp,
      ← F.map_add, ← G.map_add, ht]
    rw [G.map_id, F.map_id]
  · dsimp only [g]
    rw [Preadditive.add_comp]
    simp only [Category.assoc, h₃, h₄, Iso.inv_hom_id_assoc, ← G.map_comp, ← G.map_add,
      ht]
    rw [G.map_id]

section Product

variable {S : Scheme} {A B : AbelianScheme S} (T : Over S) (ℓ : ℕ) [Fact ℓ.Prime]
variable {p : ℕ} [Fact p.Prime] {φ : S ⟶ S} (hS : (p : Γ(S, ⊤)) = 0) (m : ℕ)
  (hφ : φ = S.iterateFrobenius Fact.out hS m)

local notation "loc" => CoefficientExtension.of (R := PrimeLocalIntegers p)
local notation "G" => CoefficientExtension.inclusion (PrimeLocalIntegers p) (C := AbelianScheme S)
local notation "Φ" X:max u:max => endPToEnd0 p X (virtualFrobeniusP φ hS m hφ u)
local notation "ρ" => rationalMap T ℓ
local notation "τ" => rationalEndAction T ℓ

private theorem virtual_naturality (u : loc ((baseChange φ).obj A) ≅ loc A)
    (v : loc ((baseChange φ).obj B) ≅ loc B) (f : A ⟶ B)
    (hf : (primeToPBaseChange p φ).map ((G).map f) ≫ v.hom = u.hom ≫ (G).map f)
    (x : Rational A T ℓ) :
    ρ f (τ A (Φ A u) x) = τ B (Φ B v) (ρ f x) := by
  let r := fun X => homToHomP p (relativeFrobenius Fact.out hS m hφ X)
  have hn : (G).map f ≫ r B = r A ≫ (primeToPBaseChange p φ).map ((G).map f) :=
    relativeFrobenius_naturalityP Fact.out hS m hφ p (homToHomP p f)
  have h : (r A ≫ u.hom) ≫ (G).map f = (G).map f ≫ r B ≫ v.hom := by
    rw [Category.assoc, ← hf, ← Category.assoc ((G).map f), hn, Category.assoc]
  change compP p A A B (virtualFrobeniusP φ hS m hφ u).asHom (homToHomP p f) =
    compP p A B B (homToHomP p f) (virtualFrobeniusP φ hS m hφ v).asHom at h
  have h₀ := congrArg (homPToHom0 p A B) h
  rw [homPToHom0_compP, homPToHom0_compP, homPToHom0_homToHomP] at h₀
  change Rationalization.comp A A B (Φ A u).asHom (Rationalization.ofHom f) =
    Rationalization.comp A B B (Rationalization.ofHom f) (Φ B v).asHom at h₀
  have ht := congrArg (rationalHomMap T ℓ) h₀
  rw [rationalHomMap_comp, rationalHomMap_comp, rationalHomMap_ofHom] at ht
  exact LinearMap.congr_fun ht x

private theorem restrict_range {P : AbelianScheme S} (i : A ⟶ P) (b : P ⟶ B)
    (y : ℚ_[ℓ] ⊗[ℚ] Hom0 P P) :
    (ρ b).comp ((extendRationalTateHomMapAt P P ℓ T y).comp (ρ i)) ∈
      (extendRationalTateHomMapAt A B ℓ T).range := by
  induction y using TensorProduct.inductionOn with
  | tmul c f =>
    refine ⟨c ⊗ₜ[ℚ] comp0 A P B (comp0 A P P (homToHom0 i) f) (homToHom0 b), ?_⟩
    change c • rationalHomMap T ℓ (Rationalization.comp A P B (Rationalization.comp A P P
        (Rationalization.ofHom i) f) (Rationalization.ofHom b)) =
      (ρ b).comp ((c • rationalHomMap T ℓ f).comp (ρ i))
    rw [rationalHomMap_comp, rationalHomMap_comp, rationalHomMap_ofHom, rationalHomMap_ofHom,
      LinearMap.smul_comp, LinearMap.comp_smul]
  | add y z hy hz =>
    rw [_root_.map_add, LinearMap.add_comp, LinearMap.comp_add]
    exact add_mem hy hz

/-- Apply Tate surjectivity for the centralizer on the product to its off-diagonal block. -/
theorem virtualFrobenius_intertwiners_le_range_of_centralizers (u : loc ((baseChange φ).obj A) ≅ loc A)
    (v : loc ((baseChange φ).obj B) ≅ loc B)
    (hc : ∀ (P : AbelianScheme S) (w : loc ((baseChange φ).obj P) ≅ loc P),
      linearIntertwiners (τ P (Φ P w)) (τ P (Φ P w)) ≤
        (extendRationalTateHomMapAt P P ℓ T).range) :
    linearIntertwiners (τ A (Φ A u)) (τ B (Φ B v)) ≤
      (extendRationalTateHomMapAt A B ℓ T).range := by
  let P := prod A B
  let i : A ⟶ P := CommGroupScheme.prodInl A.toCommGroupScheme B.toCommGroupScheme
  let j : B ⟶ P := CommGroupScheme.prodInr A.toCommGroupScheme B.toCommGroupScheme
  let a : P ⟶ A := CommGroupScheme.prodFst A.toCommGroupScheme B.toCommGroupScheme
  let b : P ⟶ B := CommGroupScheme.prodSnd A.toCommGroupScheme B.toCommGroupScheme
  have hia : i ≫ a = 𝟙 A := CommGroupScheme.prodInl_fst A.toCommGroupScheme B.toCommGroupScheme
  have hjb : j ≫ b = 𝟙 B := CommGroupScheme.prodInr_snd A.toCommGroupScheme B.toCommGroupScheme
  obtain ⟨w, hw, hw'⟩ := twist_sum (G) (primeToPBaseChange p φ) i j a b hia
    (CommGroupScheme.prodInl_snd A.toCommGroupScheme B.toCommGroupScheme)
    (CommGroupScheme.prodInr_fst A.toCommGroupScheme B.toCommGroupScheme) hjb
    (CommGroupScheme.prod_decomposition A.toCommGroupScheme B.toCommGroupScheme) u v
  intro f hf
  let g := (ρ j).comp (f.comp (ρ a))
  have hg : g ∈ linearIntertwiners (τ P (Φ P w)) (τ P (Φ P w)) := by
    apply mem_linearIntertwiners_iff.mpr
    intro x
    change ρ j (f (ρ a (τ P (Φ P w) x))) = τ P (Φ P w) (ρ j (f (ρ a x)))
    rw [virtual_naturality (A := P) (B := A) T ℓ hS m hφ w u a hw.symm, mem_linearIntertwiners_iff.mp hf,
      virtual_naturality (A := B) (B := P) T ℓ hS m hφ v w j hw']
  obtain ⟨z, hz⟩ := hc P w hg
  have hr := restrict_range T ℓ i b z
  rw [hz] at hr
  have he : (ρ b).comp (g.comp (ρ i)) = f := by
    unfold g
    rw [← LinearMap.comp_assoc, ← LinearMap.comp_assoc, ← rationalMap_comp, hjb, rationalMap_id,
      LinearMap.id_comp, LinearMap.comp_assoc, ← rationalMap_comp, hia, rationalMap_id,
      LinearMap.comp_id]
  exact he ▸ hr

end Product

end Langlands.AbelianScheme
