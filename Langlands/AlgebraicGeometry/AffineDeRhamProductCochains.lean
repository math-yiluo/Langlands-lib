import Langlands.AlgebraicGeometry.AffineDeRhamExteriorPresheaves
import Langlands.AlgebraicGeometry.AffineCoverPreimages
import Langlands.AlgebraicGeometry.AffineDeRhamProductSections
import Langlands.AlgebraicGeometry.CechPullback
import Langlands.Cohomology.CechBicosimplicial
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! # Relative exterior products on independent Čech tuples -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open scoped DirectSum TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option maxRecDepth 1024

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

open Langlands.Algebra Langlands.Cohomology Cech RelativeForms
open Langlands.LinearAlgebra.ExteriorPower (Bidegree)
open Langlands.AlgebraicGeometry.Picard.FieldTwoAxisH1Injectivity (prodOpen)

variable {R : Type u} [CommRing R] {X Y P : Scheme.{u}}
  {πX : X ⟶ Spec (CommRingCat.of R)} {πY : Y ⟶ Spec (CommRingCat.of R)}
  {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {πP : P ⟶ Spec (CommRingCat.of R)}
  (hπ : p₁ ≫ πX = πP) (hP : IsPullback p₁ p₂ πX πY)
  (U : Scheme.AffineOpenCover.{u} X) (V : Scheme.AffineOpenCover.{u} Y)


local notation "U₁" => coverPreimages p₁ U
local notation "V₂" => coverPreimages p₂ V

variable (p₁ p₂) in
/-- The open in the product for an independent pair of tuples is the
product of the two affine intersections in the factors. -/
lemma productInter_eq_prodOpen {p q : ℕ}
    (s : Fin (p + 1) → U.I₀) (t : Fin (q + 1) → V.I₀) :
    productInter U₁ V₂ s t =
      prodOpen p₁ p₂ (inter (coverOpens U) s) (inter (coverOpens V) t) := by
  have equality {Z : Scheme.{u}} (a : P ⟶ Z) {I : Type u} (W : I → Z.Opens)
      {n : ℕ} (v : Fin n → I) :
      inter (fun i => a ⁻¹ᵁ W i) v = a ⁻¹ᵁ inter W v := by
    apply SetLike.ext
    intro z
    change z ∈ inter (fun i => a ⁻¹ᵁ W i) v ↔ z ∈ a ⁻¹ᵁ inter W v
    rw [Cech.mem_inter, Scheme.Hom.mem_preimage, Cech.mem_inter]
    rfl
  change inter U₁ s ⊓ inter V₂ t = _
  rw [equality p₁, equality p₂]

variable [IsSeparated πX] [IsSeparated πY]

private abbrev tupleProduct {p q : ℕ} (s : Fin (p + 1) → U.I₀) (t : Fin (q + 1) → V.I₀)
    (a b : ℕ) :=
  exteriorSectionProduct hπ hP _ _ (isAffineOpen_inter πX U s) (isAffineOpen_inter πY V t) a b

/-- The exterior product of Čech cochains evaluated on each pair of tuples.
Both Čech degrees and both form degrees are retained. -/
def exteriorBiCochainProduct (p q a b : ℕ) :
    Cochains U (exteriorForms πX a) p ⊗[R] Cochains V (exteriorForms πY b) q →ₗ[R]
      BiModuleCochains U₁ V₂ (exteriorForms πP (a + b)) p q :=
  LinearMap.pi fun s => LinearMap.pi fun t =>
    (restrictModule (exteriorForms πP (a + b)) (productInter_eq_prodOpen p₁ p₂ U V s t).le).comp
      ((tupleProduct hπ hP U V s t a b).comp (TensorProduct.map
        (LinearMap.proj (φ := fun i => (exteriorForms πX a).obj (op (inter (coverOpens U) i))) s)
        (LinearMap.proj (φ := fun j => (exteriorForms πY b).obj (op (inter (coverOpens V) j))) t)))

lemma exteriorBiCochainProduct_tmul (p q a b : ℕ)
    (x : Cochains U (exteriorForms πX a) p) (y : Cochains V (exteriorForms πY b) q)
    (s : Fin (p + 1) → U.I₀) (t : Fin (q + 1) → V.I₀) :
    exteriorBiCochainProduct hπ hP U V p q a b (x ⊗ₜ[R] y) s t =
      restrictModule (exteriorForms πP (a + b)) (productInter_eq_prodOpen p₁ p₂ U V s t).le
        (tupleProduct hπ hP U V s t a b (x s ⊗ₜ[R] y t)) := rfl

/-- Restricting the exterior product to any pair of subtuples agrees
with first restricting each factor and then taking the product. -/
lemma exteriorBiCochainProduct_restrict {m n : SimplexCategory × SimplexCategory}
    (θ : m ⟶ n) (a b : ℕ)
    (x : Cochains U (exteriorForms πX a) m.1.len)
    (y : Cochains V (exteriorForms πY b) m.2.len) :
    (productCosimplicial U₁ V₂ (exteriorForms πP (a + b))).map θ
        (exteriorBiCochainProduct hπ hP U V m.1.len m.2.len a b (x ⊗ₜ[R] y)) =
      exteriorBiCochainProduct hπ hP U V n.1.len n.2.len a b
        ((moduleCosimplicial (coverOpens U) (exteriorForms πX a)).map θ.1 x ⊗ₜ[R]
          (moduleCosimplicial (coverOpens V) (exteriorForms πY b)).map θ.2 y) := by
  funext s t
  let s₀ := s ∘ θ.1.toOrderHom
  let t₀ := t ∘ θ.2.toOrderHom
  let WX := inter (coverOpens U) s
  let WY := inter (coverOpens V) t
  let WX₀ := inter (coverOpens U) s₀
  let WY₀ := inter (coverOpens V) t₀
  let hs : WX ≤ WX₀ := Cech.inter_le_comp s θ.1.toOrderHom
  let ht : WY ≤ WY₀ := Cech.inter_le_comp t θ.2.toOrderHom
  let h := inf_le_inf (p₁.preimage_mono hs) (p₂.preimage_mono ht)
  let hpair : productInter U₁ V₂ s t ≤ productInter U₁ V₂ s₀ t₀ :=
    inf_le_inf (Cech.inter_le_comp s θ.1.toOrderHom) (Cech.inter_le_comp t θ.2.toOrderHom)
  let hp := (productInter_eq_prodOpen p₁ p₂ U V s t).le
  let hp₀ := (productInter_eq_prodOpen p₁ p₂ U V s₀ t₀).le
  let F := exteriorForms πP (a + b)
  change restrictModule F hpair
      (exteriorBiCochainProduct hπ hP U V m.1.len m.2.len a b (x ⊗ₜ[R] y) s₀ t₀) = _
  rw [exteriorBiCochainProduct_tmul, exteriorBiCochainProduct_tmul]
  change restrictModule F hpair (restrictModule F hp₀
      (tupleProduct hπ hP U V s₀ t₀ a b (x s₀ ⊗ₜ[R] y t₀))) =
    restrictModule F hp (tupleProduct hπ hP U V s t a b
      (restrictModule (exteriorForms πX a) hs (x s₀) ⊗ₜ[R]
        restrictModule (exteriorForms πY b) ht (y t₀)))
  rw [restrictModule_restrictModule, ← restrictModule_restrictModule F h hp]
  apply congrArg (restrictModule F hp)
  exact LinearMap.congr_fun (exteriorSectionProduct_restrict hπ hP WX₀ WY₀
    (isAffineOpen_inter πX U s₀) (isAffineOpen_inter πY V t₀)
    (isAffineOpen_inter πX U s) (isAffineOpen_inter πY V t) hs ht a b) (x s₀ ⊗ₜ[R] y t₀)

private lemma restrict_exteriorDegreeEquiv {W W' : P.Opens} (hW : W' ≤ W)
    {m n : ℕ} (h : m = n) (x : (exteriorForms πP m).obj (op W)) :
    restrictModule (exteriorForms πP n) hW
        (exteriorDegreeEquiv R ((sectionAlgebras πP).obj (op W)) h x) =
      exteriorDegreeEquiv R ((sectionAlgebras πP).obj (op W')) h
        (restrictModule (exteriorForms πP m) hW x) := by
  subst n
  rfl

/-- The exterior differential of the product cochain is the signed sum
of the products with the exterior differentials of its two inputs. -/
lemma exteriorBiCochainProduct_diff (p q a b : ℕ) (hab : a + b ≤ 2)
    (x : Cochains U (exteriorForms πX a) p) (y : Cochains V (exteriorForms πY b) q)
    (s : Fin (p + 1) → U.I₀) (t : Fin (q + 1) → V.I₀) :
    (exteriorDifferential πP (a + b) hab).app (op (productInter U₁ V₂ s t))
        (exteriorBiCochainProduct hπ hP U V p q a b (x ⊗ₜ[R] y) s t) =
      exteriorDegreeEquiv R ((sectionAlgebras πP).obj (op (productInter U₁ V₂ s t)))
        (Nat.succ_add a b)
        (exteriorBiCochainProduct hπ hP U V p q (a + 1) b
          (cochainMap U (exteriorDifferential πX a (by omega)) p x ⊗ₜ[R] y) s t) +
      (-1 : R) ^ a • (show ExteriorForms R ((sectionAlgebras πP).obj (op (productInter U₁ V₂ s t)))
        (a + b + 1) from exteriorBiCochainProduct hπ hP U V p q a (b + 1)
          (x ⊗ₜ[R] cochainMap V (exteriorDifferential πY b (by omega)) q y) s t) := by
  rw [exteriorBiCochainProduct_tmul, exteriorBiCochainProduct_tmul, exteriorBiCochainProduct_tmul]
  let W := prodOpen p₁ p₂ (inter (coverOpens U) s) (inter (coverOpens V) t)
  let W' := productInter U₁ V₂ s t
  let hW : W' ≤ W := (productInter_eq_prodOpen p₁ p₂ U V s t).le
  let η := exteriorDifferential πP (a + b) hab
  refine (ConcreteCategory.congr_hom (η.naturality (homOfLE hW).op)
    (tupleProduct hπ hP U V s t a b (x s ⊗ₜ[R] y t))).trans ?_
  change restrictModule (exteriorForms πP (a + b + 1)) hW
    (dExterior R ((sectionAlgebras πP).obj (op W)) (a + b) hab
      (tupleProduct hπ hP U V s t a b (x s ⊗ₜ[R] y t))) = _
  rw [dExterior_exteriorSectionProduct, map_add, map_smul, restrict_exteriorDegreeEquiv]
  rfl

private def sumFamilyEquiv {S T : Type u} {B : Type*} [Fintype B] [DecidableEq B]
    (M : S → T → B → Type u) [∀ s t b, AddCommGroup (M s t b)] [∀ s t b, Module R (M s t b)] :
    (⨁ b : B, ∀ s t, M s t b) ≃ₗ[R] ∀ s t, ⨁ b : B, M s t b :=
  (DirectSum.linearEquivFunOnFintype R B (fun b => ∀ s t, M s t b)).trans
    (({ toFun := fun f s t b => f b s t
        invFun := fun f b s t => f s t b
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } : (∀ b s t, M s t b) ≃ₗ[R] ∀ s t b, M s t b).trans
      (LinearEquiv.piCongrRight fun s => LinearEquiv.piCongrRight fun t =>
        (DirectSum.linearEquivFunOnFintype R B (M s t)).symm))

private lemma sumFamilyEquiv_lof {S T : Type u} {B : Type*} [Fintype B] [DecidableEq B]
    (M : S → T → B → Type u) [∀ s t b, AddCommGroup (M s t b)] [∀ s t b, Module R (M s t b)]
    (b : B) (z : ∀ s t, M s t b) (s : S) (t : T) :
    sumFamilyEquiv (R := R) M (DirectSum.lof R B (fun b => ∀ s t, M s t b) b z) s t =
      DirectSum.lof R B (M s t) b (z s t) := by
  apply (DirectSum.linearEquivFunOnFintype R B (M s t)).injective
  simp only [sumFamilyEquiv, LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply,
    LinearEquiv.apply_symm_apply, DirectSum.linearEquivFunOnFintype_lof]
  funext c
  change (Pi.single (M := fun d => ∀ s t, M s t d) b z c) s t = Pi.single b (z s t) c
  by_cases h : b = c
  · subst c
    simp
  · rw [Pi.single_eq_of_ne (Ne.symm h), Pi.single_eq_of_ne (Ne.symm h), Pi.zero_apply, Pi.zero_apply]

private def tupleFormEquiv {p q : ℕ} (s : Fin (p + 1) → U.I₀) (t : Fin (q + 1) → V.I₀) (n : ℕ) :
    ExteriorFormProductPieces R ((sectionAlgebras πX).obj (op (inter (coverOpens U) s)))
      ((sectionAlgebras πY).obj (op (inter (coverOpens V) t))) n ≃ₗ[R]
      (exteriorForms πP n).obj (op (productInter U₁ V₂ s t)) := by
  let e := productInter_eq_prodOpen p₁ p₂ U V s t
  let F := exteriorForms πP n
  let ι : F.obj (op (prodOpen p₁ p₂ (inter (coverOpens U) s) (inter (coverOpens V) t))) ≃ₗ[R]
      F.obj (op (productInter U₁ V₂ s t)) :=
    { restrictModule F e.le with
      invFun := restrictModule F e.ge
      left_inv := fun x =>
        (restrictModule_restrictModule F e.le e.ge x).trans (restrictModule_self F _ x)
      right_inv := fun x =>
        (restrictModule_restrictModule F e.ge e.le x).trans (restrictModule_self F _ x) }
  exact (exteriorFormsProductSections hπ hP _ _
    (isAffineOpen_inter πX U s) (isAffineOpen_inter πY V t) n).trans ι

variable [Finite U.I₀] [Finite V.I₀]

private def tensorCochainFamilies (p q a b : ℕ) :
    Cochains U (exteriorForms πX a) p ⊗[R] Cochains V (exteriorForms πY b) q ≃ₗ[R]
      ∀ (s : Fin (p + 1) → U.I₀) (t : Fin (q + 1) → V.I₀),
        AffineExteriorSections πX (inter (coverOpens U) s) a ⊗[R]
          AffineExteriorSections πY (inter (coverOpens V) t) b := by
  classical
  letI := Fintype.ofFinite U.I₀
  letI := Fintype.ofFinite V.I₀
  let M (s : Fin (p + 1) → U.I₀) := AffineExteriorSections πX (inter (coverOpens U) s) a
  let N (t : Fin (q + 1) → V.I₀) := AffineExteriorSections πY (inter (coverOpens V) t) b
  exact (TensorProduct.piLeft (R := R) (N := ∀ t, N t) M).trans
    (LinearEquiv.piCongrRight fun s => TensorProduct.piRight R R (M s) N)

omit [IsSeparated πX] [IsSeparated πY] in
private lemma tensorCochainFamilies_tmul (p q a b : ℕ)
    (x : Cochains U (exteriorForms πX a) p) (y : Cochains V (exteriorForms πY b) q)
    (s : Fin (p + 1) → U.I₀) (t : Fin (q + 1) → V.I₀) :
    tensorCochainFamilies U V p q a b (x ⊗ₜ[R] y) s t = x s ⊗ₜ[R] y t := rfl

/-- At a fixed form degree, the independent-tuple product cochains are
the sum of tensors of the factor cochains in the corresponding form degrees. -/
def exteriorBiCochainProductEquiv (p q n : ℕ) :
    (⨁ b : Bidegree n, Cochains U (exteriorForms πX b.1.1) p ⊗[R]
      Cochains V (exteriorForms πY b.1.2) q) ≃ₗ[R] BiModuleCochains U₁ V₂ (exteriorForms πP n) p q := by
  classical
  letI : Finite (Bidegree n) := Finite.of_injective
    (fun b : Bidegree n => (⟨b.1.1, by have := b.2; omega⟩ : Fin (n + 1)))
    (fun x y h => by
      have hh : x.1.1 = y.1.1 := congrArg Fin.val h
      have hx := x.2
      have hy := y.2
      exact Subtype.ext (Prod.ext hh (by omega)))
  letI := Fintype.ofFinite (Bidegree n)
  let M (s : Fin (p + 1) → U.I₀) (t : Fin (q + 1) → V.I₀) (b : Bidegree n) :=
    AffineExteriorSections πX (inter (coverOpens U) s) b.1.1 ⊗[R]
      AffineExteriorSections πY (inter (coverOpens V) t) b.1.2
  exact (DirectSum.congrLinearEquiv fun (b : Bidegree n) =>
    tensorCochainFamilies U V p q b.1.1 b.1.2).trans
      ((sumFamilyEquiv M).trans (LinearEquiv.piCongrRight fun (s : Fin (p + 1) → U.I₀) =>
        LinearEquiv.piCongrRight fun (t : Fin (q + 1) → V.I₀) => tupleFormEquiv hπ hP U V s t n))

/-- On a summand of the comparison, the isomorphism is the exterior
product of the two cochains. -/
lemma exteriorBiCochainProductEquiv_lof_tmul (p q a b : ℕ)
    (x : Cochains U (exteriorForms πX a) p) (y : Cochains V (exteriorForms πY b) q) :
    exteriorBiCochainProductEquiv hπ hP U V p q (a + b)
      (DirectSum.lof R (Bidegree (a + b)) (fun c => Cochains U (exteriorForms πX c.1.1) p ⊗[R]
        Cochains V (exteriorForms πY c.1.2) q) ⟨(a, b), rfl⟩ (x ⊗ₜ[R] y)) =
      exteriorBiCochainProduct hπ hP U V p q a b (x ⊗ₜ[R] y) := by
  funext s t
  simp only [exteriorBiCochainProductEquiv, LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply,
    DirectSum.coe_congrLinearEquiv, DirectSum.lmap_lof, LinearEquiv.coe_coe,
    sumFamilyEquiv_lof, tensorCochainFamilies_tmul,
    exteriorBiCochainProduct_tmul]
  rfl

end Langlands.AlgebraicGeometry.AffineCechDeRham
