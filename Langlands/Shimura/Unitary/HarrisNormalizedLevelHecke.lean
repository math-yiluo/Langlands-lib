import Langlands.Shimura.Unitary.HarrisNormalizedLevelCohomology
import Langlands.Shimura.LevelHeckeAlgebra

/-! # Double-coset operators on the normalized adelic level -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace Langlands.Shimura.CentralSimpleUnitaryData

open NumberField _root_.Algebra KottwitzReal
open _root_.CategoryTheory groupCohomology Langlands.Cohomology Langlands.Shimura.LevelHecke
open scoped TensorProduct

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [Ring A] [Algebra F A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [IsScalarTower E F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "σ" => D.rationalInvolution
local notation "Gℚ" => (σ).similitudes
local notation "Gf" => (σ).FiniteAdelicPoints
local notation "G₁" => normOne σ

variable [Module.Finite ℚ A] {K V : Type} [Field K] [AddCommGroup V] [Module K V]

private theorem levelCosetPoint_smul {J : Type} [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
    (U : CompactOpenLevel J) (g : J)
    (u : U.subgroup) (q : HeckeCosets U U g) :
    cosetPoint U U g (u • q) = u.val • cosetPoint U U g q := by
  induction q using QuotientGroup.induction_on with
  | H a =>
    change ((u.val * a.val * g : J) : J ⧸ U.subgroup) =
      ((u.val * (a.val * g) : J) : J ⧸ U.subgroup)
    rw [mul_assoc]

/-- Sum a section over the finite double coset acting on its second argument. -/
def normalizedLevelHecke (U : CompactOpenLevel Gf) (g : Gf) :
    Module.End K (D.NormalizedLevelSet U → V) :=
  LinearMap.pi fun s => Quotient.liftOn' s.2
    (fun x => ∑ q : HeckeCosets U U g, LinearMap.proj (s.1, x • cosetPoint U U g q))
    (fun a b hab => by
      let u : U.subgroup := ⟨a⁻¹ * b, QuotientGroup.leftRel_apply.mp hab⟩
      have hu : b = a * u.val := (mul_inv_cancel_left a b).symm
      rw [hu]
      apply Fintype.sum_equiv (MulAction.toPerm u).symm
      intro q
      rw [mul_smul, ← levelCosetPoint_smul U g u]
      exact congrArg (fun q' =>
        (LinearMap.proj (s.1, a • cosetPoint U U g q') : (D.NormalizedLevelSet U → V) →ₗ[K] V))
        ((MulAction.toPerm u).apply_symm_apply q).symm)

omit [IsScalarTower ℚ F A] [IsScalarTower E F A] in
/-- The double-coset sum on a normalized section evaluated at a representative. -/
theorem normalizedLevelHecke_apply_mk (U : CompactOpenLevel Gf) (g : Gf)
    (f : D.NormalizedLevelSet U → V) (x : G₁ ⧸ D.normalizedUnitaryOpen.toSubgroup) (y : Gf) :
    D.normalizedLevelHecke (K := K) U g f (x, y) =
      ∑ q : HeckeCosets U U g, f (x, y • cosetPoint U U g q) := by
  change (∑ q : HeckeCosets U U g,
    (LinearMap.proj (x, y • cosetPoint U U g q) : (D.NormalizedLevelSet U → V) →ₗ[K] V)) f = _
  rw [LinearMap.sum_apply]
  rfl

/-- The double-coset sum is an intertwiner if transport depends on the real
coordinate alone. -/
def normalizedLevelHeckeHom (U : CompactOpenLevel Gf) (g : Gf)
    (t : OrbitLinearTransport K Gℚ (D.NormalizedLevelSet U) V)
    (ht : ∀ (γ : Gℚ) (x : G₁ ⧸ D.normalizedUnitaryOpen.toSubgroup) (y z : Gf ⧸ U.subgroup),
      t.map γ (x, y) = t.map γ (x, z)) : t.sections ⟶ t.sections :=
  Rep.ofHom ⟨D.normalizedLevelHecke U g, fun γ => by
    apply LinearMap.ext
    intro f
    funext s
    obtain ⟨x, y⟩ := s
    induction y using QuotientGroup.induction_on with
    | H y =>
      let a := D.normalizedRationalDiagonal γ⁻¹
      change D.normalizedLevelHecke U g (t.sections.ρ γ f) (x, ↑y) =
        (t.sections.ρ γ (D.normalizedLevelHecke U g f) : D.NormalizedLevelSet U → V) (x, ↑y)
      rw [D.normalizedLevelHecke_apply_mk, t.sections_apply]
      change ∑ q : HeckeCosets U U g,
          (t.sections.ρ γ f : D.NormalizedLevelSet U → V) (x, y • cosetPoint U U g q) =
        t.map γ (a.1 • x, ↑(a.2 * y)) (D.normalizedLevelHecke U g f (a.1 • x, ↑(a.2 * y)))
      rw [D.normalizedLevelHecke_apply_mk, map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [t.sections_apply]
      change t.map γ (a.1 • x, a.2 • (y • cosetPoint U U g q))
          (f (a.1 • x, a.2 • (y • cosetPoint U U g q))) =
        t.map γ (a.1 • x, ↑(a.2 * y)) (f (a.1 • x, (a.2 * y) • cosetPoint U U g q))
      rw [← mul_smul]
      exact LinearMap.congr_fun (ht γ _ _ _) _⟩

omit [IsScalarTower ℚ F A] [IsScalarTower E F A] in
/-- A pointwise linear map depending on the real coordinate commutes with the
finite double-coset sum. -/
theorem normalizedLevelHecke_pointwise {W : Type} [AddCommGroup W] [Module K W]
    (U : CompactOpenLevel Gf) (g : Gf)
    (b : (G₁ ⧸ D.normalizedUnitaryOpen.toSubgroup) → V →ₗ[K] W)
    (f : D.NormalizedLevelSet U → V) (s : D.NormalizedLevelSet U) :
    D.normalizedLevelHecke (K := K) U g (fun a => b a.1 (f a)) s =
      b s.1 (D.normalizedLevelHecke (K := K) U g f s) := by
  obtain ⟨x, y⟩ := s
  induction y using QuotientGroup.induction_on with
  | H y =>
    rw [D.normalizedLevelHecke_apply_mk, D.normalizedLevelHecke_apply_mk, map_sum]

private def normalizedLevelHeckeRep (U : CompactOpenLevel Gf) (P : Rep K Gℚ) (g : Gf) :
    D.normalizedLevelSections U P ⟶ D.normalizedLevelSections U P :=
  D.normalizedLevelHeckeHom U g (OrbitLinearTransport.constant P.ρ) (fun _ _ _ _ => rfl)

/-- The double-coset operator induced on group cohomology with section coefficients. -/
def normalizedLevelCohomologyHecke (U : CompactOpenLevel Gf) (P : Rep K Gℚ) (q : ℕ) (g : Gf) :
    Module.End K (groupCohomology (D.normalizedLevelSections U P) q) :=
  ((groupCohomology.functor K Gℚ q).map (D.normalizedLevelHeckeRep U P g)).hom

omit [IsScalarTower ℚ F A] [IsScalarTower E F A] in
/-- The cohomology double-coset operators commute with the pointwise scalar comparison. -/
theorem normalizedLevelCohomologyHecke_scalarComparison {L : Type} [Field L] [Algebra K L]
    (U : CompactOpenLevel Gf) (P : Rep K Gℚ) (q : ℕ) (g : Gf) :
    D.normalizedLevelCohomologyHecke U ((repExtendScalars K L Gℚ).obj P) q g ∘ₗ
        OrbitLinearTransport.sectionsScalarComparison L (D.NormalizedLevelSet U) P q =
      OrbitLinearTransport.sectionsScalarComparison L (D.NormalizedLevelSet U) P q ∘ₗ
        (D.normalizedLevelCohomologyHecke U P q g).baseChange L := by
  let B := (repExtendScalars K L Gℚ).obj P
  let a := D.normalizedLevelHeckeRep U P g
  let b := D.normalizedLevelHeckeRep U B g
  let f := OrbitLinearTransport.sectionsScalarUnit L (D.NormalizedLevelSet U) P
  have h : f ≫ (repRestrictScalars K L Gℚ).map b = a ≫ f := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    apply (RestrictScalars.addEquiv K L (D.normalizedLevelSections U B)).injective
    funext s
    obtain ⟨u, y⟩ := s
    induction y using QuotientGroup.induction_on with
    | H y =>
      change D.normalizedLevelHecke (K := L) U g (fun s => (1 : L) ⊗ₜ[K] x s) (u, ↑y) =
        (1 : L) ⊗ₜ[K] D.normalizedLevelHecke (K := K) U g x (u, ↑y)
      rw [D.normalizedLevelHecke_apply_mk, D.normalizedLevelHecke_apply_mk, TensorProduct.tmul_sum]
  exact groupCohomologyScalarComparison_natural f f a b h q

end Langlands.Shimura.CentralSimpleUnitaryData
