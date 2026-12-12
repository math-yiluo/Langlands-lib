import Langlands.AbelianVariety.FiniteField.StrictLocalFrobenius
import Langlands.Shimura.PEL.HarrisKottwitzCoefficientPointWeight

/-! # A good-reduction comparison for inverse prime Tate monodromy -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped Padic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.AlgebraicGeometry.FiniteEtale

universe u

variable {Ω : Type u} [Field Ω] {S : Scheme.{u}} {s : Spec (.of Ω) ⟶ S}
  {a : Spec (.of Ω) ≅ Spec (.of Ω)}

/-- Every natural power of a point-preserving automorphism preserves the point. -/
theorem pointPrecomposition_pow_fixed (ha : a.hom ≫ s = s) (d : ℕ) :
    (Aut.of a ^ d).asIso.hom ≫ s = s := by
  induction d with
  | zero => simp [Aut.one_asIso]
  | succ d ih =>
    simpa only [pow_succ', Aut.mul_asIso, Iso.trans_hom, Category.assoc, ha] using ih

/-- Precomposition by a natural power induces the corresponding power on the fibre functor. -/
theorem pointPrecompositionAut_pow {hs : ∀ Y : Cover S, Finite (Fiber s Y)}
    (ha : a.hom ≫ s = s) (d : ℕ) (hd : (Aut.of a ^ d).asIso.hom ≫ s = s) :
    pointPrecompositionAut (hs := hs) hd = (pointPrecompositionAut (hs := hs) ha) ^ d := by
  let γ := pointPrecompositionAut (hs := hs) ha
  induction d with
  | zero =>
    apply fundamentalGroup_ext
    intro Y x
    rw [show γ ^ (0 : ℕ) = 1 from pow_zero γ, one_smul]
    apply Over.OverMorphism.ext
    simp only [smul_eq, pointPrecompositionAut_app_left, pow_zero, Aut.one_asIso,
      Iso.refl_hom, Category.id_comp]
  | succ d ih =>
    apply fundamentalGroup_ext
    intro Y x
    rw [show γ ^ (d + 1) = γ ^ d * γ from pow_succ γ d, mul_smul,
      ← ih (pointPrecomposition_pow_fixed ha d)]
    apply Over.OverMorphism.ext
    simp only [smul_eq, pointPrecompositionAut_app_left, pow_succ' (Aut.of a) d,
      Aut.mul_asIso, Iso.trans_hom, Category.assoc, γ]

end Langlands.AlgebraicGeometry.FiniteEtale

namespace Langlands.AbelianScheme.Tate.PrimeAdic

open Langlands.AlgebraicGeometry.FiniteEtale Langlands.AbelianVariety

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω]
  {S : Scheme.{0}} {s : Spec (.of Ω) ⟶ S}
  {a : Spec (.of Ω) ≅ Spec (.of Ω)}
  {p : ℕ} [Fact p.Prime]

local notation "fin" t:max => geometricFiberFinite t
local notation "monodromy[" t "," A "," u "]" =>
  rationalMonodromy t (fin t) torsionFiniteEtale A p u
local notation "loop[" h "]" => pointPrecompositionAut (hs := geometricFiberFinite _) h

private theorem inverseMonodromy_pow (A : AbelianScheme S)
    (hu : ∀ n : ℕ, IsUnit ((p ^ n : ℕ) : Γ(S, ⊤)))
    (ha : a.hom ≫ s = s) (d : ℕ) (hd : (Aut.of a ^ d).asIso.hom ≫ s = s) :
    (monodromy[s, A, hu] loop[ha]⁻¹).toLinearMap ^ d =
      (monodromy[s, A, hu] loop[hd]⁻¹).toLinearMap := by
  let representation := LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
    (rationalMonodromyRepresentation s (fin s) torsionFiniteEtale A p hu)
  change representation loop[ha]⁻¹ ^ d = representation loop[hd]⁻¹
  rw [← map_pow, inv_pow, pointPrecompositionAut_pow ha d hd]

section PointEquality

variable {t₁ t₂ : Spec (.of Ω) ⟶ S} (e : t₁ = t₂)
  (A : AbelianScheme S) (hu : ∀ n : ℕ, IsUnit ((p ^ n : ℕ) : Γ(S, ⊤)))
  (h₁ : a.hom ≫ t₁ = t₁) (h₂ : a.hom ≫ t₂ = t₂)

private def rationalPointChange :
    {E : Rational A (Over.mk t₁) p ≃ₗ[ℚ_[p]] Rational A (Over.mk t₂) p //
      ∀ x, E (monodromy[t₁, A, hu] loop[h₁]⁻¹ x) = monodromy[t₂, A, hu] loop[h₂]⁻¹ (E x)} := by
  subst t₂
  exact ⟨LinearEquiv.refl _ _, fun _ => rfl⟩

end PointEquality

set_option maxHeartbeats 2000000 in
/-- Transport inverse rational Tate monodromy to the reduction of an abelian
model by an isomorphism over the field of definition of the generic point. -/
def rationalGoodReductionIntertwiner
    {S' S₀ : Scheme.{0}} (f : S' ⟶ S) (b : S' ⟶ S₀)
    (t : Spec (.of Ω) ⟶ S') (hts : t ≫ f = s)
    (A : AbelianScheme S) (G : AbelianScheme S₀)
    (e : (AbelianScheme.baseChange f).obj A ≅ (AbelianScheme.baseChange b).obj G)
    (hu : ∀ n : ℕ, IsUnit ((p ^ n : ℕ) : Γ(S, ⊤)))
    (hu₀ : ∀ n : ℕ, IsUnit ((p ^ n : ℕ) : Γ(S₀, ⊤)))
    (ha : a.hom ≫ s = s) (d : ℕ)
    (hat : (Aut.of a ^ d).asIso.hom ≫ t = t)
    (R : Type) [CommRing R] [HenselianLocalRing R] [IsSepClosed (IsLocalRing.ResidueField R)]
    (q : Spec (.of R) ⟶ S₀) (r : Spec (.of Ω) ⟶ Spec (.of R)) (hgen : t ≫ b = r ≫ q)
    (δ : Spec (.of R) ⟶ Spec (.of R)) (hδ : δ ≫ q = q)
    (hδr : (Aut.of a ^ d).asIso.hom ≫ r = r ≫ δ)
    {k : Type} [Field k] [Fintype k] (hp : (p : k) ≠ 0)
    (z : Spec (.of (AlgebraicClosure k)) ⟶ Spec (.of R)) (c : Spec (.of k) ⟶ S₀)
    (hz : z ≫ q = Spec.algebraMap k (AlgebraicClosure k) ≫ c)
    (m : ℕ) (hδz : (specGeometricFrobenius k ^ m).asIso.hom ≫ z = z ≫ δ) :
    {E : Rational A (Over.mk s) p ≃ₗ[ℚ_[p]]
        Rational ((AbelianScheme.baseChange c).obj G) (Scheme.specAlgebraicClosure k) p //
      ∀ x, E (((monodromy[s, A, hu] loop[ha]⁻¹).toLinearMap ^ d) x) =
        (rationalTateFrobenius ((AbelianScheme.baseChange c).obj G) p ^ m) (E x)} := by
  subst s
  let α := (Aut.of a ^ d).asIso
  have haf : α.hom ≫ (t ≫ f) = t ≫ f := pointPrecomposition_pow_fixed ha d
  have hab : α.hom ≫ (t ≫ b) = t ≫ b := by rw [← Category.assoc, hat]
  have har : α.hom ≫ (r ≫ q) = r ≫ q := hgen ▸ hab
  have hut (n : ℕ) : IsUnit ((p ^ n : ℕ) : Γ(S', ⊤)) :=
    by simpa using (hu n).map (f.appTop).hom
  let F := rationalBaseChange f A (Over.mk t) p
  let E := ((rationalFunctor (Over.mk t) p).mapIso e).toLinearEquiv
  let B := rationalBaseChange b G (Over.mk t) p
  let C := rationalPointChange hgen G hu₀ hab har
  let J := rationalStrictLocalFrobeniusIntertwiner R q r z c G p hu₀ hp
    (fin (r ≫ q)) (fin (z ≫ q)) (fin (Spec.algebraMap k (AlgebraicClosure k) ≫ c))
    hz hδ hδr har m hδz
  refine ⟨F.symm.trans (E.trans (B.trans (C.val.trans J.val))), ?_⟩
  intro x
  rw [inverseMonodromy_pow A hu ha d haf]
  change J.val (C.val (B (E (F.symm (monodromy[t ≫ f, A, hu] loop[haf]⁻¹ x))))) = _
  have hx : F.symm (monodromy[t ≫ f, A, hu] loop[haf]⁻¹ x) =
      monodromy[t, (AbelianScheme.baseChange f).obj A, hut] loop[hat]⁻¹ (F.symm x) := by
    apply F.injective
    rw [LinearEquiv.apply_symm_apply]
    have hbase := rationalBaseChange_pointPrecomposition f t (fin t) (fin (t ≫ f))
      torsionFiniteEtale A p hu hut hat haf (-1 : ℤ) (F.symm x)
    rw [zpow_neg_one, zpow_neg_one] at hbase
    change F _ = monodromy[t ≫ f, A, hu] loop[haf]⁻¹ (F (F.symm x)) at hbase
    simpa only [LinearEquiv.apply_symm_apply] using hbase.symm
  rw [hx]
  change J.val (C.val (B (rationalMap (Over.mk t) p e.hom
    (monodromy[t, (AbelianScheme.baseChange f).obj A, hut] loop[hat]⁻¹ (F.symm x))))) = _
  rw [← rationalMonodromy_map t (fin t) torsionFiniteEtale (p := p) hut e.hom,
    ← zpow_neg_one loop[hat],
    rationalBaseChange_pointPrecomposition b t (fin t) (fin (t ≫ b))
      torsionFiniteEtale G p hu₀ hut hat hab,
    zpow_neg_one, C.property, J.property]
  rfl

/-- A good abelian model with the specified geometric Frobenius action and
matching residue cardinality powers gives the finite-field comparison. -/
theorem tateFrobeniusPowerComparison_of_goodReduction
    {S' S₀ : Scheme.{0}} (f : S' ⟶ S) (b : S' ⟶ S₀)
    (t : Spec (.of Ω) ⟶ S') (hts : t ≫ f = s)
    (A : AbelianScheme S) (G : AbelianScheme S₀)
    (e : (AbelianScheme.baseChange f).obj A ≅ (AbelianScheme.baseChange b).obj G)
    (hu : ∀ n : ℕ, IsUnit ((p ^ n : ℕ) : Γ(S, ⊤)))
    (hu₀ : ∀ n : ℕ, IsUnit ((p ^ n : ℕ) : Γ(S₀, ⊤)))
    (ha : a.hom ≫ s = s) (d : ℕ) (hd : 0 < d)
    (hat : (Aut.of a ^ d).asIso.hom ≫ t = t)
    (R : Type) [CommRing R] [HenselianLocalRing R] [IsSepClosed (IsLocalRing.ResidueField R)]
    (q : Spec (.of R) ⟶ S₀) (r : Spec (.of Ω) ⟶ Spec (.of R)) (hgen : t ≫ b = r ≫ q)
    (δ : Spec (.of R) ⟶ Spec (.of R)) (hδ : δ ≫ q = q)
    (hδr : (Aut.of a ^ d).asIso.hom ≫ r = r ≫ δ)
    {k : Type} [Field k] [Fintype k] (hp : (p : k) ≠ 0)
    (z : Spec (.of (AlgebraicClosure k)) ⟶ Spec (.of R)) (c : Spec (.of k) ⟶ S₀)
    (hz : z ≫ q = Spec.algebraMap k (AlgebraicClosure k) ≫ c)
    (m : ℕ) (hm : 0 < m) (hδz : (specGeometricFrobenius k ^ m).asIso.hom ≫ z = z ≫ δ)
    (Q : ℕ) (hcard : Nat.card k ^ m = Q ^ d) :
    TateFrobeniusPowerComparison (ℓ := p) (monodromy[s, A, hu] loop[ha]⁻¹).toLinearMap Q := by
  let J := rationalGoodReductionIntertwiner f b t hts A G e hu hu₀ ha d hat
    R q r hgen δ hδ hδr hp z c hz m hδz
  exact ⟨k, inferInstance, inferInstance, (AbelianScheme.baseChange c).obj G, d, m, hd, hm,
    hcard, J.val, J.property⟩

end Langlands.AbelianScheme.Tate.PrimeAdic
