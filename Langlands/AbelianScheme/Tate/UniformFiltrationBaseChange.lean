import Langlands.AbelianScheme.Tate.PrimeMonodromyBaseChange
import Langlands.AbelianScheme.Tate.SemiabelianPowerWeights
import Langlands.AlgebraicGeometry.FiniteEtale.FieldGaloisSurjectivity

/-! # Transporting a uniform Tate filtration through a pointed morphism -/
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry.FiniteEtale
open scoped Padic

namespace Langlands.AlgebraicGeometry.FiniteEtale

set_option backward.isDefEq.respectTransparency false in
/-- At a point through a field, pushing the Galois action down gives
the inverse loop when the inverse scheme map comes from the field automorphism. -/
theorem fundamentalGroupMap_fieldPointGaloisActionAt_inv
    {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {S : Scheme.{0}}
    (b : Spec (.of L) ⟶ S) (t : Spec (.of Ω) ⟶ Spec (.of L))
    (ht : Spec.algebraMap L Ω ≫ 𝟙 _ = t) (s : Spec (.of Ω) ⟶ S) (h : t ≫ b = s)
    (ft : ∀ Y : Cover _, Finite (Fiber t Y)) (fs : ∀ Y : Cover S, Finite (Fiber s Y))
    (σ : Gal(Ω/L)) {a : Spec (.of Ω) ≅ Spec (.of Ω)} (ha : a.hom ≫ s = s)
    (hσ : Spec.map (CommRingCat.ofHom σ.toRingHom) = a.inv) :
    fundamentalGroupMap b t s h ft fs (fieldPointGaloisActionAt (𝟙 _) ht ft σ) =
      (pointPrecompositionAut ha)⁻¹ := by
  apply fundamentalGroup_ext
  intro Y x
  apply Over.OverMorphism.ext
  rw [fundamentalGroupMap_smul_left, fieldPointGaloisActionAt_smul_left, Category.assoc,
    pullbackFiberEquiv_apply_left_fst, hσ]
  rfl

end Langlands.AlgebraicGeometry.FiniteEtale

namespace Langlands.AbelianScheme.Tate.PrimeAdic

variable {S S' : Scheme.{0}} {Ω : Type} [Field Ω]

/-- Rational prime monodromy as an endomorphism-valued representation. -/
def monodromyEnd (s : Spec (.of Ω) ⟶ S) (fs : ∀ Y : Cover S, Finite (Fiber s Y))
    (htor : TorsionFiniteEtaleStatement.{0}) (B : AbelianScheme S)
    (p : ℕ) [Fact p.Prime] (hu : ∀ n : ℕ, IsUnit ((p ^ n : ℕ) : Γ(S, ⊤))) :
    FundamentalGroup s fs →* Module.End ℚ_[p] (Rational B (Over.mk s) p) where
  toFun g := (rationalMonodromy s fs htor B p hu g).toLinearMap
  map_one' := LinearMap.ext (rationalMonodromyMap_one s fs htor B p hu)
  map_mul' g h := LinearMap.ext (rationalMonodromyMap_mul s fs htor B p hu g h)

set_option maxHeartbeats 650000 in
/-- A filtration after pointed base change descends if the first loop
lifts after a positive power and the second loop lifts directly. -/
theorem hasUniformTateFiltration_of_baseChange (b : S' ⟶ S) (t : Spec (.of Ω) ⟶ S')
    (s : Spec (.of Ω) ⟶ S) (h : t ≫ b = s)
    (ft : ∀ Y : Cover S', Finite (Fiber t Y)) (fs : ∀ Y : Cover S, Finite (Fiber s Y))
    (htor : TorsionFiniteEtaleStatement.{0}) (B : AbelianScheme S) (p : ℕ) [Fact p.Prime]
    (hu : ∀ n : ℕ, IsUnit ((p ^ n : ℕ) : Γ(S, ⊤)))
    (hu' : ∀ n : ℕ, IsUnit ((p ^ n : ℕ) : Γ(S', ⊤)))
    (g k : FundamentalGroup s fs) (g' k' : FundamentalGroup t ft) {q r : ℕ} (hr : 0 < r)
    (hg : fundamentalGroupMap b t s h ft fs g' = g ^ r)
    (hk : fundamentalGroupMap b t s h ft fs k' = k)
    (hf : HasUniformTateFiltration (monodromyEnd t ft htor ((AbelianScheme.baseChange b).obj B) p hu' g')
      (monodromyEnd t ft htor ((AbelianScheme.baseChange b).obj B) p hu' k') (q ^ r)) :
    HasUniformTateFiltration (monodromyEnd s fs htor B p hu g)
      (monodromyEnd s fs htor B p hu k) q := by
  subst s
  let e := rationalBaseChangeMonodromyIntertwiner b t ft fs htor B p hu hu'
  refine hf.of_equiv_pow hr e.val.symm (fun x => ?_) (fun x => ?_)
  · rw [← _root_.map_pow, ← hg]
    apply e.val.injective
    rw [e.val.apply_symm_apply]
    exact ((e.property g' (e.val.symm x)).trans (by rw [e.val.apply_symm_apply]; rfl)).symm
  · rw [← hk]
    apply e.val.injective
    rw [e.val.apply_symm_apply]
    exact ((e.property k' (e.val.symm x)).trans (by rw [e.val.apply_symm_apply]; rfl)).symm

end Langlands.AbelianScheme.Tate.PrimeAdic
