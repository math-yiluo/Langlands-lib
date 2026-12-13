import Langlands.AbelianScheme.Tate.SemiabelianFiniteFieldModels

/-! # Arithmetic Frobenius on the Tate module of a split torus model -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Padic TensorProduct

namespace Langlands.GroupScheme.Tate.PrimeAdic

/-- The rational Tate map induced by raising every point to the same natural power. -/
theorem rationalPointMap_of_pow {S : Scheme.{u}} {G : Grp (Over S)} [IsCommMonObj G.X]
    {T : Over S} (ℓ : ℕ) [Fact ℓ.Prime] (f : (T ⟶ G.X) →* (T ⟶ G.X)) (n : ℕ)
    (hf : ∀ x, f x = x ^ n) (x : Rational G T ℓ) : rationalPointMap ℓ f x = n • x := by
  have h : ∀ y : Integral G T ℓ, pointMap ℓ f y = n • y := by
    intro y
    apply Subtype.ext
    funext j
    apply toSection_injective G T (ℓ ^ j)
    exact hf _
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => erw [map_add, hx, hy, smul_add]
  | tmul r y =>
    rw [rationalPointMap_tmul, h]
    exact map_nsmul (TensorProduct.mk ℤ_[ℓ] ℚ_[ℓ] (Integral G T ℓ) r) n y

variable (F k : Type u) [Field F] [Finite F] [Field k] [Algebra F k]

local notation "b" => Spec.algebraMap F k

/-- Arithmetic Frobenius on the test scheme of points over `k`. -/
def arithmeticFrobeniusTest : CategoryTheory.End (Over.mk b) :=
  letI := Fintype.ofFinite F
  let φ := FiniteField.frobeniusAlgHom F k
  .of <| Over.homMk (U := Over.mk b) (V := Over.mk b) (Spec.map (CommRingCat.ofHom φ.toRingHom)) (by
    change Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ b = b
    rw [Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (RingHom.ext φ.commutes))

theorem arithmeticFrobeniusTest_left :
    ∃ φ : k →+* k, (arithmeticFrobeniusTest F k).asHom.left = Spec.map (CommRingCat.ofHom φ) ∧
      ∀ x, φ x = x ^ Nat.card F := by
  let := Fintype.ofFinite F
  refine ⟨(FiniteField.frobeniusAlgHom F k).toRingHom, rfl, fun x => ?_⟩
  rw [Nat.card_eq_fintype_card]
  rfl

theorem arithmeticFrobeniusTest_pow_left (n : ℕ) :
    ∃ φ : k →+* k, (arithmeticFrobeniusTest F k ^ n).asHom.left = Spec.map (CommRingCat.ofHom φ) ∧
      ∀ x, φ x = x ^ (Nat.card F ^ n) := by
  induction n with
  | zero =>
    refine ⟨RingHom.id _, ?_, by simp⟩
    rw [pow_zero]
    exact (Spec.map_id _).symm
  | succ n ih =>
    obtain ⟨φ, hφ, h⟩ := ih
    obtain ⟨ψ, hψ, h'⟩ := arithmeticFrobeniusTest_left F k
    refine ⟨ψ.comp φ, ?_, fun x => by rw [RingHom.comp_apply, h', h, pow_succ, pow_mul]⟩
    rw [pow_succ]
    change (arithmeticFrobeniusTest F k).asHom.left ≫ (arithmeticFrobeniusTest F k ^ n).asHom.left = _
    rw [hψ, hφ, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

private theorem appTop_pow (x : Γ(Spec (.of k), ⊤)) :
    (arithmeticFrobeniusTest F k).asHom.left.appTop.hom x = x ^ Nat.card F := by
  obtain ⟨φ, hφ, h⟩ := arithmeticFrobeniusTest_left F k
  rw [hφ]
  let e := Scheme.ΓSpecIso (CommRingCat.of k)
  apply (ConcreteCategory.bijective_of_isIso e.hom).injective
  change e.hom.hom ((Spec.map (CommRingCat.ofHom φ)).appTop.hom x) = e.hom.hom (x ^ Nat.card F)
  rw [map_pow]
  exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ)) x).trans (h _)

/-- Arithmetic Frobenius on points of the split torus raises each coordinate to `#F`. -/
theorem precompPoints_arithmeticFrobeniusTest_splitTorus (I : Type u) [Finite I]
    (x : Over.mk b ⟶ (splitTorus (Spec (.of F)) I).X) :
    precompPoints (arithmeticFrobeniusTest F k).asHom (splitTorus (Spec (.of F)) I) x =
      x ^ Nat.card F := by
  apply (splitTorus.pointsEquiv I _).injective
  rw [precompPoints_apply, splitTorus.pointsEquiv_naturality, map_pow]
  funext i
  apply Units.ext
  exact appTop_pow F k _

variable {F k}

/-- Under any identification with a split model the action on the rational Tate
module is multiplication by the cardinality of the model field. -/
theorem modelTateAction_arithmeticFrobeniusTest_splitTorus {I : Type u} [Finite I]
    {X : Grp (Over (Spec (.of k)))} [IsCommMonObj X.X]
    (e : X ≅ (Over.pullback b).mapGrp.obj (splitTorus (Spec (.of F)) I))
    (ℓ : ℕ) [Fact ℓ.Prime] (x : Rational X (Over.mk (𝟙 _)) ℓ) :
    modelTateAction e ℓ (arithmeticFrobeniusTest F k).asHom x = Nat.card F • x := by
  apply rationalPointMap_of_pow
  intro y
  apply (modelPointsEquiv e).injective
  rw [modelPointAction_apply, map_pow]
  exact precompPoints_arithmeticFrobeniusTest_splitTorus F k I _

end Langlands.GroupScheme.Tate.PrimeAdic
