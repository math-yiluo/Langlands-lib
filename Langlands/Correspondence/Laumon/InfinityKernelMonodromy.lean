import Langlands.Correspondence.Laumon.InfinityKernelPoint
import Langlands.Correspondence.Laumon.FieldMonodromyArtinSchreier
import Langlands.Correspondence.Laumon.InfinityEndLisseProof
import Langlands.Correspondence.Laumon.FieldMonodromy.GaloisAut

/-!
# The local monodromy at `∞` of the Fourier kernel `Lψ(a x)`

For a finite field `k`, a prime `ℓ ≠ char k`, an additive character `ψ : k → ℚ̄_ℓ` and `a ∈ k`,
the local monodromy `infinityMonodromy k ℓ (fourierFibreKernel k ℓ ψ a) 0` at the end `∞` of the
affine line of the sheaf `Lψ(a x)` is a line on which `τ ∈ Gal(k((1/x))^sep/k((1/x)))` acts by
the value `ψ(−a_τ)` of the Artin–Schreier–Lang character `artinSchreierCharacter k k ψ a`,
where `τ u = u + a_τ` for a root `u` of `u^q − u = a/t`, `t = 1/x`
(`infinityMonodromy_fourierFibreKernel`).

The field-theoretic input is `fieldMonodromy_artinSchreier_of_root`: over a field `K` with
separable closure `Ω`, if the condensed model of a lisse sheaf `G` on `Spec K` is the pullback of
`L_ψ` along the point `f ∈ K` of `𝔸¹_k`, then the stalk of `G` is a line on which every `σ` moving
a root `u₀` of `u^q − u = f` by `c ∈ k` acts by `ψ(−c)`.
-/

noncomputable section

set_option quotPrecheck false

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry AlgebraicGeometry.ProEtale
open scoped CategoryTheory.Obj AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

-- Two global instances of weil-conjectures are not the ones its six operations are stated with:
-- the monoidal structure `sfbRegularAbMonoidal` on abelian sheaves and the derived category
-- instance `CompletedCoefficientPushforward.hasDerived`.
attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

section Root

variable (k : Type u) [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] {K Ω : Type u} [Field K]
  [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

set_option hygiene false in
local notation "𝔸" => AffineSpace PUnit.{u + 1} (Spec (CommRingCat.of k))
set_option hygiene false in
local notation "Λ" => Profinite.padicAlgClRingObj.{u} ℓ

/-- **Monodromy of the pullback of `L_ψ` along a point of `𝔸¹_k` over a field.** Let `G` be a
lisse sheaf on `Spec K` whose condensed model is the pullback of the Artin–Schreier sheaf `L_ψ`
along the point `f ∈ K` of `𝔸¹_k` (over `φ : k →+* K`), and let `u₀ ∈ Ω` be a root of
`u^q − u = f`. Then the stalk of `G` at the geometric point is a line, and every `σ ∈ Gal(Ω/K)`
with `σ u₀ = u₀ + φ c` acts on it as multiplication by `ψ(−c)`. -/
theorem fieldMonodromy_artinSchreier_of_root [Invertible (Fintype.card k : MonObj.Γ Λ)]
    (ψ : AddChar k (PadicAlgCl ℓ)) (G : LisseSheaf ℓ (Spec (.of K))) (h' : Spec (.of K) ⟶ 𝔸)
    (φ : k →+* K) (f : K) (hh' : h' = lineSpecPoint k φ f)
    (α : (adicSheafEquivCondensedMod ℓ (Spec (.of K))).functor.obj G.obj ≅
      (CondensedRing.upperStar Λ h').obj (condensedArtinSchreierSheaf Λ k
        ((Profinite.PadicAlgCl.constRingHom.{u} ℓ).toMonoidHom.compAddChar ψ)))
    (u₀ : Ω) (hu₀ : u₀ ^ Fintype.card k - u₀ = algebraMap K Ω f) :
    Module.finrank (PadicAlgCl ℓ)
        (LisseMonodromy.StalkSpace (fieldGeometricPoint K Ω) G) = 1 ∧
      ∀ (σ : Gal(Ω/K)) (c : k), σ u₀ = u₀ + algebraMap K Ω (φ c) →
        fieldMonodromy ℓ K Ω G σ = ψ (-c) • LinearMap.id := by
  have hw : lineSpecPoint k ((algebraMap K (AlgebraicClosure Ω)).comp φ)
        (algebraMap Ω (AlgebraicClosure Ω) u₀) ≫
          AffineSpace.artinSchreierMap PUnit.{u + 1} (Spec (.of k)) (Fintype.card k) =
      fieldGeometricPoint K Ω ≫ h' := by
    rw [hh', lineSpecPoint_comp_artinSchreierMap, ← map_pow, ← map_sub, hu₀,
      fieldGeometricPoint, Scheme.FiniteEtale.pointOfAlgebra, Category.comp_id,
      specMap_comp_lineSpecPoint, ← IsScalarTower.algebraMap_apply]
  refine ⟨finrank_stalkSpace_artinSchreier k ψ G h' α _ hw, fun σ c hσ =>
    fieldMonodromy_artinSchreier k ψ G h' α _ hw σ c ?_⟩
  rw [lineSpecPoint_comp_artinSchreierTranslation]
  change Spec.map (CommRingCat.ofHom (fieldGaloisLift K Ω σ :
    AlgebraicClosure Ω →+* AlgebraicClosure Ω)) ≫ _ = _
  rw [specMap_comp_lineSpecPoint]
  have h1 : (fieldGaloisLift K Ω σ : AlgebraicClosure Ω →+* AlgebraicClosure Ω).comp
      ((algebraMap K (AlgebraicClosure Ω)).comp φ) = (algebraMap K (AlgebraicClosure Ω)).comp φ := by
    ext c
    exact AlgEquiv.commutes _ _
  rw [h1]
  congr 1
  change fieldGaloisLift K Ω σ (algebraMap Ω (AlgebraicClosure Ω) u₀) = _
  rw [fieldGaloisLift_algebraMap, hσ, map_add, ← IsScalarTower.algebraMap_apply]
  rfl

/-- `fieldMonodromy_artinSchreier_of_root` for a scheme `X` equal to `Spec K`, a sheaf `A` on `X`
equal to `G`, a morphism `h' : X ⟶ 𝔸¹_k` equal to the point `f`, and a character `χ` equal to `ψ`
read in the condensed coefficients. This form is applied with `X` a scheme that is `Spec K` only
up to unfolding, such as the punctured end trait `puncturedEnd k .infinity`. -/
theorem fieldMonodromy_artinSchreier_of_root_of_heq [Invertible (Fintype.card k : MonObj.Γ Λ)]
    (ψ : AddChar k (PadicAlgCl ℓ)) {X : Scheme.{u}} (hX : X = Spec (.of K))
    (G : LisseSheaf ℓ (Spec (.of K))) (A : AdicSheaf ℓ X) (hA : HEq A G.obj) (h' : X ⟶ 𝔸)
    (φ : k →+* K) (f : K) (hh' : HEq h' (lineSpecPoint k φ f))
    (χ : AddChar k (MonObj.Γ Λ))
    (hχ : χ = (Profinite.PadicAlgCl.constRingHom.{u} ℓ).toMonoidHom.compAddChar ψ)
    (α : (adicSheafEquivCondensedMod ℓ X).functor.obj A ≅
      (CondensedRing.upperStar Λ h').obj (condensedArtinSchreierSheaf Λ k χ))
    (u₀ : Ω) (hu₀ : u₀ ^ Fintype.card k - u₀ = algebraMap K Ω f) :
    Module.finrank (PadicAlgCl ℓ)
        (LisseMonodromy.StalkSpace (fieldGeometricPoint K Ω) G) = 1 ∧
      ∀ (σ : Gal(Ω/K)) (c : k), σ u₀ = u₀ + algebraMap K Ω (φ c) →
        fieldMonodromy ℓ K Ω G σ = ψ (-c) • LinearMap.id := by
  subst hX hχ
  obtain rfl := eq_of_heq hA
  exact fieldMonodromy_artinSchreier_of_root k ψ G h' φ f (eq_of_heq hh') α u₀ hu₀

end Root

section Kernel

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

/-- The local monodromy at `∞` of `Lψ(a x)` is the restriction along `completionRestriction k` of
the field monodromy of its (lisse) pullback to the punctured end trait. -/
theorem infinityMonodromy_fourierFibreKernel_eq (ψ : AddChar k (PadicAlgCl ℓ)) (a : k) :
    infinityMonodromy k ℓ (fourierFibreKernel k ℓ ψ a) 0 =
      (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k)
        ⟨_, infinityEndLisse k ℓ (fourierFibreKernel k ℓ ψ a) 0⟩).restrict
        (completionRestriction k) :=
  dite_eq_left (infinityEndLisse k ℓ (fourierFibreKernel k ℓ ψ a) 0)

/-- **Field monodromy of `Lψ(a x)` at `∞`.** The stalk of the pullback of `Lψ(a x)` to the
punctured end trait at `∞` is a line, on which `completionRestriction k τ` acts by `ψ(−a_τ)`. -/
theorem fieldMonodromy_infinityEndSheaf_fourierFibreKernel (ψ : AddChar k (PadicAlgCl ℓ))
    (a : k) :
    Module.finrank (PadicAlgCl ℓ)
        (LisseMonodromy.StalkSpace (fieldGeometricPoint (endField k) (endGenericClosure k))
          (⟨_, infinityEndLisse k ℓ (fourierFibreKernel k ℓ ψ a) 0⟩ :
            LisseSheaf ℓ (Spec (.of (endField k))))) = 1 ∧
      ∀ τ, fieldMonodromy ℓ (endField k) (endGenericClosure k)
          ⟨_, infinityEndLisse k ℓ (fourierFibreKernel k ℓ ψ a) 0⟩ (completionRestriction k τ) =
        ψ (-artinSchreierTranslation k k a τ) • LinearMap.id := by
  obtain ⟨α⟩ := nonempty_infinityEndSheaf_fourierFibreKernel_iso k ℓ ψ a
  obtain ⟨u₀, hu₀, hτ⟩ := exists_endGenericClosure_artinSchreierRoot k a
  let _ : Invertible (Fintype.card k : MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ)) :=
    (isUnit_card_condensed k ℓ).invertible
  obtain ⟨hrank, hmon⟩ := fieldMonodromy_artinSchreier_of_root_of_heq (K := endField k)
    (Ω := endGenericClosure k) k ψ (X := puncturedEnd k .infinity) rfl
    ⟨_, infinityEndLisse k ℓ (fourierFibreKernel k ℓ ψ a) 0⟩ _ HEq.rfl _ (endFieldConstants k) _
    (heq_of_eq (puncturedEndToLine_comp_homOfVector_linearFunction k a)) _ rfl α u₀ hu₀
  exact ⟨hrank, fun τ => hmon _ _ (hτ τ)⟩

/-- A finite representation equal to the restriction along `φ` of a line `V` on which every
`φ h` acts by a scalar `χ h` is a line on which `h` acts by `χ h`. -/
theorem finrank_eq_one_and_apply_of_eq_restrict {E : Type*} [Field E] {G H : Type*} [Monoid G]
    [Monoid H] {V : Type u} [AddCommGroup V] [Module E V] [Module.Finite E V]
    (ρ : Representation E G V) (φ : H →* G) (χ : H → E)
    (A : FiniteRepresentation.{_, _, u} E H)
    (hA : A = FiniteRepresentation.restrict φ (FiniteRepresentation.of ρ))
    (hrank : Module.finrank E V = 1) (hρ : ∀ h, ρ (φ h) = χ h • LinearMap.id) :
    Module.finrank E A = 1 ∧ ∀ h v, A.representation h v = χ h • v := by
  subst hA
  refine ⟨hrank, fun h v => ?_⟩
  change ρ (φ h) v = χ h • v
  rw [hρ h]
  rfl

/-- **The local monodromy at `∞` of `Lψ(a x)`.** It is a line, on which
`τ ∈ Gal(k((1/x))^sep/k((1/x)))` acts by `ψ(−a_τ)`, the value at `τ` of the Artin–Schreier–Lang
character `artinSchreierCharacter k k ψ a` of the equation `u^q − u = a/t`, `t = 1/x`. -/
theorem infinityMonodromy_fourierFibreKernel (ψ : AddChar k (PadicAlgCl ℓ)) (a : k) :
    Module.finrank (PadicAlgCl ℓ) (infinityMonodromy k ℓ (fourierFibreKernel k ℓ ψ a) 0) = 1 ∧
      ∀ τ v, (infinityMonodromy k ℓ (fourierFibreKernel k ℓ ψ a) 0).representation τ v =
        (artinSchreierCharacter k k ψ a τ : PadicAlgCl ℓ) • v := by
  obtain ⟨hrank, hmon⟩ := fieldMonodromy_infinityEndSheaf_fourierFibreKernel k ℓ ψ a
  exact finrank_eq_one_and_apply_of_eq_restrict _ _
    (fun τ => (artinSchreierCharacter k k ψ a τ : PadicAlgCl ℓ)) _
    (infinityMonodromy_fourierFibreKernel_eq k ℓ ψ a) hrank fun τ => hmon τ

end Kernel

end Langlands.Henniart.Laumon
