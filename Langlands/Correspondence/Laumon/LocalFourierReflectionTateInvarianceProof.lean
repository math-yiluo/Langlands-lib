import Langlands.Correspondence.Laumon.LocalFourierReflectionTateInvariance
import Langlands.Correspondence.Laumon.EndTateLineMonodromy
import Langlands.Correspondence.Laumon.LaurentSeriesReflection
import Langlands.Correspondence.Laumon.FieldLisseMorphisms
import Langlands.Correspondence.Laumon.SlopeInvariance
import Langlands.Correspondence.Laumon.SlopeLineTwist
import Langlands.Correspondence.Laumon.CompletionSwanTransport

/-!
# The reflected Tate twist keeps the local invariants

Proof of `LocalFourierReflectionTateInvarianceStatement` (Laumon 1987, (2.1.2.4)–(2.1.2.5)).
The stalk of `a^*W(1)` is identified with the stalk of `W` (`reflectionTateStalkEquiv`),
naturally in `W`, so that `g` acts on the first as `χ(g)` times the action of `ρ⁻¹ g ρ` on the
second, where `χ` is the character of the Tate line and `ρ` the reflection of the separable
closure. Full faithfulness follows from that of the monodromy functor, the rank from the
identification of stalks, and the slopes from invariance under twists trivial on wild inertia
and under transport by the reflection of `k((t))`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

open scoped TensorProduct
open Langlands.Ramification.Local

section TensorLine

variable (ℓ : ℕ) [Fact ℓ.Prime] {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω]

local notation "E" => PadicAlgCl ℓ

/-- The monodromy representation acts by `fieldMonodromy`. -/
theorem fieldMonodromyRepresentation_representation_apply [IsSepClosure K Ω]
    (G : ProEtale.LisseSheaf ℓ (Spec (.of K))) (g : Gal(Ω/K))
    (v : ProEtale.LisseMonodromy.StalkSpace (fieldGeometricPoint K Ω) G) :
    (fieldMonodromyRepresentation ℓ K Ω G).representation g v = fieldMonodromy ℓ K Ω G g v := by
  unfold fieldMonodromyRepresentation
  rfl

/-- The stalk of `G ⊗ H` for a lisse sheaf `H` with a trivialized stalk `b`: the inverse of the
comparison `fieldTensorStalkMap` followed by `x ⊗ v ↦ b(v) x`. -/
def tensorLineStalkEquiv (G H : ProEtale.LisseSheaf ℓ (Spec (.of K)))
    (b : ProEtale.LisseMonodromy.StalkSpace (fieldGeometricPoint K Ω) H ≃ₗ[E] E) :
    ProEtale.LisseMonodromy.StalkSpace (fieldGeometricPoint K Ω) (fieldLisseTensor ℓ G H) ≃ₗ[E]
      ProEtale.LisseMonodromy.StalkSpace (fieldGeometricPoint K Ω) G :=
  (LinearEquiv.ofBijective (fieldTensorStalkMap (Ω := Ω) ℓ G H)
      (fieldTensorStalkMap_bijective (Ω := Ω) ℓ G H)).symm.trans
    ((TensorProduct.congr (LinearEquiv.refl E _) b).trans (TensorProduct.rid E _))

theorem tensorLineStalkEquiv_fieldTensorStalkMap (G H : ProEtale.LisseSheaf ℓ (Spec (.of K)))
    (b : ProEtale.LisseMonodromy.StalkSpace (fieldGeometricPoint K Ω) H ≃ₗ[E] E)
    (y : ProEtale.LisseMonodromy.StalkSpace (fieldGeometricPoint K Ω) G ⊗[E]
      ProEtale.LisseMonodromy.StalkSpace (fieldGeometricPoint K Ω) H) :
    tensorLineStalkEquiv ℓ G H b (fieldTensorStalkMap ℓ G H y) =
      TensorProduct.rid E _ (TensorProduct.congr (LinearEquiv.refl E _) b y) :=
  congrArg ((TensorProduct.congr (LinearEquiv.refl E _) b).trans (TensorProduct.rid E _))
    ((LinearEquiv.ofBijective _ (fieldTensorStalkMap_bijective (Ω := Ω) ℓ G H)).symm_apply_apply y)

/-- On the stalk of `G ⊗ H`, where `H` has scalar monodromy `χ`, an automorphism `g` acts as
`χ(g)` times its action on the stalk of `G`. -/
theorem tensorLineStalkEquiv_fieldMonodromy [IsSepClosure K Ω]
    (G H : ProEtale.LisseSheaf ℓ (Spec (.of K)))
    (b : ProEtale.LisseMonodromy.StalkSpace (fieldGeometricPoint K Ω) H ≃ₗ[E] E)
    (χ : Gal(Ω/K) →* Eˣ) (hχ : ∀ g v, fieldMonodromy ℓ K Ω H g v = (χ g : E) • v)
    (g : Gal(Ω/K))
    (x : ProEtale.LisseMonodromy.StalkSpace (fieldGeometricPoint K Ω) (fieldLisseTensor ℓ G H)) :
    tensorLineStalkEquiv ℓ G H b (fieldMonodromy ℓ K Ω (fieldLisseTensor ℓ G H) g x) =
      (χ g : E) • fieldMonodromy ℓ K Ω G g (tensorLineStalkEquiv ℓ G H b x) := by
  obtain ⟨y, rfl⟩ := (fieldTensorStalkMap_bijective (Ω := Ω) ℓ G H).2 x
  refine (congrArg (tensorLineStalkEquiv ℓ G H b)
    (fieldTensorStalkMap_fieldMonodromy ℓ G H g y)).trans ?_
  rw [tensorLineStalkEquiv_fieldTensorStalkMap, tensorLineStalkEquiv_fieldTensorStalkMap]
  induction y with
  | tmul a v =>
    rw [Representation.tprod_apply, TensorProduct.map_tmul, TensorProduct.congr_tmul,
      TensorProduct.congr_tmul, TensorProduct.rid_tmul, TensorProduct.rid_tmul,
      LinearEquiv.refl_apply, LinearEquiv.refl_apply, hχ, map_smul, smul_eq_mul, mul_smul,
      map_smul]
  | add y z hy hz => simp only [map_add, smul_add, hy, hz]

/-- Naturality of the tensor comparison in the first factor: for `a : G ⟶ G'`, the stalk map of
`a ⊗ 𝟙 H : G ⊗ H ⟶ G' ⊗ H` corresponds, under `fieldTensorStalkMap`, to the tensor product of
the stalk map of `a` with the identity of the stalk of `H`. -/
theorem lisseStalkMap_tensorLeft_fieldTensorStalkMap {G G' : ProEtale.LisseSheaf ℓ (Spec (.of K))}
    (H : ProEtale.LisseSheaf ℓ (Spec (.of K))) (a : G ⟶ G')
    (y : ProEtale.LisseMonodromy.StalkSpace (fieldGeometricPoint K Ω) G ⊗[E]
      ProEtale.LisseMonodromy.StalkSpace (fieldGeometricPoint K Ω) H) :
    lisseStalkMap ℓ K Ω
        (ObjectProperty.homMk ((CategoryTheory.Mod.tensorLeft H.obj).map a.hom) :
          fieldLisseTensor ℓ G H ⟶ fieldLisseTensor ℓ G' H) (fieldTensorStalkMap ℓ G H y) =
      fieldTensorStalkMap ℓ G' H (TensorProduct.map (lisseStalkMap ℓ K Ω a) LinearMap.id y) := by
  have h := fieldTensorStalkMap_naturality (Ω := Ω) ℓ a (𝟙 H) y
  simp only [ObjectProperty.FullSubcategory.id_hom, CategoryTheory.Mod.tensorLeftMap_id,
    NatTrans.id_app, Category.comp_id, fieldLisseStalkMap_id] at h
  exact h

/-- The identification of stalks is natural in the first factor. -/
theorem tensorLineStalkEquiv_naturality {G G' : ProEtale.LisseSheaf ℓ (Spec (.of K))}
    (H : ProEtale.LisseSheaf ℓ (Spec (.of K)))
    (b : ProEtale.LisseMonodromy.StalkSpace (fieldGeometricPoint K Ω) H ≃ₗ[E] E) (a : G ⟶ G')
    (x : ProEtale.LisseMonodromy.StalkSpace (fieldGeometricPoint K Ω) (fieldLisseTensor ℓ G H)) :
    tensorLineStalkEquiv ℓ G' H b (lisseStalkMap ℓ K Ω
        (ObjectProperty.homMk ((CategoryTheory.Mod.tensorLeft H.obj).map a.hom) :
          fieldLisseTensor ℓ G H ⟶ fieldLisseTensor ℓ G' H) x) =
      lisseStalkMap ℓ K Ω a (tensorLineStalkEquiv ℓ G H b x) := by
  obtain ⟨y, rfl⟩ := (fieldTensorStalkMap_bijective (Ω := Ω) ℓ G H).2 x
  rw [lisseStalkMap_tensorLeft_fieldTensorStalkMap, tensorLineStalkEquiv_fieldTensorStalkMap,
    tensorLineStalkEquiv_fieldTensorStalkMap]
  induction y with
  | tmul a' v =>
    rw [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.congr_tmul,
      TensorProduct.congr_tmul, TensorProduct.rid_tmul, TensorProduct.rid_tmul,
      LinearEquiv.refl_apply, LinearEquiv.refl_apply, map_smul]
  | add y z hy hz => simp only [map_add, hy, hz]

end TensorLine

section RepresentationApply

variable {L : Type} [Field L] {G H : Type u} [Group G] [Group H]

/-- A linear equivalence `Θ : A ≃ B` with `Θ (A (φ h) x) = χ(h) • B (ψ₁ (ψ₂ h)) (Θ x)` is an
equivalence of the restriction of `A` along `φ` with the twist by `χ` of the restriction of `B`
along `ψ₁` and then `ψ₂`. -/
def restrictTwistEquivOfLinearEquiv {A B : FiniteRepresentation.{0, u, u + 1} L G}
    (φ ψ₁ : H →* G) (ψ₂ : H →* H) (χ : H →* Lˣ) (Θ : A ≃ₗ[L] B)
    (hΘ : ∀ h x, Θ (A.representation (φ h) x) =
      (χ h : L) • B.representation (ψ₁ (ψ₂ h)) (Θ x)) :
    FiniteRepresentation.Equiv (A.restrict φ)
      (FiniteRepresentation.twist χ ((B.restrict ψ₁).restrict ψ₂)) :=
  Representation.Equiv.mk Θ fun h => LinearMap.ext fun x => hΘ h x

end RepresentationApply

section ConjIntertwining

variable {R S S' V V' : Type*} [Field R] [AddCommGroup S] [Module R S] [AddCommGroup S']
  [Module R S'] [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V']

/-- If `Θ` and `Θ'` turn `ρ` and `ρ'` into `c • ψ` and `c • ψ'` for one nonzero scalar `c`, then
`Θ' ∘ F ∘ Θ⁻¹` turns `ψ` into `ψ'` for every `F` turning `ρ` into `ρ'`. -/
theorem conj_intertwining_of_smul (Θ : S ≃ₗ[R] V) (Θ' : S' ≃ₗ[R] V') (F : S →ₗ[R] S')
    (ρ : S →ₗ[R] S) (ρ' : S' →ₗ[R] S') (ψ : V →ₗ[R] V) (ψ' : V' →ₗ[R] V') {c : R} (hc : c ≠ 0)
    (hF : ∀ x, F (ρ x) = ρ' (F x)) (hΘ : ∀ x, Θ (ρ x) = c • ψ (Θ x))
    (hΘ' : ∀ x, Θ' (ρ' x) = c • ψ' (Θ' x)) (y : V) :
    Θ' (F (Θ.symm (ψ y))) = ψ' (Θ' (F (Θ.symm y))) := by
  obtain ⟨x, rfl⟩ := Θ.surjective y
  have h : ψ (Θ x) = c⁻¹ • Θ (ρ x) := by rw [hΘ, inv_smul_smul₀ hc]
  simp only [h, map_smul, LinearEquiv.symm_apply_apply, hF, hΘ', inv_smul_smul₀ hc]

end ConjIntertwining

section ReflectionTate

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

variable (k : Type u) [Field k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)] (e : FourierEnd)

local notation "E" => PadicAlgCl ℓ
local notation "K" => endField k
local notation "ΩK" => endGenericClosure k
local notation "X" => LaurentSeries k
local notation "ΩX" => SeparableClosure (LaurentSeries k)
local notation "Stalk" => ProEtale.LisseMonodromy.StalkSpace (fieldGeometricPoint K ΩK)

/-- Conjugation `σ ↦ ρ σ ρ⁻¹` by the reflection `ρ = endClosureReflection k` on the absolute
Galois group of the end field. -/
abbrev endReflectionConj : Gal(ΩK/K) ≃* Gal(ΩK/K) :=
  semilinearAutCongr (endFieldReflection k) (endClosureReflection k)
    (endClosureReflection_algebraMap k)

/-- Conjugation `σ ↦ ρ̂ σ ρ̂⁻¹` by the reflection `ρ̂ = laurentClosureReflection k` on the
absolute Galois group of `k((t))`. -/
abbrev laurentReflectionConj : Gal(ΩX/X) ≃* Gal(ΩX/X) :=
  semilinearAutCongr (laurentReflection k) (laurentClosureReflection k)
    (laurentClosureReflection_algebraMap k)

theorem endReflectionConj_symm_completionRestriction (σ : Gal(ΩX/X)) :
    (endReflectionConj k).symm (completionRestriction k σ) =
      completionRestriction k ((laurentReflectionConj k).symm σ) := by
  rw [MulEquiv.symm_apply_eq]
  exact (congrArg (completionRestriction k)
    ((laurentReflectionConj k).apply_symm_apply σ)).symm.trans
    (completionRestriction_semilinearAutCongr k _)

theorem endClosureReflection_toRingHom_algebraMap (x : K) :
    (endClosureReflection k).toRingHom (algebraMap K ΩK x) =
      algebraMap K ΩK ((endFieldReflection k).toRingHom x) :=
  endClosureReflection_algebraMap k x

/-- The comparison of the stalks of `W` and `a^*W` along the reflection
(`fieldMonodromyPullback`). -/
def endReflectionPullback (W : LocalFourierEndLisse k ℓ e) :
    Stalk W ≃ₗ[E] Stalk (W.upperStar ℓ (puncturedEndReflection k e)) :=
  fieldMonodromyPullback (endFieldReflection k).toRingHom (endClosureReflection k).toRingHom
    (endClosureReflection_toRingHom_algebraMap k) W

omit [Fact (ringChar k ≠ ℓ)] in
/-- The comparison with the stalk of `a^*W` turns the action of `ρ⁻¹ g ρ` into that of `g`. -/
theorem endReflectionPullback_monodromy (W : LocalFourierEndLisse k ℓ e) (g : Gal(ΩK/K))
    (v : Stalk W) :
    endReflectionPullback k ℓ e W (fieldMonodromy ℓ K ΩK W ((endReflectionConj k).symm g) v) =
      fieldMonodromy ℓ K ΩK (W.upperStar ℓ (puncturedEndReflection k e)) g
        (endReflectionPullback k ℓ e W v) :=
  fieldMonodromyPullback_commutes (endFieldReflection k).toRingHom
    (endClosureReflection k).toRingHom (endClosureReflection_toRingHom_algebraMap k) W _ g
    (fun x => by
      change endClosureReflection k ((endReflectionConj k).symm g x) =
        g (endClosureReflection k x)
      calc endClosureReflection k ((endReflectionConj k).symm g x)
          = endReflectionConj k ((endReflectionConj k).symm g) (endClosureReflection k x) := by
            rw [semilinearAutCongr_apply, RingEquiv.symm_apply_apply]
        _ = g (endClosureReflection k x) := by rw [MulEquiv.apply_symm_apply]) v

omit [Fact (ringChar k ≠ ℓ)] in
/-- The comparison with the stalk of `a^*W` is natural in `W`. -/
theorem endReflectionPullback_naturality {W W' : LocalFourierEndLisse k ℓ e} (g : W ⟶ W')
    (v : Stalk W) :
    endReflectionPullback k ℓ e W' (lisseStalkMap ℓ K ΩK g v) =
      lisseStalkMap ℓ K ΩK (ObjectProperty.homMk
          ((ProEtale.adicUpperStar ℓ (puncturedEndReflection k e)).map g.hom) :
          W.upperStar ℓ (puncturedEndReflection k e) ⟶ W'.upperStar ℓ (puncturedEndReflection k e))
        (endReflectionPullback k ℓ e W v) :=
  fieldMonodromyPullback_naturality (endFieldReflection k).toRingHom
    (endClosureReflection k).toRingHom (endClosureReflection_toRingHom_algebraMap k) g v

/-- A trivialization of the stalk of the Tate line of the punctured end, a line by
`localFourierEndTateLine_rank`. -/
def endTateLineTrivialization :
    (fieldMonodromyRepresentation ℓ K ΩK (localFourierEndTateLine (k := k) ℓ e)) ≃ₗ[E] E :=
  LinearEquiv.ofFinrankEq _ E
    ((localFourierEndTateLine_rank k ℓ e).trans (Module.finrank_self E).symm)

/-- The identification of the stalk of `a^*W(1) = a^*W ⊗ ℚ̄_ℓ(1)` with that of `a^*W`. -/
def endTateStalkEquiv (W : LocalFourierEndLisse k ℓ e) :
    Stalk ((localFourierReflectionTateFunctor ℓ e).obj W) ≃ₗ[E]
      Stalk (W.upperStar ℓ (puncturedEndReflection k e)) :=
  tensorLineStalkEquiv ℓ (W.upperStar ℓ (puncturedEndReflection k e))
    (localFourierEndTateLine ℓ e) (endTateLineTrivialization k ℓ e)

theorem endTateStalkEquiv_monodromy (χ : Gal(ΩK/K) →* Eˣ)
    (hχ : ∀ g v, fieldMonodromy ℓ K ΩK (localFourierEndTateLine (k := k) ℓ e) g v = (χ g : E) • v)
    (W : LocalFourierEndLisse k ℓ e) (g : Gal(ΩK/K))
    (x : Stalk ((localFourierReflectionTateFunctor ℓ e).obj W)) :
    endTateStalkEquiv k ℓ e W
        (fieldMonodromy ℓ K ΩK ((localFourierReflectionTateFunctor ℓ e).obj W) g x) =
      (χ g : E) • fieldMonodromy ℓ K ΩK (W.upperStar ℓ (puncturedEndReflection k e)) g
        (endTateStalkEquiv k ℓ e W x) :=
  tensorLineStalkEquiv_fieldMonodromy ℓ (W.upperStar ℓ (puncturedEndReflection k e))
    (localFourierEndTateLine ℓ e) (endTateLineTrivialization k ℓ e) χ hχ g x

theorem endTateStalkEquiv_naturality {W W' : LocalFourierEndLisse k ℓ e} (g : W ⟶ W')
    (x : Stalk ((localFourierReflectionTateFunctor ℓ e).obj W)) :
    endTateStalkEquiv k ℓ e W' (lisseStalkMap ℓ K ΩK ((localFourierReflectionTateFunctor ℓ e).map g) x) =
      lisseStalkMap ℓ K ΩK (ObjectProperty.homMk
          ((ProEtale.adicUpperStar ℓ (puncturedEndReflection k e)).map g.hom) :
          W.upperStar ℓ (puncturedEndReflection k e) ⟶ W'.upperStar ℓ (puncturedEndReflection k e))
        (endTateStalkEquiv k ℓ e W x) :=
  tensorLineStalkEquiv_naturality ℓ (localFourierEndTateLine ℓ e)
    (endTateLineTrivialization k ℓ e)
    (ObjectProperty.homMk ((ProEtale.adicUpperStar ℓ (puncturedEndReflection k e)).map g.hom) :
      W.upperStar ℓ (puncturedEndReflection k e) ⟶ W'.upperStar ℓ (puncturedEndReflection k e)) x

/-- **The stalk of `a^*W(1)` is the stalk of `W`**: `endTateStalkEquiv` followed by the inverse
of the comparison `endReflectionPullback` of the stalks of `W` and `a^*W`. -/
def reflectionTateStalkEquiv (W : LocalFourierEndLisse k ℓ e) :
    Stalk ((localFourierReflectionTateFunctor ℓ e).obj W) ≃ₗ[E] Stalk W :=
  (endTateStalkEquiv k ℓ e W).trans (endReflectionPullback k ℓ e W).symm

theorem reflectionTateStalkEquiv_apply (W : LocalFourierEndLisse k ℓ e)
    (x : Stalk ((localFourierReflectionTateFunctor ℓ e).obj W)) :
    reflectionTateStalkEquiv k ℓ e W x =
      (endReflectionPullback k ℓ e W).symm (endTateStalkEquiv k ℓ e W x) :=
  rfl

/-- **Twisted equivariance.** An automorphism `g` acts on the stalk of `a^*W(1)` as `χ(g)` times
the action of `ρ⁻¹ g ρ` on the stalk of `W`. -/
theorem reflectionTateStalkEquiv_monodromy (χ : Gal(ΩK/K) →* Eˣ)
    (hχ : ∀ g v, fieldMonodromy ℓ K ΩK (localFourierEndTateLine (k := k) ℓ e) g v = (χ g : E) • v)
    (W : LocalFourierEndLisse k ℓ e) (g : Gal(ΩK/K))
    (x : Stalk ((localFourierReflectionTateFunctor ℓ e).obj W)) :
    reflectionTateStalkEquiv k ℓ e W
        (fieldMonodromy ℓ K ΩK ((localFourierReflectionTateFunctor ℓ e).obj W) g x) =
      (χ g : E) • fieldMonodromy ℓ K ΩK W ((endReflectionConj k).symm g)
        (reflectionTateStalkEquiv k ℓ e W x) := by
  rw [reflectionTateStalkEquiv_apply, reflectionTateStalkEquiv_apply,
    endTateStalkEquiv_monodromy k ℓ e χ hχ W g x, map_smul]
  refine congrArg ((χ g : E) • ·) ((LinearEquiv.symm_apply_eq _).mpr ?_)
  exact ((endReflectionPullback_monodromy k ℓ e W g _).trans
    (congrArg (fun z => fieldMonodromy ℓ K ΩK (W.upperStar ℓ (puncturedEndReflection k e)) g z)
      ((endReflectionPullback k ℓ e W).apply_symm_apply _))).symm

/-- Twisted equivariance for the automorphism `ρ σ ρ⁻¹`. -/
theorem reflectionTateStalkEquiv_monodromy_conj (χ : Gal(ΩK/K) →* Eˣ)
    (hχ : ∀ g v, fieldMonodromy ℓ K ΩK (localFourierEndTateLine (k := k) ℓ e) g v = (χ g : E) • v)
    (W : LocalFourierEndLisse k ℓ e) (σ : Gal(ΩK/K))
    (x : Stalk ((localFourierReflectionTateFunctor ℓ e).obj W)) :
    reflectionTateStalkEquiv k ℓ e W
        (fieldMonodromy ℓ K ΩK ((localFourierReflectionTateFunctor ℓ e).obj W)
          (endReflectionConj k σ) x) =
      (χ (endReflectionConj k σ) : E) • fieldMonodromy ℓ K ΩK W σ
        (reflectionTateStalkEquiv k ℓ e W x) :=
  (reflectionTateStalkEquiv_monodromy k ℓ e χ hχ W (endReflectionConj k σ) x).trans
    (congrArg (fun τ => (χ (endReflectionConj k σ) : E) • fieldMonodromy ℓ K ΩK W τ
      (reflectionTateStalkEquiv k ℓ e W x)) ((endReflectionConj k).symm_apply_apply σ))

/-- The identification of stalks is natural in `W`. -/
theorem reflectionTateStalkEquiv_naturality {W W' : LocalFourierEndLisse k ℓ e} (g : W ⟶ W')
    (x : Stalk ((localFourierReflectionTateFunctor ℓ e).obj W)) :
    reflectionTateStalkEquiv k ℓ e W'
        (lisseStalkMap ℓ K ΩK ((localFourierReflectionTateFunctor ℓ e).map g) x) =
      lisseStalkMap ℓ K ΩK g (reflectionTateStalkEquiv k ℓ e W x) := by
  rw [reflectionTateStalkEquiv_apply, reflectionTateStalkEquiv_apply,
    endTateStalkEquiv_naturality, LinearEquiv.symm_apply_eq, endReflectionPullback_naturality,
    LinearEquiv.apply_symm_apply]

/-- **Rank.** The monodromy of `a^*W(1)` has the rank of the monodromy of `W`. -/
theorem localFourierReflectionTate_rank (W : LocalFourierEndLisse k ℓ e) :
    (fieldMonodromyRepresentation ℓ K ΩK ((localFourierReflectionTateFunctor ℓ e).obj W)).rank =
      (fieldMonodromyRepresentation ℓ K ΩK W).rank :=
  (reflectionTateStalkEquiv k ℓ e W).finrank_eq

/-- **Faithfulness.** -/
theorem localFourierReflectionTateFunctor_faithful :
    (localFourierReflectionTateFunctor (k := k) ℓ e).Faithful := by
  constructor
  intro W W' g h hgh
  refine fieldLisseHom_ext (Ω := ΩK) ℓ (LinearMap.ext fun y => ?_)
  obtain ⟨x, rfl⟩ := (reflectionTateStalkEquiv k ℓ e W).surjective y
  rw [← reflectionTateStalkEquiv_naturality, ← reflectionTateStalkEquiv_naturality, hgh]

omit [Fact (ringChar k ≠ ℓ)] in
theorem laurentReflectionConj_apply_closure (σ : Gal(ΩX/X)) (x : ΩX) :
    laurentReflectionConj k σ (laurentClosureReflection k x) = laurentClosureReflection k (σ x) := by
  rw [semilinearAutCongr_apply, RingEquiv.symm_apply_apply]

variable [Fintype k]

/-- The linear map `Θ' ∘ f ∘ Θ⁻¹` of stalks of `W` and `W'` defined by a morphism
`f : a^*W(1) → a^*W'(1)` intertwines the monodromies of `W` and `W'`. -/
theorem reflectionTateStalkEquiv_conj_intertwining {W W' : LocalFourierEndLisse k ℓ e}
    (f : (localFourierReflectionTateFunctor ℓ e).obj W ⟶
      (localFourierReflectionTateFunctor ℓ e).obj W') (σ : Gal(ΩK/K)) (y : Stalk W) :
    reflectionTateStalkEquiv k ℓ e W' (lisseStalkMap ℓ K ΩK f
        ((reflectionTateStalkEquiv k ℓ e W).symm (fieldMonodromy ℓ K ΩK W σ y))) =
      fieldMonodromy ℓ K ΩK W' σ (reflectionTateStalkEquiv k ℓ e W' (lisseStalkMap ℓ K ΩK f
        ((reflectionTateStalkEquiv k ℓ e W).symm y))) := by
  obtain ⟨χ, hχ, -⟩ := exists_localFourierEndTateLine_character k ℓ e
  exact conj_intertwining_of_smul (reflectionTateStalkEquiv k ℓ e W)
    (reflectionTateStalkEquiv k ℓ e W') (lisseStalkMap ℓ K ΩK f)
    (fieldMonodromy ℓ K ΩK ((localFourierReflectionTateFunctor ℓ e).obj W) (endReflectionConj k σ))
    (fieldMonodromy ℓ K ΩK ((localFourierReflectionTateFunctor ℓ e).obj W')
      (endReflectionConj k σ))
    (fieldMonodromy ℓ K ΩK W σ) (fieldMonodromy ℓ K ΩK W' σ)
    (Units.ne_zero (χ (endReflectionConj k σ)))
    (fun x => lisseStalkMap_fieldMonodromy ℓ f (endReflectionConj k σ) x)
    (reflectionTateStalkEquiv_monodromy_conj k ℓ e χ hχ W σ)
    (reflectionTateStalkEquiv_monodromy_conj k ℓ e χ hχ W' σ) y

/-- **Fullness.** -/
theorem localFourierReflectionTateFunctor_full :
    (localFourierReflectionTateFunctor (k := k) ℓ e).Full := by
  constructor
  intro W W' f
  obtain ⟨g, hg⟩ := exists_fieldLisseHom ℓ
    ((reflectionTateStalkEquiv k ℓ e W').toLinearMap ∘ₗ lisseStalkMap ℓ K ΩK f ∘ₗ
      (reflectionTateStalkEquiv k ℓ e W).symm.toLinearMap)
    (fun σ y => reflectionTateStalkEquiv_conj_intertwining k ℓ e f σ y)
  refine ⟨g, fieldLisseHom_ext (Ω := ΩK) ℓ (LinearMap.ext fun x => ?_)⟩
  apply (reflectionTateStalkEquiv k ℓ e W').injective
  rw [reflectionTateStalkEquiv_naturality, hg]
  exact congrArg (fun z => reflectionTateStalkEquiv k ℓ e W' (lisseStalkMap ℓ K ΩK f z))
    ((reflectionTateStalkEquiv k ℓ e W).symm_apply_apply x)

omit [Fintype k] in
/-- Twisted equivariance for automorphisms coming from the Galois group of `k((t))`. -/
theorem reflectionTateStalkEquiv_completionRestriction (χ : Gal(ΩK/K) →* Eˣ)
    (hχ : ∀ g v, fieldMonodromy ℓ K ΩK (localFourierEndTateLine (k := k) ℓ e) g v = (χ g : E) • v)
    (W : LocalFourierEndLisse k ℓ e) (σ : Gal(ΩX/X))
    (x : Stalk ((localFourierReflectionTateFunctor ℓ e).obj W)) :
    reflectionTateStalkEquiv k ℓ e W
        ((fieldMonodromyRepresentation ℓ K ΩK ((localFourierReflectionTateFunctor ℓ e).obj W)).representation
          (completionRestriction k σ) x) =
      ((χ.comp (completionRestriction k)) σ : E) •
        (fieldMonodromyRepresentation ℓ K ΩK W).representation
          (completionRestriction k ((laurentReflectionConj k).symm.toMonoidHom σ))
          (reflectionTateStalkEquiv k ℓ e W x) :=
  (congrArg (reflectionTateStalkEquiv k ℓ e W)
    (fieldMonodromyRepresentation_representation_apply ℓ
      ((localFourierReflectionTateFunctor ℓ e).obj W) (completionRestriction k σ) x)).trans
  ((reflectionTateStalkEquiv_monodromy k ℓ e χ hχ W (completionRestriction k σ) x).trans
  ((congrArg (fun τ => (χ (completionRestriction k σ) : E) • fieldMonodromy ℓ K ΩK W τ
      (reflectionTateStalkEquiv k ℓ e W x))
    (endReflectionConj_symm_completionRestriction k σ)).trans
  (congrArg (fun z => (χ (completionRestriction k σ) : E) • z)
    (fieldMonodromyRepresentation_representation_apply ℓ W _ _).symm)))

/-- After restriction to the Galois group of `k((t))`, the monodromy of `a^*W(1)` is the twist by
`χ` of the monodromy of `W` restricted along conjugation by the reflection of `k((t))`. -/
def reflectionTateRestrictEquiv (χ : Gal(ΩK/K) →* Eˣ)
    (hχ : ∀ g v, fieldMonodromy ℓ K ΩK (localFourierEndTateLine (k := k) ℓ e) g v = (χ g : E) • v)
    (W : LocalFourierEndLisse k ℓ e) :
    FiniteRepresentation.Equiv
      ((fieldMonodromyRepresentation ℓ K ΩK ((localFourierReflectionTateFunctor ℓ e).obj W)).restrict
        (completionRestriction k))
      (FiniteRepresentation.twist (χ.comp (completionRestriction k))
        (((fieldMonodromyRepresentation ℓ K ΩK W).restrict (completionRestriction k)).restrict
          (laurentReflectionConj k).symm.toMonoidHom)) :=
  restrictTwistEquivOfLinearEquiv (completionRestriction k) (completionRestriction k)
    (laurentReflectionConj k).symm.toMonoidHom (χ.comp (completionRestriction k))
    (reflectionTateStalkEquiv k ℓ e W)
    (fun σ x => reflectionTateStalkEquiv_completionRestriction k ℓ e χ hχ W σ x)

omit [Fact (ringChar k ≠ ℓ)] in
/-- Slope summands do not change under restriction along conjugation by the reflection of
`k((t))`. -/
theorem slopeSummand_restrict_laurentReflectionConj
    (A : FiniteRepresentation.{0, u, u + 1} E Gal(ΩX/X)) (μ : ℝ) :
    slopeSummand (MonoidHom.id _) (A.restrict (laurentReflectionConj k).symm.toMonoidHom) μ =
      slopeSummand (MonoidHom.id _) A μ := by
  have h3 := slopeSummand_comp_semilinear (laurentReflection k) (laurentReflection_vle_iff k)
    (laurentClosureReflection k) (laurentClosureReflection_algebraMap k) (laurentReflectionConj k)
    (laurentReflectionConj_apply_closure k) (MonoidHom.id Gal(ΩX/X))
    (A.restrict (laurentReflectionConj k).symm.toMonoidHom) μ
  have h4 := slopeSummand_comp_mulEquiv (MonoidHom.id Gal(ΩX/X)) (laurentReflectionConj k).symm A μ
  rw [MonoidHom.comp_id] at h3
  rw [MonoidHom.id_comp] at h4
  exact h3.symm.trans h4

omit [Fact (ringChar k ≠ ℓ)] in
/-- A representation of the Galois group of `k((t))` equivalent to the twist, by a character
trivial on wild inertia, of the restriction of `B` along conjugation by the reflection has the
slope summands of `B`. -/
theorem finrank_slopeSummand_of_equiv_twist_reflection
    {A B : FiniteRepresentation.{0, u, u + 1} E Gal(ΩX/X)} (χ : Gal(ΩX/X) →* Eˣ)
    (hχ : ∀ h, h ∈ localWildInertia X ΩX → χ h = 1)
    (Φ : FiniteRepresentation.Equiv A
      (FiniteRepresentation.twist χ (B.restrict (laurentReflectionConj k).symm.toMonoidHom)))
    (μ : ℝ) :
    Module.finrank E (slopeSummand (MonoidHom.id _) A μ) =
      Module.finrank E (slopeSummand (MonoidHom.id _) B μ) := by
  rw [finrank_slopeSummand_of_equiv (MonoidHom.id Gal(ΩX/X)) Φ μ,
    slopeSummand_twist (MonoidHom.id Gal(ΩX/X)) _ χ (fun h hh => hχ h hh) μ,
    slopeSummand_restrict_laurentReflectionConj]
  rfl

/-- **Slopes.** After restriction to the Galois group of `k((t))`, the slope-`μ` summands of the
monodromies of `a^*W(1)` and of `W` have the same dimension. -/
theorem localFourierReflectionTate_finrank_slopeSummand (W : LocalFourierEndLisse k ℓ e)
    (μ : ℝ) :
    Module.finrank E (slopeSummand (MonoidHom.id _)
        ((fieldMonodromyRepresentation ℓ K ΩK ((localFourierReflectionTateFunctor ℓ e).obj W)).restrict
          (completionRestriction k)) μ) =
      Module.finrank E (slopeSummand (MonoidHom.id _)
        ((fieldMonodromyRepresentation ℓ K ΩK W).restrict (completionRestriction k)) μ) := by
  obtain ⟨χ, hχ, hw⟩ := exists_localFourierEndTateLine_character k ℓ e
  exact finrank_slopeSummand_of_equiv_twist_reflection k ℓ (χ.comp (completionRestriction k))
    (fun h hh => hw h hh) (reflectionTateRestrictEquiv k ℓ e χ hχ W) μ

end ReflectionTate

/-- **The reflected Tate twist keeps the local invariants** (Laumon 1987, (2.1.2.4)–(2.1.2.5)):
`W ↦ a^*W(1)` is full and faithful and keeps the rank of the monodromy and the dimension of each
slope summand of its restriction to the Galois group of `k((t))`. -/
theorem localFourierReflectionTateInvariance :
    LocalFourierReflectionTateInvarianceStatement.{u} := by
  intro k _ _ ℓ _ _ e
  exact ⟨localFourierReflectionTateFunctor_full k ℓ e,
    localFourierReflectionTateFunctor_faithful k ℓ e,
    fun W => ⟨localFourierReflectionTate_rank k ℓ e W,
      fun μ => localFourierReflectionTate_finrank_slopeSummand k ℓ e W μ⟩⟩

end Langlands.Henniart.Laumon
