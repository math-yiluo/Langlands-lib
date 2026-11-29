import Langlands.Algebra.CentralSimple.MaximalSubfieldConjugacyStatement
import Langlands.Algebra.CentralSimple.ProductEmbeddingConjugacy
import Langlands.Algebra.CentralSimple.TensorCenterProduct
import Langlands.Algebra.CentralSimpleScalarExtension
import Mathlib.RingTheory.Etale.Field

/-! # Reduction of maximal subfield conjugacy to an étale algebra over a field -/

noncomputable section

universe u

open scoped TensorProduct

namespace Langlands.CentralSimple

/-- The field-center case of conjugacy and self-centralization for maximal étale embeddings. -/
def MaximalEtaleConjugacyOverFieldStatement : Prop :=
  ∀ (k A B : Type u) [Field k] [CommRing A] [Algebra k A] [Algebra.Etale k A]
    [FiniteDimensional k A] [Ring B] [Algebra k B] [FiniteDimensional k B]
    [Algebra.IsCentral k B] [IsSimpleRing B],
    Module.finrank k B = Module.finrank k A ^ 2 →
    ∀ f g : A →ₐ[k] B, Function.Injective f → Function.Injective g →
      (∃ u : Bˣ, ∀ y, g y = u * f y * ↑u⁻¹) ∧
        ∀ x, (∀ y, x * f y = f y * x) → ∃ y, f y = x

private theorem map_extended_center
    {F E K P B : Type u} [Field F] [Field E] [Field K] [Field P]
    [Algebra F E] [Algebra F K] [Algebra E P] [Algebra F P] [IsScalarTower F E P]
    [Ring B] [Algebra F B] [Algebra E B] [IsScalarTower F E B]
    (f : K ⊗[F] P →ₐ[K] K ⊗[F] B)
    (hf : ∀ e : E, f ((1 : K) ⊗ₜ[F] algebraMap E P e) = (1 : K) ⊗ₜ[F] algebraMap E B e) :
    f.comp (Algebra.TensorProduct.map (AlgHom.id K K) (IsScalarTower.toAlgHom F E P)) =
      Algebra.TensorProduct.map (AlgHom.id K K) (IsScalarTower.toAlgHom F E B) := by
  apply Algebra.TensorProduct.ext'
  intro k e
  simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  have ht (C : Type u) [Ring C] [Algebra F C] (x : C) :
      k ⊗ₜ[F] x = algebraMap K (K ⊗[F] C) k * ((1 : K) ⊗ₜ[F] x) := by
    change _ = (k ⊗ₜ[F] (1 : C)) * ((1 : K) ⊗ₜ[F] x)
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  change f (k ⊗ₜ[F] algebraMap E P e) = k ⊗ₜ[F] algebraMap E B e
  rw [ht P, map_mul, f.commutes, hf e, ← ht B]

open ProductEmbedding in
/-- Conjugacy and self-centralization for maximal étale algebras over fields
imply the scalar-extension statement, including when the extended center is a product. -/
theorem maximalSubfieldConjugacy_of_etaleOverField
    (hfield : MaximalEtaleConjugacyOverFieldStatement.{u}) :
    MaximalSubfieldConjugacyStatement.{u} := by
  classical
  intro F E B P K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdim f g hf hg hfE hgE
  let : Algebra.FormallyEtale F E := Algebra.FormallyEtale.of_isSeparable F E
  let : Algebra.Etale F E := ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  obtain ⟨I, hI, L, _, _, e, _⟩ :=
    (Algebra.Etale.iff_exists_algEquiv_prod K (K ⊗[F] E)).mp inferInstance
  let : Fintype I := Fintype.ofFinite I
  let : ∀ i, Algebra E (L i) := fun i =>
    (((Pi.evalRingHom L i).comp e.toRingHom).comp
      (Algebra.TensorProduct.includeRight : E →ₐ[F] K ⊗[F] E).toRingHom).toAlgebra
  let eE : E ⊗[F] K ≃ₐ[E] ∀ i, L i :=
    { (Algebra.TensorProduct.comm F E K).toRingEquiv.trans e.toRingEquiv with
      commutes' := fun s => funext fun i => rfl }
  let eP := tensorFactors P eE
  let eB := tensorFactors B eE
  let transport (a : K ⊗[F] P →ₐ[K] K ⊗[F] B) :=
    eB.toRingHom.comp (a.toRingHom.comp eP.symm.toRingHom)
  have htransport (a : K ⊗[F] P →ₐ[K] K ⊗[F] B) (x : K ⊗[F] P) :
      transport a (eP x) = eB (a x) := by simp [transport]
  have hfix (a : K ⊗[F] P →ₐ[K] K ⊗[F] B)
      (ha : ∀ s : E, a ((1 : K) ⊗ₜ[F] algebraMap E P s) = (1 : K) ⊗ₜ[F] algebraMap E B s)
      (r : ∀ i, L i) :
      transport a (fun i => algebraMap (L i) (L i ⊗[E] P) (r i)) =
        fun i => algebraMap (L i) (L i ⊗[E] B) (r i) := by
    obtain ⟨s, rfl⟩ := eE.surjective.comp (Algebra.TensorProduct.comm F K E).surjective r
    dsimp only [Function.comp_apply]
    rw [← tensorFactors_center P eE, htransport]
    rw [← AlgHom.comp_apply, map_extended_center a ha]
    exact tensorFactors_center B eE s
  have hf' : Function.Injective (transport f) := eB.injective.comp (hf.comp eP.symm.injective)
  have hg' : Function.Injective (transport g) := eB.injective.comp (hg.comp eP.symm.injective)
  obtain ⟨⟨w, hw⟩, hC⟩ := conjugacy_and_selfCentralizer
    (transport f) (hfix f hfE) (transport g) (hfix g hgE) hf' hg' (fun i a b ha hb => by
      let : Algebra.FormallyEtale E P := Algebra.FormallyEtale.of_isSeparable E P
      let : Algebra.Etale E P :=
        ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
      let : IsSimpleRing (L i ⊗[E] B) := isSimpleRing_baseChange E B (L i)
      let : Algebra.IsCentral (L i) (L i ⊗[E] B) := isCentral_baseChange E B (L i)
      have h : Module.finrank (L i) (L i ⊗[E] B) = Module.finrank (L i) (L i ⊗[E] P) ^ 2 := by
        simpa only [Module.finrank_baseChange] using hdim
      exact hfield (L i) (L i ⊗[E] P) (L i ⊗[E] B) h a b ha hb)
  let u := Units.map eB.symm.toMonoidHom w
  refine ⟨⟨u, fun y => eB.injective ?_⟩, ?_⟩
  · rw [map_mul, map_mul]
    change eB (g y) = eB (eB.symm (w : ∀ i, L i ⊗[E] B)) * eB (f y) * eB (eB.symm ↑w⁻¹)
    rw [eB.apply_symm_apply, eB.apply_symm_apply, ← htransport f, ← htransport g]
    exact hw (eP y)
  · intro x hx
    obtain ⟨y, hy⟩ := hC (eB x) (fun z => by
      obtain ⟨v, rfl⟩ := eP.surjective z
      rw [htransport f, ← map_mul, hx v, map_mul])
    exact ⟨eP.symm y, eB.injective hy⟩

/-- The factorwise maximal étale conjugacy and centralizer result suffices for
maximal-subfield conjugacy after arbitrary scalar extension. -/
def MaximalSubfieldProductReductionStatement : Prop :=
  MaximalEtaleConjugacyOverFieldStatement.{u} → MaximalSubfieldConjugacyStatement.{u}

theorem maximalSubfieldProductReduction : MaximalSubfieldProductReductionStatement.{u} :=
  maximalSubfieldConjugacy_of_etaleOverField

end Langlands.CentralSimple
