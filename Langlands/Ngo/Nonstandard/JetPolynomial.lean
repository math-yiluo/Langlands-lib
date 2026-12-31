import Langlands.Ngo.Nonstandard.MarkedJetDescent

/-! # Polynomiality of the jets on an affine fibre -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct
open Langlands.AlgebraicGeometry.AlgebraicSpace
open MvPolynomial (eval₂Hom aeval)

namespace Langlands.Ngo.Nonstandard
open Hitchin Hitchin.JetFlat
attribute [local instance] LinearJetFiber.addV LinearJetFiber.modV LinearJetFiber.finV
  LinearJetFiber.addW LinearJetFiber.modW

variable {k K Ω : Type u} [Field k] [Field K] [Algebra k K] [Field Ω] [Algebra k Ω]

namespace LinearJetFiber
variable (F : LinearJetFiber k)

theorem vector_over (v : Ω ⊗[k] F.V) :
    F.vector v ≫ (aff k F.σ).hom = sm (algebraMap k Ω) := by
  change sm (aeval (R := k) ((F.basis.baseChange Ω).equivFun v)).toRingHom ≫ sm MvPolynomial.C = _
  rw [sm_comp]
  congr 1
  ext r
  simp

theorem vector_comp (v : Ω ⊗[k] F.V) (χ : K →ₐ[k] Ω) :
    F.vector v ≫ (aff k F.σ).hom = sm χ.toRingHom ≫ sm (algebraMap k K) := by
  rw [vector_over, sm_comp, show χ.toRingHom.comp (algebraMap k K) = algebraMap k Ω from
    RingHom.ext χ.commutes]

/-- Parametrize the fibre over the field of the marked discs. -/
def overConstants (K : Type u) [Field K] [Algebra k K] :
    sp (MvPolynomial F.ι K) ⟶ (AK (aff k F.σ) (sm (algebraMap k K))).left :=
  pullback.lift (sm (MvPolynomial.map (σ := F.ι) (algebraMap k K)) ≫ F.map)
    (sm MvPolynomial.C) (by
      change _ ≫ Spec.algebraMap k (MvPolynomial F.σ k) = _
      rw [Category.assoc, map_over]
      change sm _ ≫ sm MvPolynomial.C = _
      rw [sm_comp, sm_comp]
      congr 1
      ext r
      simp)

theorem overConstants_apply (χ : K →ₐ[k] Ω) (x : F.ι → Ω) :
    sm (eval₂Hom χ.toRingHom x) ≫ F.overConstants K =
      pullback.lift (F.vector (F.parametrize x)) (sm χ.toRingHom)
        (F.vector_comp _ χ) := by
  unfold overConstants
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ← Category.assoc, sm_comp]
    have he : (eval₂Hom χ.toRingHom x).comp (MvPolynomial.map (algebraMap k K)) =
        (aeval (R := k) x).toRingHom := by
      apply MvPolynomial.ringHom_ext <;> intro j <;> simp
    rw [he]
    exact F.map_apply x
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, sm_comp]
    congr 1
    ext r
    simp

variable {X : Over (sp k)} {C : Over X.left} {n N : ℕ} {I : Type u}
    (e : (schemeYoneda (sp k)).obj (aff k F.σ) ≅ base X C)
    (δ : Fin n → FormalDisc X (sm (algebraMap k K))) (τ : ∀ i, DiscTrivialization C (δ i) I)

/-- Each jet coefficient on the fibre is represented by one polynomial,
uniformly for all extensions of the field of constants. -/
theorem polynomial (N : ℕ) : ∃ p : idx n I N → MvPolynomial F.ι K,
    ∀ (Ω : Type u) [Field Ω] [Algebra k Ω] (χ : K →ₐ[k] Ω) (x : F.ι → Ω) (i : idx n I N),
      eval₂Hom χ.toRingHom x (p i) = jetTuple χ.toRingHom rfl δ τ
        (pointSection e (F.vector (F.parametrize x)) (F.vector_comp _ χ)) i := by
  obtain ⟨f, hf⟩ := exists_map e δ τ N
  refine ⟨coord (F.overConstants K ≫ f.left), ?_⟩
  intro Ω _ _ χ x i
  rw [← coord_change, ← Category.assoc, overConstants_apply,
    map_field e δ τ N f hf Ω χ.toRingHom _ (F.vector_comp _ χ)]
  rw [coord, sm, Spec.preimage_map]
  simp

private theorem tuple_id (b : sp K ⟶ (aff k F.σ).left) (hb : b ≫ (aff k F.σ).hom = sm (algebraMap k K))
    {σ : sp K ⟶ sp k} (hs : sm (RingHom.id K) ≫ sm (algebraMap k K) = σ)
    (hb' : b ≫ (aff k F.σ).hom = σ) :
    jetTuple (N := N) (RingHom.id K) hs δ τ (pointSection e b hb') =
      jetTuple (RingHom.id K) spec_id_comp δ τ (pointSection e b hb) := by
  have he : σ = sm (algebraMap k K) := hb'.symm.trans hb
  subst he
  rfl

/-- If all points over the infinite field of constants have the same jets as
`a`, every point over an extension has the reference section `a`. -/
theorem reference [Infinite K] (a : Parameter X C (Over.mk (sm (algebraMap k K))))
    (ha : ∀ x : F.ι → K, jetTuple (N := N) (RingHom.id K) spec_id_comp δ τ
        (pointSection e (F.vector (F.parametrize x)) (F.vector_over _)) =
      jetTuple (RingHom.id K) spec_id_comp δ τ a)
    (χ : K →ₐ[k] Ω) (v : Ω ⊗[k] F.V) (hv : F.ev.baseChange Ω v = (1 : Ω) ⊗ₜ[k] F.value) :
    MarkedDisc.HasReference e (F.vector v) δ τ χ.toRingHom (F.vector_comp v χ) N := by
  obtain ⟨x, rfl⟩ : v ∈ Set.range (F.parametrize (E := Ω)) := by rw [range_parametrize]; exact hv
  obtain ⟨p, hp⟩ := F.polynomial e δ τ N
  refine ⟨a, ?_⟩
  funext i
  have hc : p i = MvPolynomial.C (jetTuple (RingHom.id K) spec_id_comp δ τ a i) := by
    apply MvPolynomial.funext
    intro y
    rw [MvPolynomial.eval_C]
    refine (hp K (AlgHom.id k K) y i).trans ?_
    exact congrFun ((F.tuple_id e δ τ _ (F.vector_over _) rfl
      (F.vector_comp _ (AlgHom.id k K))).trans (ha y)) i
  rw [← hp Ω χ x i, hc, MvPolynomial.eval₂Hom_C]
  rfl

end LinearJetFiber

namespace CameralJetCoordinates
attribute [local instance] finite add mod finV
variable {X : Over (sp k)} {C : Over X.left} {n N : ℕ} (J : CameralJetCoordinates X C n N)
    (h : Function.Surjective J.ev) (w₀ : J.Index → k)
    (e : (schemeYoneda (sp k)).obj (J.ambient h w₀) ≅ base X C)

/-- The two identifications with sections agree on vectors over the algebraic closure. -/
def Compatible : Prop := ∀ v : AlgebraicClosure k ⊗[k] J.V,
  pointSection e ((J.fiber h w₀).vector v) ((J.fiber h w₀).vector_over v) = J.sections v

theorem hasReference (he : J.Compatible h w₀ e) (χ : AlgebraicClosure k →ₐ[k] Ω)
    (v : Ω ⊗[k] J.V) (hv : J.ev.baseChange Ω v = (1 : Ω) ⊗ₜ[k] w₀) :
    MarkedDisc.HasReference e ((J.fiber h w₀).vector v) J.δ J.τ χ.toRingHom
      ((J.fiber h w₀).vector_comp v χ) N := by
  let F := J.fiber h w₀
  apply F.reference e J.δ J.τ (J.sections (F.parametrize 0)) _ χ v hv
  intro x
  rw [he, (J.prescribed_iff w₀ _).mp (F.prescribed x), (J.prescribed_iff w₀ _).mp (F.prescribed 0)]

end CameralJetCoordinates
end Langlands.Ngo.Nonstandard
