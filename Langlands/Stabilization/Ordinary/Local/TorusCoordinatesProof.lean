import Langlands.Stabilization.Ordinary.Local.TorusCoordinates

/-! # Support and continuity of character coordinates -/

open CategoryTheory Langlands.Tate Langlands.Global Langlands.Global.IdeleDensity
open Langlands.ClassFieldTheory.Global Langlands.Global.AdelicFunctoriality
open scoped MonoidalCategory NumberField

namespace Langlands.Stabilization.Ordinary.Local

universe u

namespace TorusNorm

theorem contract_tmul {R : Type u} [CommRing R] {G : Type u} [Group G] {D : Rep.{u} R G}
    (M : Rep.{u} R G) (φ : D.V →ₗ[R] R) (a : M.V) (d : D.V) :
    contract M (D := D) φ (TensorProduct.tmul R (M := M.V) (N := D.V) a d) = φ d • a := by
  rw [contract, LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe,
    TensorProduct.rid_tmul, LinearMap.id_apply]

variable {F E : Type u} [Field F] [Field E] [NumberField E] [Algebra F E]
  (D : Rep.{u} IntegralScalar.{u} (E ≃ₐ[F] E)) (W : Finset (FinitePlace E))

private theorem components_continuous :
    Continuous (fun x : Ideles E => components W (Additive.ofMul x)) := by
  change Continuous (localComponents W)
  exact ((ContinuousMulEquiv.piUnits (M := fun w : InfinitePlace E =>
    InfiniteCompletion E w)).continuous.comp (ideleProductEquiv E).continuous.fst).prodMk
    (continuous_pi fun v => (finiteIdeleProjection E v.val).continuous)

private theorem components_one (x : Ideles E) (h : infPart x = 1)
    (hf : ∀ w ∈ W, coord w x = 1) : components W (Additive.ofMul x) = 0 := by
  change localComponents W x = 1
  refine Prod.ext (funext fun w => Units.ext ?_) (funext fun w => Units.ext ?_)
  · exact congrFun h w
  · exact hf w.val w.property

private theorem components_conjugate (S : Finset (FinitePlace E))
    (hs : ∀ w ∈ W, ∀ σ : E ≃ₐ[F] E, finitePlaceEquiv σ.toRingEquiv w ∈ S)
    (x : Ideles E) (h : infPart x = 1) (hf : ∀ w ∈ S, coord w x = 1)
    (σ : E ≃ₐ[F] E) : components W (Additive.ofMul (relativeIdeleAut F E σ x)) = 0 := by
  apply components_one
  · funext w
    change (adeleEquiv σ.toRingEquiv x.val).1 w = 1
    rw [adeleEquiv_infinite_apply]
    change infiniteCompletionEquiv _ w (infPart x _) = _
    rw [h, Pi.one_apply, map_one]
  · intro w hw
    change (adeleEquiv σ.toRingEquiv x.val).2 w = 1
    rw [adeleEquiv_finite_apply]
    change finiteCompletionEquiv _ w (coord _ x) = _
    rw [hf _ (hs w hw σ), map_one]

theorem contract_pure (φ : D.V →ₗ[IntegralScalar.{u}] IntegralScalar.{u})
    (x : Ideles E) (d : D) : contract (relativeIdeleRepresentation F E) (D := D) φ (pure D x d) =
      (φ d).down • Additive.ofMul x := by
  exact contract_tmul (relativeIdeleRepresentation F E) (D := D) φ (Additive.ofMul x) d

private theorem coordinates_norm [Fintype (E ≃ₐ[F] E)]
    (φ : D.V →ₗ[IntegralScalar.{u}] IntegralScalar.{u}) (d : D) (x : Ideles E) :
    coordinates D W (normToInvariants (adelic D) (pure D x d)) φ =
      ∑ σ : E ≃ₐ[F] E, (φ (D.ρ σ d)).down •
        components W (Additive.ofMul (relativeIdeleAut F E σ x)) := by
  let k := (components W).comp
    (contract (relativeIdeleRepresentation F E) (D := D) φ).toAddMonoidHom
  change k ((adelic D).ρ.norm (pure D x d)) = _
  rw [Representation.norm, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  have hσ : (adelic D).ρ σ (pure D x d) = pure D (relativeIdeleAut F E σ x) (D.ρ σ d) := by
    unfold adelic
    rw [Rep.tensor_ρ, Representation.tprod_apply]
    exact TensorProduct.map_tmul ((relativeIdeleRepresentation F E).ρ σ) (D.ρ σ)
      (Additive.ofMul x) d
  rw [hσ]
  exact (congrArg (components W) (contract_pure D φ (relativeIdeleAut F E σ x) (D.ρ σ d))).trans
    (map_zsmul _ _ _)

set_option maxHeartbeats 600000 in
private theorem coordinates_insert [NumberField F] [IsGalois F E]
    (M : Rep.{u} IntegralScalar.{u} (E ≃ₐ[F] E)) (P : FullPlace M) (hp : P.w.1 ∉ W)
    (y : (M ⊗ D).ρ.invariants) : coordinates D W (insertTensor D P.inclusion y) = 0 := by
  classical
  funext φ
  let k := (components W).comp
    (contract (relativeIdeleRepresentation F E) (D := D) φ).toAddMonoidHom
  let i := P.inclusion ⊗ₘ 𝟙 D
  change k (i.hom y.val) = 0
  refine TensorProduct.inductionOn (R := IntegralScalar.{u}) (M := M.V) (N := D.V)
    (motive := fun z => k (i.hom z) = 0) y.val ?_ ?_
  · intro a d
    let u := @Additive.toMul (P.w.1.adicCompletion E)ˣ (P.q.hom.hom a)
    let x := finiteIdeleInclusion E P.w.1 u
    have hc : components W (Additive.ofMul x) = 0 := by
      refine components_one W x (infPart_finiteIdeleInclusion P.w.1 u) ?_
      intro w hw
      exact (coord_finiteIdeleInclusion P.w.1 w u).trans (Pi.mulSingle_eq_of_ne
        (show w ≠ P.w.1 from fun he => hp (he ▸ hw)) _)
    have hi : i.hom (TensorProduct.tmul IntegralScalar.{u} (M := M.V) (N := D.V) a d) =
        pure D x d := Representation.IntertwiningMap.tensor_apply P.inclusion.hom
          (Rep.Hom.hom (𝟙 D)) a d
    rw [hi]
    refine (congrArg (components W) (contract_pure D φ x d)).trans ?_
    rw [map_zsmul, hc, smul_zero]
  · intro a b ha hb
    rw [map_add, map_add, ha, hb, zero_add]

end TorusNorm

open TorusNorm

theorem torusCoordinates : TorusCoordinatesStatement.{u} := by
  intro F E _ _ _ _ _ _ _ D W
  refine ⟨?_, ?_, coordinates_insert D W⟩
  · intro d
    apply continuous_pi
    intro φ
    simp only [coordinates_norm]
    apply continuous_finsetSum
    intro σ _
    exact ((components_continuous W).comp (continuous_relativeIdeleAut F E σ)).zsmul _
  · intro S hs x h hf d
    funext φ
    rw [coordinates_norm, Pi.zero_apply]
    apply Finset.sum_eq_zero
    intro σ _
    rw [components_conjugate W S hs x h hf σ, smul_zero]

end Langlands.Stabilization.Ordinary.Local
