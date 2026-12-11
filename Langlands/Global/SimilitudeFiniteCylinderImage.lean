import Langlands.Global.FiniteAlgebraAdelicCoordinates
import Langlands.Global.SimilitudeCongruenceLocal
import Langlands.Global.SimilitudeNormMultiplierNaturality
import Langlands.GroupScheme.Torus.AffineWeilInducedTransitivity

/-! # Norm-multiplier images of finite adelic cylinders -/

noncomputable section

open Filter Module Set
open scoped Pointwise TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.AlgebraInvolution

open Langlands.Global Langlands.Global.FiniteAlgebraAdelicCoordinates
open Langlands.GroupScheme.AffineWeil

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]

local notation "V" => FinitePlace ℚ
local notation "Af" => FiniteAdeles ℚ
local notation "K" v:max => FiniteCompletion ℚ v
local notation "Bv" v:max => (K v ⊗[ℚ] B)
local notation "U₁" σ:max Λ:max v:max =>
  AlgebraInvolution.orderCongruenceSubgroup (AlgebraInvolution.baseChange σ (K v))
      (localCompletedOrder Λ v) 1

/-- The cylinder cut out by a family of finite-place sets. -/
def finiteLocalCylinder (σ : AlgebraInvolution ℚ B) (U : ∀ v : V, Set (σ.Points (K v))) :
    Set σ.FiniteAdelicPoints :=
  {g | ∀ v, σ.finiteLocalMap v g ∈ U v}

/-- Local similitudes with a common adelic multiplier and cofinite membership in
the completed order subgroups assemble into a finite adelic similitude. -/
theorem exists_finiteAdelicPoints_of_multiplier (σ : AlgebraInvolution ℚ B)
    {Λ : Subring B} (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)
    (g : ∀ v : V, σ.Points (K v)) (c : Afˣ)
    (hc : ∀ v, Units.map (finiteEvaluation v).toMonoidHom c = (g v).1.2)
    (hg : ∀ᶠ v : V in cofinite, g v ∈ U₁ σ Λ v) :
    ∃ x : σ.FiniteAdelicPoints, ∀ v, σ.finiteLocalMap v x = g v := by
  obtain ⟨b, hb⟩ := exists_order_basis_span Λ hfg hspan
  have horder : ∀ᶠ v : V in cofinite, ((g v).1.1 : Bv v) ∈ localCompletedOrder Λ v ∧
      (↑((g v).1.1)⁻¹ : Bv v) ∈ localCompletedOrder Λ v := hg.mono fun v hv => by
    let τ := σ.baseChange (K v)
    have hv' := (τ.mem_orderCongruenceSubgroup (localCompletedOrder Λ v) 1 (g v)).mp hv
    simp only [Nat.cast_one, one_smul, SetLike.mem_coe, _root_.map_inv τ.underlyingUnit] at hv'
    obtain ⟨h₁, h₂⟩ := hv'
    change ((g v).1.1 : Bv v) - 1 ∈ localCompletedOrder Λ v at h₁
    change (↑((g v).1.1)⁻¹ : Bv v) - 1 ∈ localCompletedOrder Λ v at h₂
    simpa only [sub_add_cancel] using
      And.intro (add_mem h₁ (one_mem (localCompletedOrder Λ v)))
        (add_mem h₂ (one_mem (localCompletedOrder Λ v)))
  let z (v : V) := (g v).1.1
  have hz : EventuallyIntegral b (fun v => (z v : Bv v)) :=
    horder.mono fun v hv => (mem_localCompletedOrder hb v _).mp hv.1
  have hz' : EventuallyIntegral b (fun v => (↑(z v)⁻¹ : Bv v)) :=
    horder.mono fun v hv => (mem_localCompletedOrder hb v _).mp hv.2
  let u := unitsOfCoordinates b z hz hz'
  have hu (v : V) : Units.map (evalTensor v).toMonoidHom u = (g v).1.1 :=
    unitsOfCoordinates_eval b z hz hz' v
  have hx : (u, c) ∈ (σ.baseChange Af).similitudes := by
    rw [mem_similitudes_iff]
    apply ext_evalTensor b
    intro v
    change changeCoefficients (finiteEvaluation v) ((u : Af ⊗[ℚ] B) * σ.baseChange Af u) =
      changeCoefficients (finiteEvaluation v) (algebraMap Af (Af ⊗[ℚ] B) (c : Af))
    rw [_root_.map_mul, σ.changeCoefficients_involution, changeCoefficients_scalar]
    change (↑(Units.map (evalTensor v).toMonoidHom u) : Bv v) *
        σ.baseChange (K v) (↑(Units.map (evalTensor v).toMonoidHom u) : Bv v) =
      algebraMap (K v) (Bv v) (↑(Units.map (finiteEvaluation v).toMonoidHom c) : K v)
    rw [hu, hc]
    exact ((σ.baseChange (K v)).mem_similitudes_iff (g v).val).mp (g v).property
  exact ⟨⟨(u, c), hx⟩, fun v => Subtype.ext (Prod.ext (hu v) (hc v))⟩

section NormMultiplier

open Langlands.CentralSimple.UnitaryPoints

private theorem restrictedNormMultiplierTarget_ext_finite (F E : Type)
    [Field F] [Field E] [Algebra ℚ F] [Algebra ℚ E] [Algebra F E] [IsScalarTower ℚ F E]
    [Module.Finite ℚ E] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
    {n : ℕ} {x y : restrictedNormMultiplierTarget ℚ F E Af n}
    (h : ∀ v : V, restrictedNormMultiplierTargetMap (finiteEvaluation v) n x =
      restrictedNormMultiplierTargetMap (finiteEvaluation v) n y) : x = y := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    let e := WeilGmTransitivity.tensorEquiv ℚ F E Af
    apply e.injective
    apply (Algebra.TensorProduct.comm ℚ E Af).injective
    apply ext_evalTensor (Module.finBasis ℚ E)
    intro v
    let f := finiteEvaluation v
    let f₀ := Algebra.TensorProduct.lTensor (S := E) E (Algebra.TensorProduct.lTensor (S := F) F f)
    have hv : f₀ x.1.1.val = f₀ y.1.1.val :=
      congrArg (fun z : restrictedNormMultiplierTarget ℚ F E (K v) n => z.1.1.val) (h v)
    have he (z : E ⊗[F] (F ⊗[ℚ] Af)) :
        evalTensor v (Algebra.TensorProduct.comm ℚ E Af (e z)) =
          Algebra.TensorProduct.comm ℚ E (K v)
            (WeilGmTransitivity.tensorEquiv ℚ F E (K v) (f₀ z)) := by
      rw [show f₀ z = Algebra.TensorProduct.lTensor (S := E) E
        (Algebra.TensorProduct.lTensor (S := F) F f) z from rfl,
        WeilGmTransitivity.tensorEquiv_naturality]
      exact (Algebra.TensorProduct.comm_comp_map_apply (AlgHom.id ℚ E) f (e z)).symm
    rw [he, he, hv]
  · apply Units.ext
    apply IsDedekindDomain.FiniteAdeleRing.ext ℚ
    intro v
    exact congrArg (fun z : restrictedNormMultiplierTarget ℚ F E (K v) n => z.1.2.val) (h v)

variable [IsSimpleRing B]
  (ρ : AlgebraInvolution ℚ B) (hρ : ρ.IsSecondKind)

local notation "T" R:max => AlgebraInvolution.rationalNormMultiplierTarget ρ hρ R

/-- The finite-place evaluations distinguish the finite adelic norm-multiplier pairs. -/
theorem rationalNormMultiplierTarget_ext_finite {x y : T Af}
    (h : ∀ v : V, ρ.rationalNormMultiplierTargetMap hρ (finiteEvaluation v) x =
      ρ.rationalNormMultiplierTargetMap hρ (finiteEvaluation v) y) : x = y := by
  let := ρ.isQuadraticExtension_rationalFixedCenter hρ
  exact restrictedNormMultiplierTarget_ext_finite ρ.rationalFixedCenter (RationalCenter B) h

private theorem mem_image_finiteLocalCylinder (σ : AlgebraInvolution ℚ B)
    (p : σ.FiniteAdelicPoints →* T Af) (pv : ∀ v : V, σ.Points (K v) →* T (K v))
    (hp : ∀ v g, ρ.rationalNormMultiplierTargetMap hρ (finiteEvaluation v) (p g) =
      pv v (σ.finiteLocalMap v g))
    (hm : ∀ v (g : σ.Points (K v)), (pv v g).1.2 = g.1.2)
    {Λ : Subring B} (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)
    (U : ∀ v : V, Set (σ.Points (K v)))
    (hU : ∀ᶠ v : V in cofinite,
      U v ⊆ (U₁ σ Λ v : Set (σ.baseChange (K v)).similitudes)) (z : T Af) :
    z ∈ p '' σ.finiteLocalCylinder U ↔
      ∀ v, ρ.rationalNormMultiplierTargetMap hρ (finiteEvaluation v) z ∈ pv v '' U v := by
  constructor
  · rintro ⟨g, hg, rfl⟩ v
    exact ⟨σ.finiteLocalMap v g, hg v, (hp v g).symm⟩
  · intro h
    choose g hg hpv using h
    have hc (v : V) : Units.map (finiteEvaluation v).toMonoidHom z.1.2 = (g v).1.2 :=
      (congrArg (fun w : T (K v) => w.1.2) (hpv v).symm).trans (hm v (g v))
    obtain ⟨x, hx⟩ := σ.exists_finiteAdelicPoints_of_multiplier hfg hspan g z.1.2 hc
      (hU.mono fun v hv => hv (hg v))
    refine ⟨x, fun v => (hx v).symm ▸ hg v, ρ.rationalNormMultiplierTarget_ext_finite hρ ?_⟩
    intro v
    rw [hp, hx, hpv]

/-- Matching local norm-multiplier images give matching images of the two finite
adelic cylinders when the cylinders have cofinite membership in the order levels. -/
theorem image_finiteLocalCylinder_eq_of_local
    (a : Bˣ) (ha : ρ (a : B) = a) {Λ : Subring B} (hfg : Λ.toAddSubgroup.FG)
    (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)
    (U : ∀ v : V, Set (ρ.Points (K v)))
    (U' : ∀ v : V, Set ((ρ.hermitianTwist a ha).Points (K v)))
    (hU : ∀ᶠ v : V in cofinite,
      U v ⊆ (U₁ ρ Λ v : Set (ρ.baseChange (K v)).similitudes))
    (hU' : ∀ᶠ v : V in cofinite,
      U' v ⊆ (U₁ (ρ.hermitianTwist a ha) Λ v :
        Set ((ρ.hermitianTwist a ha).baseChange (K v)).similitudes))
    (heq : ∀ v, ρ.rationalNormMultiplierMap hρ (K v) '' U v =
      ρ.rationalTwistNormMultiplierMap hρ (K v) a ha '' U' v) :
    ρ.rationalNormMultiplierMap hρ Af '' ρ.finiteLocalCylinder U =
      ρ.rationalTwistNormMultiplierMap hρ Af a ha '' (ρ.hermitianTwist a ha).finiteLocalCylinder U' := by
  ext z
  have h := mem_image_finiteLocalCylinder ρ hρ ρ _ _
      (fun v g => (ρ.rationalNormMultiplierMap_naturality hρ (finiteEvaluation v) g).symm)
      (fun _ _ => rfl) hfg hspan U hU z
  have h' := mem_image_finiteLocalCylinder ρ hρ (ρ.hermitianTwist a ha) _ _
      (fun v g => (ρ.rationalTwistNormMultiplierMap_naturality hρ a ha (finiteEvaluation v) g).symm)
      (fun _ _ => rfl) hfg hspan U' hU' z
  exact h.trans ((forall_congr' fun v =>
    Set.ext_iff.mp (heq v) (ρ.rationalNormMultiplierTargetMap hρ (finiteEvaluation v) z)).trans
      h'.symm)

end NormMultiplier

end Langlands.Shimura.AlgebraInvolution
