import Langlands.Representation.Archimedean.BanachJetActions
import Langlands.Representation.Archimedean.SmoothCommonValueTopology
import Langlands.Representation.Archimedean.SmoothIntertwiner

/-! # The genuine word topology on finite Banach jets -/

noncomputable section

open scoped ContDiff Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean.BanachJetActions

open DerivativeSmoothVectors

universe uA uE

variable {A : Type uA} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]

local notation "I" => 𝓘(ℝ, A)
local notation:max "D" R:max => DerivativeSmoothVectors I R

private def diagonalRepresentation (R : Aˣ →* (E →L[ℂ] E)) (m : ℕ) :
    Aˣ →* ((Fin m → E) →L[ℂ] (Fin m → E)) where
  toFun g := ContinuousLinearMap.pi fun i =>
    (R g).comp (ContinuousLinearMap.proj (R := ℂ) i)
  map_one' := ContinuousLinearMap.ext fun x => funext fun i => by
    change R 1 (x i) = x i
    simp
  map_mul' g h := ContinuousLinearMap.ext fun x => funext fun i => by
    change R (g * h) (x i) = R g (R h (x i))
    rw [map_mul, mul_apply_eq_comp]

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
private theorem isContinuousRepresentation_diagonal (R : Aˣ →* (E →L[ℂ] E))
    (hR : IsContinuousRepresentation R) (m : ℕ) :
    IsContinuousRepresentation (diagonalRepresentation R m) := by
  change Continuous (fun p : Aˣ × (Fin m → E) => fun i => R p.1 (p.2 i))
  exact continuous_pi fun i => hR.comp (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))

private theorem isSmoothVector_diagonal_iff (R : Aˣ →* (E →L[ℂ] E))
    {m : ℕ} (x : Fin m → E) :
    IsSmoothVector I (diagonalRepresentation R m) x ↔ ∀ i, IsSmoothVector I R (x i) :=
  contMDiff_pi_module_iff

private theorem exists_diagonalSmoothEquiv (R : Aˣ →* (E →L[ℂ] E)) (m : ℕ) :
    ∃ e : D (diagonalRepresentation R m) ≃L[ℂ] (Fin m → D R), ∀ x i,
      derivativeCLM I R [] (e x i) = (derivativeCLM I (diagonalRepresentation R m) [] x) i := by
  let S := diagonalRepresentation R m
  let p (i : Fin m) : (Fin m → E) →L[ℂ] E := ContinuousLinearMap.proj i
  have hp (i : Fin m) (g : Aˣ) (x : Fin m → E) : p i (S g x) = R g (p i x) := rfl
  let T : D S →L[ℂ] (Fin m → D R) := ContinuousLinearMap.pi fun i =>
    SmoothIntertwiner.derivativeMap I S R (p i) (hp i)
  have hT (w : List A) (x : D S) (i : Fin m) :
      derivativeCLM I R w (T x i) = (derivativeCLM I S w x) i :=
    SmoothIntertwiner.derivativeCoordinates_derivativeMapLinear I S R (p i) (hp i) x w
  have hTi : Function.Injective T := by
    intro x y he
    apply (toSmooth I S).injective
    apply Subtype.ext
    funext i
    exact ((hT [] x i).symm.trans (congrArg (fun f : Fin m → D R => derivativeCLM I R [] (f i)) he)).trans
      (hT [] y i)
  have hTs : Function.Surjective T := by
    intro y
    let z (i : Fin m) : E := derivativeCLM I R [] (y i)
    have hz : IsSmoothVector I S z :=
      (isSmoothVector_diagonal_iff R z).mpr fun i => (toSmooth I R (y i)).prop
    let x := (toSmooth I S).symm ⟨z, hz⟩
    refine ⟨x, funext fun i => (toSmooth I R).injective (Subtype.ext ?_)⟩
    change derivativeCLM I R [] (T x i) = z i
    rw [hT]
    change ((toSmooth I S x).val) i = z i
    rw [show toSmooth I S x = ⟨z, hz⟩ from LinearEquiv.apply_symm_apply _ _]
  let e := LinearEquiv.ofBijective T.toLinearMap ⟨hTi, hTs⟩
  refine ⟨{ toLinearEquiv := e, continuous_toFun := T.continuous, continuous_invFun := ?_ }, hT []⟩
  apply (isEmbedding_derivativeCoordinates I S).isInducing.continuous_iff.mpr
  apply continuous_pi
  intro w
  apply continuous_pi
  intro i
  have he (y : Fin m → D R) : (derivativeCLM I S w (e.symm y)) i = derivativeCLM I R w (y i) := by
    rw [← hT]
    exact congrArg (fun f : Fin m → D R => derivativeCLM I R w (f i)) (e.apply_symm_apply y)
  change Continuous (fun y => (derivativeCLM I S w (e.symm y)) i)
  simp_rw [he]
  exact (derivativeCLM I R w).continuous.comp (continuous_apply i)

variable [FiniteDimensional ℝ A] [CompleteSpace E]
  (ρ : Aˣ → ℕ → E →L[ℂ] E) (hρ : IsCoefficientAction ρ)

local notation "R₀" => constantRepresentation ρ hρ

/-- Genuine smooth finite Banach jets carry the product of the base word topologies,
with the original coefficients as the underlying Banach values. -/
def BanachJetTopologyStatement : Prop :=
  have := ‹FiniteDimensional ℝ A›;
  have := ‹CompleteSpace E›;
  (∀ d : ℕ, Continuous (fun p : Aˣ × E => ρ p.1 d p.2)) →
    (∀ d x, IsSmoothVector I R₀ x → ContMDiff I 𝓘(ℝ, E) ∞ (fun g => ρ g d x)) →
    ∀ m : ℕ, ∃ e : D (jetRepresentation ρ m hρ) ≃L[ℂ] (Fin m → D R₀),
      ∀ x i, derivativeCLM I R₀ [] (e x i) = (derivativeCLM I (jetRepresentation ρ m hρ) [] x) i

theorem banachJetTopology : BanachJetTopologyStatement ρ hρ := by
  intro hc hs m
  let S := jetRepresentation ρ m hρ
  let T := diagonalRepresentation R₀ m
  have heq : smoothVectors I S = smoothVectors I T :=
    Submodule.ext fun x => (isSmoothVector_jet_iff ρ hρ hs x).trans
      (isSmoothVector_diagonal_iff R₀ x).symm
  obtain ⟨e, he⟩ := smoothCommonValueTopology S T
    (isContinuousRepresentation_jet ρ m hρ hc) (isContinuousRepresentation_diagonal R₀ (hc 0) m) heq
  obtain ⟨d, hd⟩ := exists_diagonalSmoothEquiv R₀ m
  refine ⟨e.trans d, fun x i => ?_⟩
  change derivativeCLM I R₀ [] (d (e x) i) = _
  exact (hd (e x) i).trans (congrFun (he x) i)

end Langlands.Archimedean.BanachJetActions
