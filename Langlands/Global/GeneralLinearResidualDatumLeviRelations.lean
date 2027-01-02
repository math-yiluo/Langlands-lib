import Langlands.Representation.NormalizedIntertwining.Archimedean.JointRelations
import Langlands.Global.Factors.CuspidalPairEisensteinPadicSemilocalSection
import Langlands.Global.Factors.CuspidalPairFactorData
import Langlands.Automorphic.PresentedLocalCategory
import Langlands.Representation.Smooth.Schur.Proof

/-! # Relations on the finite and archimedean Levi groups -/

noncomputable section
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Langlands.FiniteTensor.HasFiniteInterpolation

variable {k : Type*} [Field k] {ι : Type*} [Fintype ι] {G V : ι → Type*} [∀ i, Group (G i)]
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

/-- Independent group actions interpolate arbitrary operators on the tensor
product whenever each factor action has that property. -/
theorem of_external (ρ : ∀ i, Representation k (G i) (V i))
    (h : ∀ i, HasFiniteInterpolation (Set.range (ρ i))) :
    HasFiniteInterpolation (Set.range (external ρ)) := by
  classical
  refine of_slots (fun i => Set.range (ρ i)) h ?_
  rintro i _ ⟨g,rfl⟩
  exact Algebra.subset_adjoin ⟨Pi.mulSingle i g, external_mulSingle ρ i g⟩

variable {H U : Type*} [Group H] [AddCommGroup U] [Module k U]
  {J K : Type*} [Fintype J] [Fintype K] {Z : Type*} [AddCommGroup Z] [Module k Z]

/-- An equality on a common group orbit holds after every simultaneous
endomorphism of the input space. -/
theorem sum_eq_of_orbit {ρ : Representation k H U} (h : HasFiniteInterpolation (Set.range ρ))
    (L : J → U →ₗ[k] Z) (R : K → U →ₗ[k] Z) (T : Module.End k U)
    {x : J → U} {y : K → U}
    (he : ∀ g, ∑ j, L j (ρ g (x j)) = ∑ j, R j (ρ g (y j))) :
    ∑ j, L j (T (x j)) = ∑ j, R j (T (y j)) := by
  let lift (l : U →ₗ[k] Z) := LinearMap.pi fun g => l.comp (ρ g)
  have e : ∑ j, lift (L j) (T (x j)) = ∑ j, lift (R j) (T (y j)) := by
    refine h.sum_eq (fun j => lift (L j)) (fun j => lift (R j)) ?_ T ?_
    · rintro _ ⟨a,rfl⟩ u v huv
      ext g
      simpa only [Finset.sum_apply, lift, LinearMap.pi_apply, LinearMap.comp_apply,
        map_mul, Module.End.mul_apply] using congrFun huv (g * a)
    · ext g
      simpa only [Finset.sum_apply, lift, LinearMap.pi_apply, LinearMap.comp_apply] using he g
  simpa only [Finset.sum_apply, lift, LinearMap.pi_apply, LinearMap.comp_apply,
    map_one, Module.End.one_apply] using congrFun e 1

end Langlands.FiniteTensor.HasFiniteInterpolation

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.GeneralLinear Stages FiniteTensor

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {𝕜 : ι → Type} [∀ i, RCLike (𝕜 i)]
  {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  {N : ℕ} {B : BlockShape N} {π : ∀ i, Blocks (𝕜 i) B}
  {H U : Type*} [Group H] [AddCommGroup U] [Module ℂ U]
  {J K : Type*} [Fintype J] [Fintype K]

private local instance {F : Type} [RCLike F] {σ : Blocks F B} :
    AddCommGroup (LeviCoefficients σ) := Module.addCommMonoidToAddCommGroup ℂ

/-- Joint relations on a group orbit allow independent endomorphisms in the
group variable and each archimedean Levi coefficient. -/
theorem IsJointRealization.sum_eq_map_of_orbit (hπ : ∀ i j, (π i j).IsIrreducibleAdmissible)
    {Θ : JointCoefficients W π →ₗ[ℂ] (JointLevi 𝕜 B → ℂ)}
    {Ψ : JointCoefficients W' π →ₗ[ℂ] (JointLevi 𝕜 B → ℂ)}
    (hΘ : IsJointRealization Θ) (hΨ : IsJointRealization Ψ)
    {ρ : Representation ℂ H U} (hρ : HasFiniteInterpolation (Set.range ρ))
    (A : Module.End ℂ U) (T : ∀ i, Module.End ℂ (LeviCoefficients (π i)))
    {L : J → U →ₗ[ℂ] W} {R : K → U →ₗ[ℂ] W'} {u : J → U} {v : K → U}
    {x : J → ∀ i, LeviCoefficients (π i)} {y : K → ∀ i, LeviCoefficients (π i)}
    (he : ∀ g m, ∑ j, Θ (L j (ρ g (u j)) ⊗ₜ PiTensorProduct.tprod ℂ (x j)) m =
      ∑ j, Ψ (R j (ρ g (v j)) ⊗ₜ PiTensorProduct.tprod ℂ (y j)) m) :
    ∀ m, ∑ j, Θ (L j (A (u j)) ⊗ₜ PiTensorProduct.tprod ℂ (fun i => T i (x j i))) m =
      ∑ j, Ψ (R j (A (v j)) ⊗ₜ PiTensorProduct.tprod ℂ (fun i => T i (y j i))) m := by
  refine IsJointRealization.sum_eq_map hπ hΘ hΨ T ?_
  intro m
  let l := fun j => Θ.comp (((TensorProduct.mk ℂ W _).flip (PiTensorProduct.tprod ℂ (x j))).comp (L j))
  let r := fun j => Ψ.comp (((TensorProduct.mk ℂ W' _).flip (PiTensorProduct.tprod ℂ (y j))).comp (R j))
  have e : ∀ g, ∑ j, l j (ρ g (u j)) = ∑ j, r j (ρ g (v j)) := by
    intro g
    ext a
    simp only [Finset.sum_apply]
    exact he g a
  have e' := congrFun (hρ.sum_eq_of_orbit l r A e) m
  simp only [Finset.sum_apply] at e'
  exact e'

end Langlands.NormalizedIntertwining.Archimedean

namespace Langlands.Global.GeneralLinearResidual
open NumberField Automorphic FiniteTensor CuspidalPairEisenstein CuspidalPairEisenstein.Semilocal
  Shahidi CuspidalPairFunctionalEquation

variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
  {r t : ℕ} {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
  (D : CuspidalSpectralPresentation.{0,0} T)
  (Dd : CuspidalSpectralPresentation.{0,0} (dualRealization T')) (S : Finset (FinitePlace F))

local notation "Bv" => Shahidi.UnramifiedSection.shape r t

/-- Independent Levi action on the two inducing factors at all selected finite places. -/
def semilocalLeviAction : Representation ℂ (∀ v : S, (Bv).Levi (FiniteCompletion F v.1))
    (⨂[ℂ] v : S, PairSpace D Dd v.1) :=
  external fun v : S => (Bv).blockTensor (pairFamily
    (SmoothRep.representation (D.localFactor v.1)) (SmoothRep.representation (Dd.localFactor v.1)))

theorem semilocalLeviAction_tprod (g : ∀ v : S, (Bv).Levi (FiniteCompletion F v.1))
    (z : ∀ v : S, PairSpace D Dd v.1) :
    semilocalLeviAction D Dd S g (PiTensorProduct.tprod ℂ z) =
      PiTensorProduct.tprod ℂ fun v : S => (Bv).blockTensor (pairFamily
        (SmoothRep.representation (D.localFactor v.1))
        (SmoothRep.representation (Dd.localFactor v.1))) (g v) (z v) :=
  external_tprod _ _ _

private theorem factor_interpolation (hD : HasIrreducibleAdmissibleComponents D)
    (v : FinitePlace F) : HasFiniteInterpolation (Set.range (D.localFactor v).representation) := by
  have hi := (D.presentation.localComponent_isIrreducible_iff D.finiteSlice.nonzero v).mp (hD v).1
  have ha := (D.presentation.localComponent_isAdmissible_iff D.finiteSlice.nonzero v).mp (hD v).2
  exact HasFiniteInterpolation.of_representation _
    fun f => (admissibleSchur_scalarEndomorphism _ ha hi f).exists

/-- Density on the full tensor of pairs, including operators that exchange
isomorphic blocks. -/
theorem semilocalLeviAction_interpolation (hD : HasIrreducibleAdmissibleComponents D)
    (hDd : HasIrreducibleAdmissibleComponents Dd) :
    HasFiniteInterpolation (Set.range (semilocalLeviAction D Dd S)) := by
  unfold semilocalLeviAction
  apply HasFiniteInterpolation.of_external
  intro v
  let σ := pairFamily (SmoothRep.representation (D.localFactor v.1))
    (SmoothRep.representation (Dd.localFactor v.1))
  have eq : (Bv).blockTensor σ = external σ := by
    apply MonoidHom.ext
    exact blockTensor_eq_map _ _
  rw [eq]
  apply HasFiniteInterpolation.of_external
  intro i
  fin_cases i
  · exact factor_interpolation D hD v.1
  · exact factor_interpolation Dd hDd v.1

end Langlands.Global.GeneralLinearResidual
