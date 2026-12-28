import Langlands.GroupScheme.Lie.RingBracketBaseChange
import Langlands.GroupScheme.Lie.SmoothScalarExtension
import Langlands.GroupScheme.Dynamic.AdjointDeterminantModelIndependence

/-! # The adjoint endomorphism on a fibre of a smooth affine group scheme -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace Langlands.GroupScheme.Lie

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

private theorem conjugate_ad {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {U W : Type u} [LieRing U] [LieAlgebra R U] [LieRing W] [LieAlgebra S W]
    (f : U → W) (hf : ∀ X Y, f ⁅X,Y⁆ = ⁅f X,f Y⁆)
    (E : S ⊗[R] U ≃ₗ[S] W) (hE : ∀ a X, E (a ⊗ₜ[R] X) = a • f X) (X : U) :
    E.conj ((LieAlgebra.ad R U X).baseChange S) = LieAlgebra.ad S W (f X) := by
  apply LinearMap.ext
  intro Z
  obtain ⟨t, rfl⟩ := E.surjective Z
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul a Y =>
    rw [LinearMap.baseChange_tmul, hE, hE, map_smul]
    exact congrArg (a • ·) (hf X Y)

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {G : GroupScheme (Spec (CommRingCat.of R))} [IsAffineHom G.X.hom]
  {H : GroupScheme (Spec (CommRingCat.of S))} [IsAffineHom H.X.hom]
  (e : (GroupScheme.baseChange (algebraBaseMap R S)).obj G ≅ H)

local notation "Gₛ" => Functor.obj (GroupScheme.baseChange (algebraBaseMap R S)) G
local notation "V" => Additive (lieKernel G (CommRingCat.of R))

private local instance : IsAffineHom (Gₛ).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap R S))
  infer_instance

attribute [local instance] kernelRingLie kernelRingAlgebra

/-- A vector on the base group, carried to the indicated fibre by changing
coefficients, undoing the pullback comparison and applying the given isomorphism. -/
def fibreVector (X : V) : Additive (lieKernel H S) :=
  lieKernelLinearEquiv e S ((kernelBaseChangeLinearEquiv R S G S).symm
    (lieKernelMapLinear G (Algebra.ofId R S) X))

theorem fibreVector_lie (X Y : V) : fibreVector e ⁅X,Y⁆ = ⁅fibreVector e X, fibreVector e Y⁆ := by
  let f := (ringBaseChangeLieEquiv R S G S).symm
  let i := lieKernelMapLinear G (Algebra.ofId R S)
  change targetMapLinear e.hom S (f (i ⁅X,Y⁆)) =
    ⁅targetMapLinear e.hom S (f (i X)), targetMapLinear e.hom S (f (i Y))⁆
  have hi : i ⁅X,Y⁆ = ⁅i X,i Y⁆ :=
    lieKernelMapLinear_lie (G := G) (Algebra.ofId R S) X Y
  rw [hi, LieEquiv.map_lie]
  exact targetMapLinear_lie e.hom _ _

variable [Smooth G.X.hom]

/-- The Lie module on a smooth model, extended to the coefficient ring and
identified with the Lie algebra of the given fibre. -/
def smoothFibreEquiv : S ⊗[R] V ≃ₗ[S] Additive (lieKernel H S) :=
  (smoothKernelScalarExtension G S).trans
    ((kernelBaseChangeLinearEquiv R S G S).symm.trans (lieKernelLinearEquiv e S))

theorem smoothFibreEquiv_tmul (a : S) (X : V) :
    smoothFibreEquiv e (a ⊗ₜ[R] X) = a • fibreVector e X := by
  let j := (kernelBaseChangeLinearEquiv R S G S).symm.trans (lieKernelLinearEquiv e S)
  change j (smoothKernelScalarExtension G S (a ⊗ₜ[R] X)) = _
  rw [smoothKernelScalarExtension_tmul G S a X]
  exact j.map_smul a _

/-- Conjugating the base change of the adjoint gives the adjoint of the fibre vector. -/
theorem smoothFibreEquiv_conj_ad (X : V) :
    (smoothFibreEquiv e).conj ((LieAlgebra.ad R V X).baseChange S) =
      LieAlgebra.ad S _ (fibreVector e X) :=
  conjugate_ad (R := R) (S := S) (fibreVector e) (fibreVector_lie e)
    (smoothFibreEquiv e) (smoothFibreEquiv_tmul e) X

end Langlands.GroupScheme.Lie
