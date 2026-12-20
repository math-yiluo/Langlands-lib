import Langlands.Endoscopy.SimultaneousTransfer.LieFourier

noncomputable section
open Filter Topology MeasureTheory
namespace Langlands.Endoscopy.SimultaneousTransfer.LieFourier
open HarmonicAnalysis

universe u v w
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {V : Type v} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [TopologicalSpace V] [IsModuleTopology F V] [ContinuousSMul F V] [MeasurableSpace V] [BorelSpace V]
  {E : Type w} [AddCommGroup E] [Module ℂ E] (P : LieFourier F V E)

/-- Distributions on cuspidal tests whose Fourier transforms are represented
there by integration over the indicated set against the Fourier Haar measure. -/
def densities (ell : Set V) : Submodule ℂ (Module.Dual ℂ P.cusp) where
  carrier := {L | ∃ d : V → ℂ, ∀ f : P.cusp,
    IntegrableOn (fun x => d x * f.val x) ell P.μ.measure ∧
    L (P.hat f) = ∫ x in ell, d x * f.val x ∂P.μ.measure}
  zero_mem' := by
    refine ⟨fun _ => 0, fun f => ?_⟩
    simp [IntegrableOn]
  add_mem' := by
    rintro L M ⟨d, hd⟩ ⟨e, he⟩
    refine ⟨fun x => d x + e x, fun f => ?_⟩
    simp only [add_mul, LinearMap.add_apply, (hd f).2, (he f).2]
    exact ⟨(hd f).1.add (he f).1, (integral_add (hd f).1 (he f).1).symm⟩
  smul_mem' := by
    rintro c L ⟨d, hd⟩
    refine ⟨fun x => c * d x, fun f => ?_⟩
    simp only [mul_assoc, LinearMap.smul_apply, smul_eq_mul, (hd f).2]
    exact ⟨(hd f).1.const_mul c, (integral_const_mul c _).symm⟩

/-- Finite detection of the orbital germ and elliptic densities for the
Fourier transforms of the detecting distributions. -/
structure GermExpansion where
  ell : Set V
  isOpen : IsOpen ell
  cuspidal : SchwartzBruhat.supportedIn ell ≤ P.cusp
  n : ℕ
  orbital : Fin n → Module.Dual ℂ P.cusp
  detect : ∀ f : P.cusp, (∀ i, orbital i f = 0) → P.J f = 0
  density : ∀ i, orbital i ∈ P.densities ell

namespace GermExpansion
variable {P} (A : P.GermExpansion)

private theorem detected {X : Type*} [AddCommMonoid X] [Module ℂ X] {n : ℕ}
    (J : X →ₗ[ℂ] E) (onto : Function.Surjective J) (L : Fin n → Module.Dual ℂ X)
    (detect : ∀ x, (∀ i, L i x = 0) → J x = 0) : FiniteDimensional ℂ E ∧
    ∀ l : Module.Dual ℂ E, l.comp J ∈ Submodule.span ℂ (Set.range L) := by
  let : AddCommGroup X := Module.addCommMonoidToAddCommGroup ℂ
  constructor
  · let N := LinearMap.pi L
    have hk : N.ker ≤ J.ker := fun f hf => detect f fun i =>
      congrFun (show N f = 0 from hf) i
    have : FiniteDimensional ℂ (X ⧸ N.ker) := FiniteDimensional.of_injective
      N.quotKerEquivRange.toLinearMap N.quotKerEquivRange.injective
    apply FiniteDimensional.of_surjective (N.ker.liftQ J hk)
    intro y
    obtain ⟨f, rfl⟩ := onto y
    exact ⟨N.ker.mkQ f, rfl⟩
  · intro l
    apply mem_span_of_iInf_ker_le_ker
    intro f hf
    change l (J f) = 0
    rw [detect f (fun i => (Submodule.mem_iInf _).mp hf i), map_zero]

include A in
/-- The single finite family controls the dimension of the entire quotient. -/
theorem finiteDimensional : FiniteDimensional ℂ E :=
  (detected P.J P.onto A.orbital A.detect).1

theorem span (l : Module.Dual ℂ E) :
    l.comp P.J ∈ Submodule.span ℂ (Set.range A.orbital) :=
  (detected P.J P.onto A.orbital A.detect).2 l

/-- Extend the density formula from the finite family to all germ functionals. -/
def toDensity : EllipticDensity P.cusp P.transform where
  ell := A.ell
  isOpen := A.isOpen
  cuspidal := A.cuspidal
  μ := P.μ.measure
  density l := by
    have hs : Submodule.span ℂ (Set.range A.orbital) ≤ P.densities A.ell := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact A.density i
    exact hs (A.span l)

theorem approximate [ZeroDimensionalSpace V] {U : Set V} (hU : U ∈ 𝓝 (0 : V)) (x : E) :
    ∃ f ∈ A.toDensity.regular U, P.transform f = x := by
  have := A.finiteDimensional
  exact P.approximate A.toDensity hU x

end GermExpansion
end Langlands.Endoscopy.SimultaneousTransfer.LieFourier
