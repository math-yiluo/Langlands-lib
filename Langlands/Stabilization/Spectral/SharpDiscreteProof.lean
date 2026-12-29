import Langlands.Stabilization.Spectral.SharpDiscrete
import Langlands.Stabilization.Spectral.SharpLevelsProof
import Langlands.Stabilization.Spectral.AdelicStableProjectionProof

/-! # The normalized discrete distribution on sharp tensors -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Spectral

open Global GroupScheme TraceFormula.TwistedDiscrete AdelicTwist.Stability Sharp

universe v w t z

namespace Sharp.DiscreteTests

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
  {D : AdelicTwist F G} {K : AdelicLevels F G} {ram V : Finset (FinitePlace F)}
  {I : Type w} {A : GlobalAction.{t} D} {M : Type z} [AddCommGroup M] [Module ℂ M]
  {T : TraceAction A M} {B : TensorSystem T (places ram)}
  {R : DiscreteTests K B} {P : AdelicDiscreteModel D}
  {S : AdelicSpectrum.{v,w} D K ram I} {N : AdelicSpectralNorms D}
  {d : I → ℂ} {ν : CanonicalInfinitesimalCharacter F G D.smooth}

theorem sum_pure (hp : P.Realizes K S N d) (ht : ∀ g, T.trace (R.classOf g) = S.traceAt d ν g)
    (hr : ram ⊆ V) {f : A.Factors (places V)} {g : D.Test} (hg : Represents K V f g) :
    (Function.support (fun c => P.value K V ν c g 0)).Finite ∧
    HasSum (fun c => P.value K V ν c g 0) (B.value f) ∧ B.value f = S.traceAt d ν g := by
  have he : B.value f = S.traceAt d ν g := by
    rw [← ht, R.assembles V hr f g hg]
    rfl
  obtain ⟨_, hu, _⟩ := hg
  obtain ⟨hf, hs⟩ := ((adelicUnitSum S N d hp.1 g).2 V hr hu.isUnitOff).2.1 ν
  have hc : (fun c => P.value K V ν c g 0) = (fun c => S.trace (S.part d V ν c) g) :=
    funext fun c => (hp.2 V hr ν c g).2.symm
  rw [hc, he]
  exact ⟨hf, hs, rfl⟩

theorem disc_eq (hp : P.Realizes K S N d) (ht : ∀ g, T.trace (R.classOf g) = S.traceAt d ν g)
    (hr : ram ⊆ V) (f : A.Factors (places V)) :
    R.disc P ν V hr f = B.value f :=
  (sum_pure hp ht hr (R.represents V hr f)).2.1.tsum_eq

end Sharp.DiscreteTests

theorem sharpDiscrete : SharpDiscreteStatement.{v,w,t,z} := by
  intro F _ _ G _ _ _ D K ram I A M _ _ T B R P S N d ν hp ht V U hr h hu f
  have hr' : places ram ⊆ places V := Finset.disjSum_mono Finset.Subset.rfl hr
  have h' : places V ⊆ places U := Finset.disjSum_mono Finset.Subset.rfl h
  obtain ⟨hfin, hvan, hsum, hins⟩ := sharpLevels B hr' h' hu f
  have hv := DiscreteTests.disc_eq hp ht hr
  refine ⟨?_, hfin, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨hf, hs, he⟩ := DiscreteTests.sum_pure hp ht hr hg
    exact ⟨hf, hs, (hv f).trans he⟩
  · intro ξ he
    exact (hv _).trans (hvan ξ he)
  · intro hl
    exact (hv f).trans ((hsum hl).trans (tsum_congr fun χ => (hv (B.globalProject χ f)).symm))
  · intro hl χ
    exact (hv _).trans ((hins hl χ).trans (DiscreteTests.disc_eq hp ht (hr.trans h) _).symm)

end Langlands.Stabilization.Spectral
