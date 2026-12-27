import Langlands.Endoscopy.Cover.EndoscopicPair
import Langlands.Endoscopy.Cover.TitsLift
import Langlands.Endoscopy.Cover.HyperCocycle
import Langlands.Endoscopy.Cover.GaugeInflation
import Langlands.Endoscopy.TransferFactor.DualTitsTwist

/-! # The label of the endoscopic double cover -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace Langlands.Endoscopy.Cover

open _root_.AlgebraicGeometry GroupScheme Parameter TransferFactor Multiplicative
open scoped _root_.CategoryTheory.MonObj Classical

universe u

/-- The first coordinate is the defect of the fixed section. The second
coordinate measures its action on the given simple root parametrizations. -/
def IsEndoscopicLabel {W Y N I : Type u} [Group W] [TopologicalSpace W]
    [AddCommGroup Y] [AddCommGroup N] {n : ℕ}
    {ρ : Representation ℤ W Y} {τ : Representation ℤ W N} (f : τ.IntertwiningMap ρ)
    (e : Module.Basis I ℤ N) (π : W →* Equiv.Perm I) (j : DualPoints Y →* ComplexGL n)
    (m : W → ComplexGL n) (U : I → ℂ → ComplexGL n) (p : HyperCocycle f) : Prop :=
  (∀ σ δ, m σ * m δ =
    j (TwoCocycle.eval ρ (HyperCocycle.fst f p) (σ, δ)) * m (σ * δ)) ∧
  RootMultiplier U π m (fun σ i => HyperCocycle.snd f p σ (ofAdd (e i)))

/-- Construct (3.1.3) for a pinned matrix realization with the signed
action on unit points of the adapted pinning. -/
def EndoscopicLabelStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K]
    (W : Type u) [Group W] [TopologicalSpace W] [ContinuousMul W]
    (n : ℕ) (A B : Subgroup (ComplexGL n × W))
    (H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom H.X.hom]
    [LocallyOfFiniteType H.X.hom] (d : GaloisPinningData F K H) (q : W →* (K ≃ₐ[F] K))
    (I X : Type u) [Fintype I] [AddCommGroup X]
    (P : RootPairing I ℤ X (cocharacterLattice d.toSplitPinning.torus)) [P.IsReduced]
    (b : P.Base) (δ : (K ≃ₐ[F] K) →* RootPairing.Aut P)
    (j : PinnedDualTorus d →* ComplexGL n)
    (x : I → Multiplicative ℂ →* ComplexGL n)
    (y : d.rootIndex → Multiplicative ℂ →* ComplexGL n) (s : W → ComplexGL n),
    let ρ := cocharacterLattice.galoisRepresentation F K d.torus
    ∀ (D : DualTits.TwistData A P b ρ δ q j x s),
    let m := fun σ => D.lift σ * s σ
    let R := d.toSplitPinning.rootDatum
    let a := d.toSplitPinning.base
    let U := fun (i : a.support) (r : ℂ) => y i.val (ofAdd r)
    ∀ (N : Type u) [AddCommGroup N] (τ : Representation ℤ W N)
      (f : τ.IntertwiningMap (ρ.comp q)) (e : Module.Basis a.support ℤ N)
      (π : W →* Equiv.Perm a.support),
      B ≤ A → IsDualGroupData B d q j y → IsLocallyConstant m →
      (∀ i : a.support, f (e i) = R.coroot i) →
      (∀ σ i, τ σ (e i) = e (π σ i)) → IsLocallyConstant π →
      (∀ σ i, m σ * U ((π σ)⁻¹ i) 1 * (m σ)⁻¹ = U i 1 ∨
        m σ * U ((π σ)⁻¹ i) 1 * (m σ)⁻¹ = (U i 1)⁻¹) →
      (∀ σ, (m σ, σ) ∈ B) ∧
      ∃ p : HyperCocycle f, IsEndoscopicLabel f e π j m U p ∧
        (∀ p', IsEndoscopicLabel f e π j m U p' → p' = p) ∧
        ∃ hp : p ^ 2 = 1,
          let z := HyperCocycle.fst f p
          let c := HyperCocycle.snd f p
          (∃ hz : z ^ 2 = 1,
            (hyperCharacter f p hp).comp (PontryaginDual.map (HyperCocycle.fst f)) =
              signEvaluation z hz) ∧
          (∃ l : W → DualPoints (cocharacterLattice d.toSplitPinning.torus),
            IsLocallyConstant l ∧ l 1 = 1 ∧ (∀ σ, adjointMap f (l σ) = c σ) ∧
            RootMultiplier U π (fun σ => (j (l σ))⁻¹ * m σ) 1 ∧
            ∀ σ v, correctedFactor (ρ.comp q) z l σ v ∈ (adjointMap f).ker) ∧
          ∀ r : a.support → ℂˣ, (∀ i, r i ^ 2 = 1) →
            ∃ p' : HyperCocycle f, IsEndoscopicLabel f e π j m (scaleRoots U r) p' ∧
              hyperClass f p = hyperClass f p' ∧
              ∃ hp' : p' ^ 2 = 1,
                (hyperCharacter f p hp).comp (PontryaginDual.map (hyperClass f)) =
                (hyperCharacter f p' hp').comp (PontryaginDual.map (hyperClass f))

end Langlands.Endoscopy.Cover
