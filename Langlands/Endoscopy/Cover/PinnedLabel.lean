import Langlands.Endoscopy.Cover.AdaptedPinning
import Langlands.Endoscopy.Cover.PinnedLattice
import Langlands.Endoscopy.Cover.EndoscopicLabel

/-! # The two-torsion class of the endoscopic cover -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

open Generic LocalDuality Parameter Rigid TransferFactor

universe u

/-- A nonempty family of pinnings determines a common label modulo
coboundaries of adjoint torus points of order dividing two. -/
def HasCommonLabel {Γ N Y J : Type u} [Group Γ] [TopologicalSpace Γ]
    [AddCommGroup N] [AddCommGroup Y] {n : ℕ}
    {τ : Representation ℤ Γ N} {ρ : Representation ℤ Γ Y} (f : τ.IntertwiningMap ρ)
    (e : Module.Basis J ℤ N) (π : Γ →* Equiv.Perm J) (j : DualPoints Y →* ComplexGL n)
    (m : Γ → ComplexGL n) (Q : (J → ℂ → ComplexGL n) → Prop) : Prop :=
  (∃ U, Q U) ∧ ∀ U, Q U → ∃ p : HyperCocycle f, IsEndoscopicLabel f e π j m U p ∧
    (∀ p', IsEndoscopicLabel f e π j m U p' → p' = p) ∧
    ∃ hp : p ^ 2 = 1,
      ∀ U', Q U' → ∀ p', IsEndoscopicLabel f e π j m U' p' →
        HyperCocycle.fst f p = HyperCocycle.fst f p' ∧
        (∃ t : DualPoints N, t ^ 2 = 1 ∧ ∀ σ,
          (HyperCocycle.snd f p σ)⁻¹ * HyperCocycle.snd f p' σ = t * dualAct τ σ t⁻¹) ∧
        hyperClass f p = hyperClass f p' ∧
        ∃ hp' : p' ^ 2 = 1,
          (hyperCharacter f p hp).comp (PontryaginDual.map (hyperClass f)) =
          (hyperCharacter f p' hp').comp (PontryaginDual.map (hyperClass f))

/-- Lemma 3.1.2 and (3.1.3) for the given common torus and relative Weyl action. -/
def PinnedLabelStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    (H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom H.X.hom]
    [LocallyOfFiniteType H.X.hom] (hH : IsConnectedReductive H) (d : GaloisPinningData F K H)
    (I : Type u) [Fintype I] (P : SplitPairing F K d.torus I) [P.IsReduced] (b : P.Base)
    (L : MatrixLGroup (K ≃ₐ[F] K)) (D : PinnedDualGroup P b L)
    (δ : (K ≃ₐ[F] K) →* RootPairing.Aut P) (s : (K ≃ₐ[F] K) → ComplexGL L.n)
    (B : Subgroup (ComplexGL L.n × (K ≃ₐ[F] K)))
    (y : d.rootIndex → Multiplicative ℂ →* ComplexGL L.n),
    let j := D.torusEmbedding
    let ρ := torusAction F K d.torus
    let q := MonoidHom.id (K ≃ₐ[F] K)
    ∀ V : DualTits.TwistData L.group P b ρ δ q j D.rootEmbedding s,
    B ≤ L.group → IsDualGroupData B d q j y → IsLocallyConstant s →
    let m := fun σ => V.lift σ * s σ
    let a := pinnedChoice d hH
    let f := scLatticeMap F K H a
    let R := d.toSplitPinning.rootDatum
    let c := d.toSplitPinning.base
    IsLocallyConstant m ∧ (∀ σ, (m σ, σ) ∈ B) ∧
    (∀ σ t, m σ * j t * (m σ)⁻¹ = j (dualAct ρ σ t)) ∧
    ∃ (e : Module.Basis c.support ℤ (a.scLattice K))
      (π : (K ≃ₐ[F] K) →* Equiv.Perm c.support),
      (∀ i : c.support, f (e i) = R.coroot i) ∧ IsLocallyConstant π ∧
      (∀ σ i, torusAction F K a.scTorus σ (e i) = e (π σ i)) ∧
      HasCommonLabel f e π j m (fun U => ∃ Z y', IsWeakChevalley V.lifts Z ∧
        IsDualGroupData B d q j y' ∧ IsAdaptedAtOne P Z c U ∧
        U = fun i r => y' i.val (ofAdd r))

end Langlands.Endoscopy.Cover
