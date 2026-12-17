import Langlands.Ngo.Counting.LocalMass
import Langlands.Ngo.Counting.TransporterClass
import Langlands.Ngo.Counting.InertiaTransport
import Langlands.Ngo.Counting.TwistedClass

/-! # Local mass for a character of Galois cohomology -/

namespace Langlands.Ngo.Counting

open CategoryTheory MeasureTheory MulAction TwistedCoset GroupTheory
open GroupoidCardinality Endoscopy.ActionOrbital Endoscopy.LocalDuality
open Endoscopy.TwistedConjugacy Endoscopy.StableOrbit

universe u v w t r i l a c n

/-- Local weighted mass for the character transported by Frobenius evaluation.
The class used for the count is intrinsic to the twisted groupoid. -/
def CharacterMassStatement : Prop :=
  ∀ (Γ : Type r) [Group Γ] [TopologicalSpace Γ] (I : Subgroup Γ) (Fr : Γ)
    (B : Type u) [Group B] [MulDistribMulAction Γ B] (X : Type v) [MulAction Γ X] [MulAction B X]
    [SMulDistribClass Γ B X] (x : fixedPoints Γ X) [Finite (RationalClasses B x)]
    (h : ∀ b : B, IsLocallyConstant (fun γ : Γ => γ • b)) (A : OrbitalFamily B x)
    (H : Type a) [CommGroup H] [MulDistribMulAction Γ H] (α : isotropy B x ≃* H)
    (hα : ∀ (γ : Γ) b, α (γ • b) = γ • α b), TrivialOnInertia I H →
    ∀ (G : Type w) [Group G] (σ : G ≃* G) (J : fixedGroup I B →* G),
    (∀ u : fixedGroup I B, ∃ v : fixedGroup I B, v.val = Fr • u.val ∧ J v = σ (J u)) →
    ∀ (Y : Type t) [MulAction G Y] (θ : Y ≃ Y),
    (∀ g y, θ (g • y) = σ g • θ y) →
    let F := ↥(fixedGroup Γ B)
    let Q := ↥(rational σ)
    ∀ [TopologicalSpace F] [IsTopologicalGroup F] [MeasurableSpace F] [BorelSpace F]
      [T2Space F] [TopologicalSpace Q] [IsTopologicalGroup Q] [MeasurableSpace Q]
      [BorelSpace Q] (E : F ≃ₜ* Q) (f : fixedPoints Γ X ≃ {y : Y // θ y = y}),
      (∀ a : F, ∀ p q : fixedPoints Γ X, a • p.val = q.val ↔ E a • (f p).val = (f q).val) →
      let y := (f x).val
      (∀ (d : F) (u : fixedGroup I B), u.val = d.val → J u = (E d).val) →
      (∀ (u : fixedGroup I B) (p : fixedPoints Γ X), u.val • x.val = p.val ↔ J u • y = (f p).val) →
      (∀ p : fixedPoints Γ X, (f p).val ∈ orbit G y → p.val ∈ orbit B x.val) →
      ∀ (K : Subgroup F) (L : Subgroup G) (U : Set X) (V : Set Y)
        (hL : ∀ k ∈ L, σ k ∈ L), (∀ k ∈ L, ∃ a ∈ L, k * σ a = a) →
        (∀ k ∈ L, ∀ z ∈ V, k • z ∈ V) →
        (∀ a, E a ∈ integral σ L ↔ a ∈ K) →
        (∀ p : fixedPoints Γ X, (f p).val ∈ V ↔ p.val ∈ U) →
        ∀ (P : Type i) [CommGroup P] (s : P ≃* P) (φ : stabilizer G y →* P),
        Function.Surjective φ →
        (∀ a, ∃ d, d.val = σ a.val ∧ φ d = s (φ a)) →
        (∀ a ∈ φ.ker, ∃ d ∈ φ.ker, a.val * σ d.val = d.val) →
        ∀ (R : Type n) [CommGroup R] (j : fixedGroup I H →* R) (b : R ≃* stabilizer G y),
        (∀ (a : fixedGroup I H) (u : fixedGroup I B) (d : isotropy B x),
          u.val = d.val → a.val = α d → (b (j a)).val = J u) →
        ∀ e : LocallyConstantH1 Γ H ≃* CommGroup.torsion (TwistCoinvariants s),
        IsFrobeniusComparison I Fr j s (φ.comp b.toMonoidHom) e →
        ∀ (C : Type c) [CommGroup C] [Group.FG C] (sC : C ≃* C) (q : P →* C),
        Function.Surjective q → (∀ p, q (s p) = sC (q p)) →
        (∀ k, q k = 1 → ∃ d, q d = 1 ∧ d * (s d)⁻¹ = k) →
        ∀ (M : Type l) [MulAction P M] (τ : M ≃ M) (he : ∀ a m, τ (a • m) = s a • τ m)
          [Finite (Skeleton (TwistedGroupoid s τ he))] (D : M ≃ ↥(locus L y V)),
        (∀ m, (D (τ m)).val = twist σ L hL 1 (D m).val) →
        (∀ a m, (D (φ a • m)).val = a.val • (D m).val) →
        let T := stabilizer Q y
        let N := (φ.comp (includeStabilizer σ y)).ker
        ∀ (dg : Measure F) [dg.IsHaarMeasure] (dt : Measure T)
          [dt.IsHaarMeasure] [dt.IsMulRightInvariant] (ι : T →* isotropy B x),
          IsOpen (K : Set F) → IsCompact (K : Set F) → dg (K : Set F) = 1 →
          IsOpen (N : Set T) → IsCompact (N : Set T) →
          IsNormalized B x ι dg dt A →
          (∀ a, (ι a).val = (E.symm a.val).val) →
          ∃ (hf : GroupoidCardinality.IsFinite (TwistedGroupoid s τ he))
            (cl : Weight (TwistedGroupoid s τ he) (CommGroup.torsion (TwistCoinvariants s))),
            (∀ z, (cl.val z).val = GroupTheory.twistClass s z.back.twist) ∧
            (∀ z, ∃ k : Kernel B x, e (mapContinuousH1 α.toMonoidHom hα k.val) = cl.val z) ∧
            ∀ κ : LocallyConstantH1 Γ H →* ℂˣ,
              weightedCard hf (classWeight cl (κ.comp e.symm.toMonoidHom)) =
                (dt.real (N : Set T) : ℂ) * kappaOrbitalIntegral B x h A
                  (fun k => (κ (mapContinuousH1 α.toMonoidHom hα k) : ℂ)) (unitTest U)

end Langlands.Ngo.Counting
