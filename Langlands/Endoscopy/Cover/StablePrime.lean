import Langlands.Endoscopy.Cover.StableDisplacement
import Langlands.Endoscopy.Cover.PairedFibre

/-! # Prime factors in stable conjugacy coordinates -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.TransferFactor
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover
open GroupTheory
universe u v w z r

/-- Pinning function in reference coordinates at a stably conjugate ambient point.
The dual element here is the original one, before passing to the inverse datum. -/
def displacedPin {F K : Type u} [Field F] [Field K] [Algebra F K] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsSepClosure F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} (a : AlgebraicFundamentalGroup.Choice F G)
    (t : affinePoints a.torus.toGrp (CommAlgCat.of F F))
    (s : Multiplicative (a.lattice K) →* ℂˣ) {V : Type v} (pin : V → ℂ)
    (δ : affinePoints G (CommAlgCat.of F F)) (r : V) : ℂ :=
  (deltaIIIOne F K a δ t s : ℂ) * pin r

/-- In fixed torus coordinates the two covered variables have opposite central
laws. Changing the endoscopic restriction preserves the value and changing
the ambient restriction multiplies it by the stable pairing. -/
def StablePrimeStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [IsSepClosure F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} (a : AlgebraicFundamentalGroup.Choice F G)
    [IsAffineHom a.cover.X.hom] [LocallyOfFiniteType a.cover.X.hom]
    (t : affinePoints a.torus.toGrp (CommAlgCat.of F F))
    (s : Multiplicative (a.lattice K) →* ℂˣ) (κ : fixedDual (torusAction F K a.scTorus)),
    CentralizerLeTorus F K a t → κ.val = scRestriction F K a s →
    let S := affinePoints a.torus.toGrp (CommAlgCat.of F F)
    let N := affinePoints G (CommAlgCat.of F F)
    ∀ [TopologicalSpace S] {V : Type v} [Group V] {D E : Type w} [Group D] [Group E]
      [TopologicalSpace D] [TopologicalSpace E] {A : Type z} [Group A]
      {Y Z : Type r} [Group Y] [Group Z] [TopologicalSpace Y] [TopologicalSpace Z]
      {M : Type u} [Group M] {n : ℕ}
      (R : GroupExtension (rootsOfUnity 2 ℂ) V S)
      (H : GroupExtension (rootsOfUnity n ℂ) D S) (B : GroupExtension (rootsOfUnity n ℂ) E S)
      (X : GroupExtension (rootsOfUnity n ℂ) A S)
      (C : GroupExtension (rootsOfUnity n ℂ) Y M) (J : GroupExtension (rootsOfUnity n ℂ) Z N)
      (π : Pullback H.rightHom B.rightHom →* A) (pin : V → ℂ)
      (I : Pullback R.rightHom X.rightHom →* ℂˣ), IsPairedPrime R H B X π pin I →
      ∀ (ε : ℂ) (d : S →* M) (e : S →* N) (i : D →* Y) (j : E →* Z),
        CartesianCover C H d i → CartesianCover J B e j →
        ∀ k, ConjugatesToReference F K a t (e t) k →
        let P := displacedPin a t s pin
        let Δ := fun (l : D →* Y) (m : E →* Z) (δ : N) =>
          pairedFibre H B l m t (pairedPrime R H B X π (P δ) I ε)
        let f := Δ i j (e t)
        (∀ y z, f y z = (deltaIIIOne F K a (e t) t s⁻¹ : ℂ) *
          pairedFibre H B i j t (pairedPrime R H B X π pin I ε) y z) ∧
        (∀ z, (fun y => f y z) ∈ antiGenuineSpace C (rootsOfUnity n ℂ).subtype) ∧
        (∀ y, f y ∈ genuineSpace J (rootsOfUnity n ℂ).subtype) ∧
        ∀ (p : Pullback H.rightHom B.rightHom), H.rightHom p.val.1 = t →
          ∀ (d' : S →* M) (i' : D →* Y), CartesianCover C H d' i' →
            let b := f (i p.val.1) (j p.val.2)
            Δ i' j (e t) (i' p.val.1) (j p.val.2) = b ∧
            ∀ (e' : S →* N) (j' : E →* Z), CartesianCover J B e' j' →
              ∀ k', ConjugatesToReference F K a t (e' t) k' →
                let paired := fun v : ℂˣ => ∃ c, IsStableDisplacement F K a t (e t) (e' t) c ∧
                  HasTorusValue F K a.scTorus κ c v
                (∃! v, paired v) ∧ ∀ v, paired v →
                  Δ i' j' (e' t) (i' p.val.1) (j' p.val.2) = (v : ℂ) * b

end Langlands.Endoscopy.Cover
