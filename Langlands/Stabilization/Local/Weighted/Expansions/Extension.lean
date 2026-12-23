import Langlands.Stabilization.Local.Weighted.Expansions.Sigma

/-! # Transport of orbital and stable coefficients under a change of fibre -/

open Classical Filter Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped TensorProduct

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v w x y z

/-- The ordinary square of MW II.3.6 in common root coordinates. The fibre map
can mix orbital generators if their class weights agree. -/
def RhoTransportStatement : Prop :=
  ∀ (A C : Tests.{u,v}) (p : Filter A.Index) (q : Filter C.Index)
    (L : geometricAt A p →ₗ[ℂ] geometricAt C q)
    (B G : Tests.{u,v}) (r : B.Q →ₗ[ℂ] A.Q) (t : G.Q →ₗ[ℂ] C.Q)
    (κ η : Type z) (D : Module.Basis κ ℂ (geometricAt A p))
    (H : Module.Basis η ℂ (geometricAt C q)),
    (∀ f, ∃ g, ∀ j, (L (D j)).val (t f) = (D j).val (r g)) →
    ∀ (F : Type y) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] [CharZero F] (N : ℕ) (I : Type) [Fintype I]
      (S : Finset (I → ℤ)) (n : ℕ) (J : Submodule ℤ (I → ℤ))
      (b : κ → Finset (I → ℤ) → ℝ) (c : η → Finset (I → ℤ) → ℝ)
      (hb : ∀ j, germ F I (rationalClassSum F N S n J (b j)) ∈ rationalU F N S n J)
      (hc : ∀ k, germ F I (rationalClassSum F N S n J (c k)) ∈ rationalU F N S n J),
      (∀ j k, H.repr (L (D j)) k ≠ 0 → ∀ R ∈ basesIn S n J, b j R = c k R) →
      ∃ h : orbitalAnn p r ≤ (orbitalAnn q t).comap L,
        let P := ((orbitalAnn p r).mapQ (orbitalAnn q t) L h).lTensor (rationalU F N S n J)
        P ∘ₗ rationalRhoJ F N p r D S n J b hb = rationalRhoJ F N q t H S n J c hc ∘ₗ L ∧
        (Function.Surjective L → ∃! ρ, P ∘ₗ rationalRhoJ F N p r D S n J b hb = ρ ∘ₗ L)

set_option maxHeartbeats 900000 in
/-- The recursive term descends along a surjection of stable fibres. The maps
on the smaller endoscopic quotients use their own induction kernels. -/
def SigmaTransportStatement : Prop :=
  ∀ (A C : Tests.{u,v}) (p : Filter A.Index) (q : Filter C.Index)
    (s : A.Index → A.Index →₀ ℂ) (d : C.Index → C.Index →₀ ℂ)
    (L : geometricAt A p →ₗ[ℂ] geometricAt C q)
    (l : stableFibre p s →ₗ[ℂ] stableFibre q d), Function.Surjective l →
    L ∘ₗ forgetStable p s = forgetStable q d ∘ₗ l →
    ∀ (B G : Tests.{u,v}) (r : B.Q →ₗ[ℂ] A.Q) (t : G.Q →ₗ[ℂ] C.Q)
      (κ η : Type z) (D : Module.Basis κ ℂ (geometricAt A p))
      (H : Module.Basis η ℂ (geometricAt C q)),
      (∀ f, ∃ g, ∀ j, (L (D j)).val (t f) = (D j).val (r g)) →
      ∀ (F : Type y) [Field F] [ValuativeRel F] [TopologicalSpace F]
        [IsNonarchimedeanLocalField F] [CharZero F] (N : ℕ) (I : Type) [Fintype I]
        (S : Finset (I → ℤ)) (n : ℕ) (J : Submodule ℤ (I → ℤ))
        (b : κ → Finset (I → ℤ) → ℝ) (c : η → Finset (I → ℤ) → ℝ)
        (hb : ∀ j, germ F I (rationalClassSum F N S n J (b j)) ∈ rationalU F N S n J)
        (hc : ∀ k, germ F I (rationalClassSum F N S n J (c k)) ∈ rationalU F N S n J),
        (∀ j k, H.repr (L (D j)) k ≠ 0 → ∀ R ∈ basesIn S n J, b j R = c k R) →
        ∀ (W : Type w) [Group W] [TopologicalSpace W] (ι : Type x) [Fintype ι]
          (E : ι → WeightedTransfer B W) (S' : ι → Finset (I → ℤ))
          (B' G' : ι → Tests.{u,v}) (r' : ∀ i, (B' i).Q →ₗ[ℂ] A.Q)
          (t' : ∀ i, (G' i).Q →ₗ[ℂ] C.Q)
          (hU : ∀ i : {i // contributes E S' n J i},
            rationalU F N (S' i.val) n J ≤ rationalU F N S n J)
          (ha : ∀ i : {i // contributes E S' n J i}, orbitalAnn p (r' i.val) ≤ orbitalAnn p r)
          (ha' : ∀ i : {i // contributes E S' n J i}, orbitalAnn q (t' i.val) ≤ orbitalAnn q t)
          (hL : ∀ i : {i // contributes E S' n J i},
            orbitalAnn p (r' i.val) ≤ (orbitalAnn q (t' i.val)).comap L)
          (σ : ∀ i : {i // contributes E S' n J i}, stableFibre p s →ₗ[ℂ]
            rationalU F N (S' i.val) n J ⊗[ℂ] (geometricAt A p ⧸ orbitalAnn p (r' i.val)))
          (τ : ∀ i : {i // contributes E S' n J i}, stableFibre q d →ₗ[ℂ]
            rationalU F N (S' i.val) n J ⊗[ℂ] (geometricAt C q ⧸ orbitalAnn q (t' i.val))),
          (∀ i : {i // contributes E S' n J i},
            (((orbitalAnn p (r' i.val)).mapQ (orbitalAnn q (t' i.val)) L (hL i)).lTensor
            (rationalU F N (S' i.val) n J)) ∘ₗ σ i = τ i ∘ₗ l) →
          ∃ h : orbitalAnn p r ≤ (orbitalAnn q t).comap L,
            let P := ((orbitalAnn p r).mapQ (orbitalAnn q t) L h).lTensor (rationalU F N S n J)
            let Ψ := P ∘ₗ sigmaJ p s E S' n J r B' r' F N S D b hb hU ha σ
            let Φ := (rationalRhoJ F N q t H S n J c hc).comp (forgetStable q d) +
              ∑ i : {i // contributes E S' n J i},
                (-endoscopicFactor (E i.val).datum.IsElliptic 1 (matrixCenterIndex (E i.val).datum)) •
                  (TensorProduct.map (Submodule.inclusion (hU i))
                    ((orbitalAnn q (t' i.val)).mapQ (orbitalAnn q t) LinearMap.id (ha' i))).comp (τ i)
            Ψ = Φ ∘ₗ l ∧ ∃! φ, Ψ = φ ∘ₗ l

def ExtensionStatement : Prop :=
  RhoTransportStatement.{u,v,y,z} ∧ SigmaTransportStatement.{u,v,w,x,y,z}

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.RhoTransportStatement
#check Langlands.Stabilization.Local.Weighted.Expansions.SigmaTransportStatement
#check Langlands.Stabilization.Local.Weighted.Expansions.ExtensionStatement
