import Langlands.Stabilization.Descent.NonstandardCover
import Langlands.Stabilization.Descent.NonstandardGlobalization
import Langlands.Stabilization.Descent.NonstandardEnlargement

/-! # The proper terms for change of places in VII.9.6 -/

noncomputable section

namespace Langlands.Stabilization.Descent.Nonstandard

open Global Local Endoscopy.Nonstandard Endoscopy.Weighted MeasureTheory
open scoped Classical Local TensorProduct

universe u v w t r a x y b z h a1 a2 a3 a4 a5 a6 a7 b1 b2 b3 b4 b5 b6 b7 d

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}

/-- One pair of proper Levi terms in VII.9.6 (2). The maps from the covers
are normalized as in VII.4.6. The local data specify the two splittings at
the added places and the comparison of the rational and real Levi spaces. -/
structure ProperLevi (M : Presentations.{d}) (n : ℕ) (S : Finset (Place F))
    (U : Type) [Fintype U] {Z Z' : ModuleCat.{0} ℂ} (t₀ : Z →ₗ[ℂ] Z') where
  Γ : Type
  [group : Group Γ]
  [finite : Finite Γ]
  Ω : Type
  [orbits : Fintype Ω]
  A : BasedDatum.{0,0,0}
  B : BasedDatum.{0,0,0}
  ψ : Isogeny A B
  ρ : CommonAction ψ Γ
  pair : LeviPair ρ
  q : SimpleCorootMatching pair Ω
  proper : q.L ≠ Set.univ
  N : (matchedCenter q).Clearing
  L : LeviMeasure F A pair.first
  K : LeviMeasure F B pair.second
  π : Gal(AlgebraicClosure F/F) →* Γ
  onto : Function.Surjective π
  first : ∀ g, (L.s g).val = ρ.first (π g)
  second : ∀ g, (K.s g).val = ρ.second (π g)
  iso : L.E ≃L[ℝ] K.E
  measure : MeasurePreserving iso L.μ K.μ
  commutes : ∀ y, iso (L.project y) = K.project (ψ.push y)
  X : U → ModuleCat.{0} ℂ
  X' : U → ModuleCat.{0} ℂ
  Y : ModuleCat.{0} ℂ
  Y' : ModuleCat.{0} ℂ
  j : ∀ v, X v →ₗ[ℂ] X' v
  k : Y →ₗ[ℂ] Y'
  δ : (⨂[ℂ] v, ↥(X v)) ⊗[ℂ] Y
  δ' : (⨂[ℂ] v, ↥(X' v)) ⊗[ℂ] Y'
  G : Pinned F
  H : Pinned F
  T : Triple G H
  smaller : inductionBound T < n
  good : GoodPlaces T S
  lift : NilTensor (M.atTriple F G H T S good).D.first →ₗ[ℂ] (⨂[ℂ] v, ↥(X v)) ⊗[ℂ] Y
  lift' : NilTensor (M.atTriple F G H T S good).D.second →ₗ[ℂ] (⨂[ℂ] v, ↥(X' v)) ⊗[ℂ] Y'
  square : let D := (M.atTriple F G H T S good).D
           ∀ a, D.Identifies a → ∀ z,
             TensorProduct.map (PiTensorProduct.map j) k (lift z) = lift' (D.transport a z)
  push : let W := M.atTriple F G H T S good
         ∀ z, W.C.Realizes W.D.first W.D.dg z → (↑(L.modified⁻¹) : ℂ) • δ = lift z
  push' : let W := M.atTriple F G H T S good
          ∀ z, W.E.Realizes W.D.second W.D.dh z → (↑(K.modified⁻¹) : ℂ) • δ' = lift' z
  i : Y →ₗ[ℂ] Z
  i' : Y' →ₗ[ℂ] Z'
  induces : ∀ y, t₀ (i y) = i' (k y)
  R : Type
  R' : Type
  [fin : Fintype R]
  [fin' : Fintype R']
  e : R ≃ R'
  centres : R → Square N U
  f : R → ∀ v, X v →ₗ[ℂ] ℂ
  f' : R' → ∀ v, X' v →ₗ[ℂ] ℂ
  s : (⨂[ℂ] v, ↥(X v)) →ₗ[ℂ] ℂ
  s' : (⨂[ℂ] v, ↥(X' v)) →ₗ[ℂ] ℂ
  splits : Splits s (fun r => (centres r).first) f
  splits' : Splits s' (fun r => (centres (e.symm r)).second) f'
  factors : ∀ l v, Weighted.LocalTerm.{u,v,w,t,r,a,x,y,b,z,h,a1,a2,a3,a4,a5,a6,a7,b1,b2,b3,b4,b5,b6,b7}
    ((centres l).L v) (j v) (f l v) (f' (e l) v)

attribute [instance] ProperLevi.group ProperLevi.finite ProperLevi.orbits ProperLevi.fin ProperLevi.fin'

/-- A finite weighted sum of proper terms. The only local comparison
premise here is the regular Lie identity at every factor. -/
def ProperExpansion (M : Presentations.{d}) (n : ℕ) (S : Finset (Place F))
    {P₀ Q₀ : Pins V} (D : Comparison P₀ Q₀) (a₀ : D.Maps)
    (U : Type) [Fintype U] (δ : NilTensor D.first) (δ' : NilTensor D.second) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (w₀ : I → ℂ)
    (p : I → ProperLevi.{u,v,w,t,r,a,x,y,b,z,h,a1,a2,a3,a4,a5,a6,a7,b1,b2,b3,b4,b5,b6,b7,d}
      M n S U (Z := ModuleCat.of ℂ (NilTensor D.first))
      (Z' := ModuleCat.of ℂ (NilTensor D.second)) (D.transport a₀)),
    (∀ l k v, let W := (p l).factors k v
              PairedRegularIdentity W.M W.π W.Y.j W.Y.S W.Y.T) ∧
    δ = ∑ l, w₀ l • splittingContract (p l).s (p l).i (p l).δ ∧
    δ' = ∑ l, w₀ l • splittingContract (p l).s' (p l).i' (p l).δ'

/-- VII.9.6 from strict induction for the covers, regular Lie comparisons,
and the matched covering and splitting data at the two sets of places. -/
def NonstandardChangeStatement : Prop :=
  ∀ (M : Presentations.{d}) (F : Type) [Field F] [NumberField F] (A B : Pinned F) (T : Triple A B),
    M.Below (inductionBound T) → ∀ (V S : Finset (Place F)) (h : V ⊆ S)
    (R : Presentation.{d} T S) (U₀ : Ordinary.{d} A V) (W₀ : Ordinary.{d} B V)
    (C₀ : Chart U₀ (retain h R.P)) (E₀ : Chart W₀ (retain h R.Q))
    (a₀ : extra V R.P) (b₀ : extra V R.Q)
    (δ : NilTensor (R.D.restrict h).first) (δ' : NilTensor (R.D.restrict h).second),
    (∀ v hv, Matches (R.D.triple v) (R.D.dg v) (R.D.dh v) (a₀ v hv) (b₀ v hv)) →
    Expansion h R.C C₀ R.D.first R.D.dg a₀ δ → Expansion h R.E E₀ R.D.second R.D.dh b₀ δ' →
    (∀ j, (R.D.restrict h).Identifies j →
      ProperExpansion.{u,v,w,t,r,a,x,y,b,z,h,a1,a2,a3,a4,a5,a6,a7,b1,b2,b3,b4,b5,b6,b7,d}
        M (inductionBound T) S (R.D.restrict h) j {v : S // v.val ∉ V} δ δ') →
    R.D.Correspond R.C R.E → (R.D.restrict h).Correspond C₀ E₀

end Langlands.Stabilization.Descent.Nonstandard
