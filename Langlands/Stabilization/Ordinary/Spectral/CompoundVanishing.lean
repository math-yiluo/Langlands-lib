import Langlands.Stabilization.Ordinary.Spectral.LeviVanishing
import Langlands.Stabilization.Local.WeightedCharacters.GlobalVanishing
import Langlands.Stabilization.Local.WeightedCharacters.PlaceVanishingProof

/-! Nonrelevant translates in the ordinary compound extension sum. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4500

open Filter Finset Langlands.Stabilization.Geometric
open Langlands.Stabilization.Local.WeightedCharacters
open scoped Classical Topology

namespace Langlands.Stabilization.Ordinary.Spectral

universe u v w e x t r b i a g y n k s m l p

variable {E : Type k} (D : LeviExtensionSum.{k,s,m,l} E)

/-- Limits of vectors of semi-global characters on the retained
extensions. Each regular vector may use its own tensor decomposition. -/
structure TensorLimit (R : D.Star) (d : D.Datum R) (φ : D.Index R d) where
  J : Type
  index : J ↪ D.Extension R d
  outside : ∀ j, j ∉ Set.range index → D.extensionWeight R d j * D.value R d j φ = 0
  Parameter : Type p
  along : Filter Parameter
  [nonempty : along.NeBot]
  row : Parameter → J → ℂ
  regular : ∀ᶠ z in along, row z ∈ Submodule.span ℂ
    {h | NonrelevantTensor.{u,v,w,e,x,t,r,b,i,a,g,y,n} (D.extensionWeight R d ∘ index) h}
  limit : ∀ j, Tendsto (fun z => row z j) along (𝓝 (D.value R d (index j) φ))

attribute [instance] TensorLimit.nonempty

namespace TensorLimit

variable {D} {R : D.Star} {d : D.Datum R} {φ : D.Index R d}
    (T : TensorLimit.{u,v,w,e,x,t,r,b,i,a,g,y,n,k,s,m,l,p} D R d φ)

private theorem tensor {J : Type} [Fintype J] {wt row : J → ℂ}
    (ha : Descent.AuxiliaryDescentStatement.{w,t})
    (h : NonrelevantTensor.{u,v,w,e,x,t,r,b,i,a,g,y,n} wt row) :
    ∑ j, wt j * row j = 0 := by
  cases h with
  | atPlace Z μ height f z hp hc hi hn lift hw hs =>
    refine (Fintype.sum_of_injective lift lift.injective _ _ hs ?_).trans
      (placeVanishing.1 Z μ height f z hp hc hi hn)
    intro j
    rw [hw]
  | auxiliary Z μ height f hb hi hr lift hw hs =>
    refine (Fintype.sum_of_injective lift lift.injective _ _ hs ?_).trans
      (placeVanishing.{u,v,g,w,r,i,b,t,x,a,e,y,n}.2 ha Z μ height f hb hi hr)
    intro j
    rw [hw]

theorem weighted_limit [Fintype T.J] :
    Tendsto (fun z => ∑ j, D.extensionWeight R d (T.index j) * T.row z j)
      T.along (𝓝 (D.B R d φ)) := by
  let _ := D.finiteExtension R d
  let _ := Fintype.ofFinite (D.Extension R d)
  have he : (∑ j, D.extensionWeight R d (T.index j) * D.value R d (T.index j) φ) =
      D.B R d φ := by
    rw [LeviExtensionSum.B, finsum_eq_sum_of_fintype]
    exact Fintype.sum_of_injective T.index T.index.injective _ _ T.outside (fun _ => rfl)
  rw [← he]
  exact tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul (T.limit j)

theorem eventually_zero [Fintype T.J] (ha : Descent.AuxiliaryDescentStatement.{w,t}) :
    ∀ᶠ z in T.along, (∑ j, D.extensionWeight R d (T.index j) * T.row z j) = 0 := by
  let eval : (T.J → ℂ) →ₗ[ℂ] ℂ :=
    ∑ j, D.extensionWeight R d (T.index j) • LinearMap.proj j
  have he (h : T.J → ℂ) : eval h = ∑ j, D.extensionWeight R d (T.index j) * h j := by
    simp only [eval, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  have hk : Submodule.span ℂ {h | NonrelevantTensor.{u,v,w,e,x,t,r,b,i,a,g,y,n}
      (D.extensionWeight R d ∘ T.index) h} ≤ LinearMap.ker eval := by
    refine Submodule.span_le.mpr fun h hh => LinearMap.mem_ker.mpr ?_
    rw [he]
    exact tensor ha hh
  filter_upwards [T.regular] with z hz
  rw [← he]
  exact LinearMap.mem_ker.mp (hk hz)

include T in
theorem zero (ha : Descent.AuxiliaryDescentStatement.{w,t}) : D.B R d φ = 0 := by
  let _ := D.finiteExtension R d
  let _ := Finite.of_injective T.index T.index.injective
  let _ := Fintype.ofFinite T.J
  refine tendsto_nhds_unique T.weighted_limit (tendsto_const_nhds.congr' ?_)
  filter_upwards [T.eventually_zero ha] with z hz
  exact hz.symm

variable {F : Type} [Field F] [NumberField F] {X : InvariantInduction.Site F}
    (L : X.StarLevis D) (f : X.Test)

include T in
theorem endoscopic_zero (ha : Descent.AuxiliaryDescentStatement.{w,t})
    (hi : ¬ X.S.G.toMultipleGroup.IsQuasiSplit) : (L.correspondence f).I R d φ = 0 := by
  simp only [InvariantInduction.Site.StarLevis.correspondence, dite_eq_right hi]
  exact T.zero ha

end TensorLimit
end Langlands.Stabilization.Ordinary.Spectral
