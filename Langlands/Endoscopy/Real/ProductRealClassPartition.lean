import Langlands.Endoscopy.Real.ProductRealComponentModel
import Langlands.Endoscopy.Real.ProductRealClasses

/-! # Oriented representation classes for a connected compact Cartan -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Real.ProductGlobalization

open MeasureTheory RealReductive RealReductive.RealReductiveGroup CM Parameter Weil.Archimedean
open scoped RealReductive

universe u v w r
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P) [PreconnectedSpace (R.cartanSubgroup 𝔥)]
  {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {π σ : HilbertRepresentation.{v,w} G}
  {τ : R.rhoCover 𝔥 P →* ℂˣ} {ξ : R.splitComponent →* ℂˣ}

open Cartan

include hc ht hP in
/-- A common occurrence determines the equivalence class when the Cartan is connected. -/
theorem DiscreteOccurrence.equivalent_of_connectedCartan
    (ho : DiscreteOccurrence R 𝔥 P τ μ ξ π) (ho' : DiscreteOccurrence R 𝔥 P τ μ ξ σ) :
    π.IsEquivalent σ := by
  obtain ⟨Θ,c,hf⟩ := ho.basedFormula hc ht hP
  obtain ⟨Ψ,d,hg⟩ := ho'.basedFormula hc ht hP
  have hz := Frame.compact_zeroGroup hc ht
  have hs := R.lieSplitComponent_eq_bot_of_isCompactCartan ht
  have htest {f : G → ℂ} (hb : f ∈ TestFunction R 1) : f ∈ TestFunction R ξ :=
    (R.mem_testFunction_of_fullSlice hz hs).mpr ((R.mem_testFunction_of_fullSlice hz hs).mp hb)
  have term {δ : HilbertRepresentation.{v,w} G} {θ : R.zeroGroup → ℂ}
      (hh : R.IsDiscreteSeriesModuloSplit μ ξ δ) (hθ : IsRegularCharacterFunction δ ξ μ θ) :
      DiscreteTerm R μ δ θ := ⟨hh.1,hh.2.1,hθ.1,fun f h => hθ.2.1 f (htest h),
        fun f h => hθ.2.2 f (htest h)⟩
  exact (term ho.series hf.character).equivalent_of_proportional hc ht (term ho'.series hg.character)
    (c / d) (hf.regular hc ht hg)

include hc ht hP in
theorem discreteSupport_eq_iff_of_connectedCartan (ho : DiscreteOccurrence R 𝔥 P τ μ ξ π)
    (hσ : R.IsDiscreteSeriesModuloSplit μ ξ σ) :
    discreteSupport R 𝔥 P μ ξ π = discreteSupport R 𝔥 P μ ξ σ ↔ π.IsEquivalent σ := by
  refine ⟨fun he => ho.equivalent_of_connectedCartan hc ht hP ?_,discreteSupport_eq_of_equivalent ho.series hσ⟩
  have hm : τ ∈ discreteSupport R 𝔥 P μ ξ π := ho
  rw [he] at hm
  exact hm

namespace Cartan.Frame

local notation "Wc" => R.cartanWeylGroup 𝔥
local notation "wm" => rhoCoverWeylMap hc (IsCompactCartan.isThetaStableCartan R ht) hP
variable {s : Shape} {k : s.I → ℕ} {D : RealData.{r} s} {x : RealSum}
  {F : Frame R 𝔥 P s} {m : ℕ} {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ}

include hc ht hP in
theorem classSupport_injective_of_connectedCartan : Function.Injective (F.classSupport.{u,v,w} μ φ) := by
  intro a b
  induction a using Quotient.inductionOn with
  | _ a =>
    induction b using Quotient.inductionOn with
    | _ b =>
      intro he
      obtain ⟨_,_,ho⟩ := a.property
      exact Quotient.sound ((discreteSupport_eq_iff_of_connectedCartan hc ht hP ho b.property.series).mp
        (congrArg Subtype.val he))

/-- The support bijection needs connectedness only on the compact Cartan. -/
def classSupportEquivOfConnectedCartan (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
    (hP : R.IsCartanPositiveSystem 𝔥 P) :
    F.OrientedClasses.{u,v,w} μ φ ≃ {U // F.IsOrientedSupport.{u,v,w} μ φ U} :=
  Equiv.ofBijective (F.classSupport μ φ)
    ⟨classSupport_injective_of_connectedCartan hc ht hP,classSupport_surjective⟩

/-- Index the oriented exponents by representation classes and real Weyl elements. -/
def classPartition (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
    (hP : R.IsCartanPositiveSystem 𝔥 P) (hind : LinearIndependent ℝ F.form)
    (h : MatchesOrthogonal x φ) (hx : Discrete D x k) :
    {e : Index s → ℤ // OrientedSpectrum φ e} ≃ F.OrientedClasses.{u,v,w} μ φ × Wc :=
  (orientedPartition hc ht hP hind h hx).trans
    (Equiv.prodCongr (classSupportEquivOfConnectedCartan hc ht hP).symm (Equiv.refl Wc))

variable (hind : LinearIndependent ℝ F.form) (h : MatchesOrthogonal x φ) (hx : Discrete D x k)

theorem classPartition_mem (a : {e : Index s → ℤ // OrientedSpectrum φ e}) :
    F.weightLift a.val ∈ (F.classSupport μ φ (classPartition.{u,v,w,r} (μ := μ) hc ht hP hind h hx a).1).val := by
  let E := classSupportEquivOfConnectedCartan.{u,v,w} (F := F) (μ := μ) (φ := φ) hc ht hP
  let b := orientedSupportEquiv.{u,v,w,r} (μ := μ) hc ht hP hind h hx a
  change F.weightLift a.val ∈ (E (E.symm b.1)).val
  rw [E.apply_symm_apply]
  exact b.2.property

/-- The first coordinate agrees precisely on real Weyl translates of the lifted characters. -/
theorem classPartition_eq_iff (a b : {e : Index s → ℤ // OrientedSpectrum φ e}) :
    (classPartition.{u,v,w,r} (μ := μ) hc ht hP hind h hx a).1 =
      (classPartition.{u,v,w,r} (μ := μ) hc ht hP hind h hx b).1 ↔
        ∃! w : Wc, (F.weightLift a.val).comp (wm w) = F.weightLift b.val := by
  let U := F.classSupport μ φ (classPartition.{u,v,w,r} (μ := μ) hc ht hP hind h hx a).1
  let V := F.classSupport μ φ (classPartition.{u,v,w,r} (μ := μ) hc ht hP hind h hx b).1
  have ha := classPartition_mem.{u,v,w,r} (μ := μ) hc ht hP hind h hx a
  have hb := classPartition_mem.{u,v,w,r} (μ := μ) hc ht hP hind h hx b
  rw [← U.property.mem_iff hc ht hP hind h hx ha]
  constructor
  · intro he
    change F.weightLift b.val ∈ (F.classSupport μ φ (classPartition.{u,v,w,r} (μ := μ) hc ht hP hind h hx a).1).val
    rwa [he]
  · intro he
    exact classSupport_injective_of_connectedCartan hc ht hP
      (Subtype.ext (U.property.eq_of_mem hc ht hP V.property hind h hx he hb))

include hc ht hP hind h hx in
theorem card_orientedClasses_mul_of_connectedCartan :
    Nat.card (F.OrientedClasses.{u,v,w} μ φ) * Nat.card Wc = (m + 1).factorial * 2 ^ m := by
  rw [← Nat.card_prod, ← Nat.card_congr (classPartition.{u,v,w,r} (μ := μ) hc ht hP hind h hx)]
  exact OrientedSpectrum.card h hx

end Cartan.Frame
end Langlands.Endoscopy.Real.ProductGlobalization
