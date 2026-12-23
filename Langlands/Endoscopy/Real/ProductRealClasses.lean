import Langlands.Endoscopy.Real.ProductRealCommonOccurrence
import Langlands.Representation.RealReductive.CompactCartanExponentialProof
import Langlands.Representation.RealReductive.ConnectedCompactCartan

/-! # Equivalence classes in the oriented discrete family -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame

open MeasureTheory RealReductive RealReductive.RealReductiveGroup CM Parameter Weil.Archimedean
open scoped RealReductive

universe u v w r
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P)
local notation "Wc" => R.cartanWeylGroup 𝔥
variable {s : Shape} {k : s.I → ℕ} {D : RealData.{r} s} {x : RealSum}
  {F : Frame R 𝔥 P s} {μ : Measure R.zeroGroup} {π : HilbertRepresentation.{v,w} G}
  {m : ℕ} {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ} {e : Index s → ℤ}

theorem OrientedFamily.series (hπ : F.OrientedFamily μ φ π) : R.IsDiscreteSeriesModuloSplit μ 1 π := by
  obtain ⟨_,_,ho⟩ := hπ
  exact ho.series

/-- Equivalence on the Hilbert representations in an oriented family. -/
def orientedSetoid (F : Frame R 𝔥 P s) (μ : Measure R.zeroGroup) (φ : OrthogonalSection m χ) :
    Setoid {π : HilbertRepresentation.{v,w} G // F.OrientedFamily μ φ π} where
  r a b := a.val.IsEquivalent b.val
  iseqv := by
    constructor
    · exact fun a => ⟨ContinuousLinearEquiv.refl ℂ _,fun _ _ => rfl⟩
    · rintro a b ⟨e,h⟩
      refine ⟨e.symm,fun g x => e.injective ?_⟩
      rw [h,e.apply_symm_apply,e.apply_symm_apply]
    · rintro a b c ⟨e,h⟩ ⟨f,k⟩
      refine ⟨e.trans f,fun g x => ?_⟩
      rw [ContinuousLinearEquiv.trans_apply,h,k,ContinuousLinearEquiv.trans_apply]

/-- Classes of members under continuous linear equivalence. -/
abbrev OrientedClasses (F : Frame R 𝔥 P s) (μ : Measure R.zeroGroup) (φ : OrthogonalSection m χ) :=
  Quotient (F.orientedSetoid.{u,v,w} μ φ)

/-- Send a representation class to its entire support. -/
def classSupport (F : Frame R 𝔥 P s) (μ : Measure R.zeroGroup) (φ : OrthogonalSection m χ) :
    F.OrientedClasses.{u,v,w} μ φ → {U // F.IsOrientedSupport.{u,v,w} μ φ U} :=
  Quotient.lift (fun a => ⟨discreteSupport R 𝔥 P μ 1 a.val,a.val,a.property,fun _ => Iff.rfl⟩)
    (fun a b he => Subtype.ext (discreteSupport_eq_of_equivalent a.property.series b.property.series he))

theorem classSupport_surjective : Function.Surjective (F.classSupport.{u,v,w} μ φ) := by
  rintro ⟨U,π,hπ,hU⟩
  exact ⟨Quotient.mk _ ⟨π,hπ⟩,Subtype.ext (Set.ext fun τ => (hU τ).symm)⟩

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

include ht in
theorem connected_cartan [ConnectedSpace G] : ConnectedSpace (R.cartanSubgroup 𝔥) := by
  have hm (X : 𝔥) : R.exp X ∈ R.compactCartanSubgroup 𝔥 := by
    refine R.mem_compactCartanSubgroup.mpr ⟨R.exp_mem_connectedComponentOfOne _,fun Y hY => ?_⟩
    apply (R.adjoint_eq_self_iff_commute _ _).mpr
    rw [R.coe_toUnits_exp]
    exact (R.commute_of_mem_cartan ht.1 X.property hY).exp_left
  let f : 𝔥 → R.compactCartanSubgroup 𝔥 := fun X => ⟨_,hm X⟩
  have hs : Function.Surjective f := by
    intro b
    obtain ⟨X,hX⟩ := compactCartanExponential R 𝔥 ht b
    exact ⟨X,Subtype.ext hX⟩
  let _ : ConnectedSpace (R.compactCartanSubgroup 𝔥) := hs.connectedSpace
    ((R.continuous_exp.comp continuous_subtype_val).subtype_mk _)
  let e := R.connectedCompactCartanEquiv ht
  exact e.surjective.connectedSpace e.continuous

variable [μ.IsHaarMeasure] [ConnectedSpace G]

include hc ht hP in
theorem classSupport_injective : Function.Injective (F.classSupport.{u,v,w} μ φ) := by
  intro a b
  induction a using Quotient.inductionOn with
  | _ a =>
    induction b using Quotient.inductionOn with
    | _ b =>
      intro he
      obtain ⟨e,_,ho⟩ := a.property
      exact Quotient.sound ((discreteSupport_eq_iff hc ht hP ho b.property.series).mp
        (congrArg Subtype.val he))

/-- For a connected real group a support determines the equivalence class. -/
def classSupportEquiv (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
    (hP : R.IsCartanPositiveSystem 𝔥 P) :
    F.OrientedClasses.{u,v,w} μ φ ≃ {U // F.IsOrientedSupport.{u,v,w} μ φ U} :=
  Equiv.ofBijective (F.classSupport μ φ) ⟨classSupport_injective hc ht hP,classSupport_surjective⟩

/-- A choice of origin in each orbit identifies exponents with classes times real Weyl elements. -/
def orientedClassPartition (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
    (hP : R.IsCartanPositiveSystem 𝔥 P) (hind : LinearIndependent ℝ F.form)
    (h : MatchesOrthogonal x φ) (hx : Discrete D x k) :
    {e : Index s → ℤ // OrientedSpectrum φ e} ≃ F.OrientedClasses.{u,v,w} μ φ × Wc := by
  let _ := connected_cartan ht
  exact (orientedPartition hc ht hP hind h hx).trans
    (Equiv.prodCongr (classSupportEquiv hc ht hP).symm (Equiv.refl Wc))

include hc ht hP in
theorem card_orientedClasses_mul (hind : LinearIndependent ℝ F.form)
    (h : MatchesOrthogonal x φ) (hx : Discrete D x k) :
    Nat.card (F.OrientedClasses.{u,v,w} μ φ) * Nat.card Wc = (m + 1).factorial * 2 ^ m := by
  rw [← Nat.card_prod, ← Nat.card_congr (orientedClassPartition hc ht hP hind h hx)]
  exact OrientedSpectrum.card h hx

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame
