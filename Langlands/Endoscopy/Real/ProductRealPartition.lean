import Langlands.Endoscopy.Real.ProductRealFamilyFibre

/-! # Partition of oriented exponents by discrete supports -/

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
  {τ σ : R.rhoCover 𝔥 P →* ℂˣ}

open TorusCocycle

local notation "Wc" => R.cartanWeylGroup 𝔥
local notation "hI" => connectedRealPointsInnerType A G R hc
local notation "hh" => IsCompactCartan.isThetaStableCartan R ht
local notation "wm" => rhoCoverWeylMap hc hh hP

variable {s : Shape} {k : s.I → ℕ} {D : RealData.{r} s} {x : RealSum}
  {F : Frame R 𝔥 P s} {μ : Measure R.zeroGroup} {π : HilbertRepresentation.{v,w} G}
  {m : ℕ} {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ} {e : Index s → ℤ}
  {U V : Set (R.rhoCover 𝔥 P →* ℂˣ)}

/-- The entire set of genuine characters occurring in one member of the oriented family. -/
def IsOrientedSupport (F : Frame R 𝔥 P s) (μ : Measure R.zeroGroup) (φ : OrthogonalSection m χ)
    (U : Set (R.rhoCover 𝔥 P →* ℂˣ)) : Prop :=
  ∃ π : HilbertRepresentation.{v,w} G, F.OrientedFamily μ φ π ∧
    ∀ τ, τ ∈ U ↔ DiscreteOccurrence R 𝔥 P τ μ 1 π

include hc ht hP in
theorem weightLift_free (hind : LinearIndependent ℝ F.form) (hx : Discrete D x k)
    (he : SignedSpectrum x e) : Function.Injective fun w : Wc => (F.weightLift e).comp (wm w) := by
  have hi := ellipticCharacter_free hc ht hP hP hind hx he
  rwa [F.ellipticCharacter_self hc ht] at hi

variable [μ.IsHaarMeasure]

include hc ht hP in
theorem IsOrientedSupport.free (hU : F.IsOrientedSupport.{u,v,w} μ φ U)
    (hind : LinearIndependent ℝ F.form) (h : MatchesOrthogonal x φ) (hx : Discrete D x k)
    (hτ : τ ∈ U) : Function.Injective fun w : Wc => τ.comp (wm w) := by
  obtain ⟨π,⟨e,he,ho⟩,hπ⟩ := hU
  have hi := weightLift_free hc ht hP hind hx (he.signed h hx)
  obtain ⟨v,hv,_⟩ := (occurrence_iff_translate hc ht hP ho hi).mp ((hπ τ).mp hτ)
  have hv' : τ.comp (wm v⁻¹) = F.weightLift e := by
    rw [← hv, ← translate_mul hc ht hP, inv_mul_cancel, translate_one hc ht hP]
  exact free_of_translate hc ht hP hv' hi

include hc ht hP in
theorem IsOrientedSupport.mem_iff (hU : F.IsOrientedSupport.{u,v,w} μ φ U)
    (hind : LinearIndependent ℝ F.form) (h : MatchesOrthogonal x φ) (hx : Discrete D x k)
    (hτ : τ ∈ U) (σ : R.rhoCover 𝔥 P →* ℂˣ) :
    σ ∈ U ↔ ∃! w : Wc, τ.comp (wm w) = σ := by
  have hi := hU.free hc ht hP hind h hx hτ
  obtain ⟨π,_,hπ⟩ := hU
  exact (hπ σ).trans (occurrence_iff_translate hc ht hP ((hπ τ).mp hτ) hi)

include hc ht hP in
theorem IsOrientedSupport.eq_of_mem (hU : F.IsOrientedSupport.{u,v,w} μ φ U)
    (hV : F.IsOrientedSupport.{u,v,w} μ φ V) (hind : LinearIndependent ℝ F.form)
    (h : MatchesOrthogonal x φ) (hx : Discrete D x k) (hu : τ ∈ U) (hv : τ ∈ V) : U = V :=
  Set.ext fun σ => (hU.mem_iff hc ht hP hind h hx hu σ).trans
    (hV.mem_iff hc ht hP hind h hx hv σ).symm

include hc ht hP in
theorem unique_orientedSupport (hind : LinearIndependent ℝ F.form) (h : MatchesOrthogonal x φ)
    (hx : Discrete D x k) (he : OrientedSpectrum φ e) :
    ∃! U, F.IsOrientedSupport.{u,v,w} μ φ U ∧ F.weightLift e ∈ U := by
  obtain ⟨π,ho⟩ := realize_oriented.{u,v,w,r} hc ht hP hind h hx he μ
  let U := {τ | DiscreteOccurrence R 𝔥 P τ μ 1 π}
  have hU : F.IsOrientedSupport.{u,v,w} μ φ U := ⟨π,⟨e,he,ho⟩,fun _ => Iff.rfl⟩
  exact ⟨U,⟨hU,ho⟩,fun V hV => hV.1.eq_of_mem hc ht hP hU hind h hx hV.2 ho⟩

/-- After choosing an occurrence as origin, a support is a copy of the real Weyl group. -/
def IsOrientedSupport.weylEquiv
    (hU : F.IsOrientedSupport.{u,v,w} μ φ U)
    (hind : LinearIndependent ℝ F.form) (h : MatchesOrthogonal x φ) (hx : Discrete D x k) :
    Wc ≃ U := by
  have hex : ∃ τ, τ ∈ U := by
    obtain ⟨π,⟨e,_,ho⟩,hπ⟩ := hU
    exact ⟨_,(hπ _).mpr ho⟩
  let τ := hex.choose
  have hτ : τ ∈ U := hex.choose_spec
  have hi := hU.free hc ht hP hind h hx hτ
  refine Equiv.ofBijective (fun w => ⟨τ.comp (wm w),
    (hU.mem_iff hc ht hP hind h hx hτ _).mpr ⟨w,rfl,fun v hv => hi hv⟩⟩) ?_
  refine ⟨fun a b hab => hi (congrArg Subtype.val hab),?_⟩
  rintro ⟨σ,hσ⟩
  obtain ⟨w,hw,_⟩ := (hU.mem_iff hc ht hP hind h hx hτ σ).mp hσ
  exact ⟨w,Subtype.ext hw⟩

variable [PreconnectedSpace (R.cartanSubgroup 𝔥)]

include hc ht hP in
theorem OrientedFamily.weightLift_of_occurrence (hπ : F.OrientedFamily μ φ π)
    (hind : LinearIndependent ℝ F.form) (h : MatchesOrthogonal x φ) (hx : Discrete D x k)
    (ho : DiscreteOccurrence R 𝔥 P τ μ 1 π) : ∃ e, OrientedSpectrum φ e ∧ F.weightLift e = τ := by
  obtain ⟨e,⟨he,hd⟩,_⟩ := hπ.differential hc ht hP hind h hx ho
  have hg := F.ellipticCharacter_genuine hc ht (Q := P) e
  rw [F.ellipticCharacter_self hc ht] at hg
  refine ⟨e,he,eq_rhoCoverCharacter_of_isRhoCoverDifferential hg ho.genuine
    (F.weightLift_differential hc ht hP hx (he.signed h hx)) hd (fun _ => rfl) ?_⟩
  intro t
  have ht' : t ∈ connectedComponent (1 : R.cartanSubgroup 𝔥) := by
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact Set.mem_univ _
  obtain ⟨Y,hY⟩ := R.exists_cartanZeroExp_of_mem_connectedComponent hc hh.1 ht'
  exact ⟨Y,hY.symm⟩

/-- The lift of each oriented exponent lies in a unique support. For a connected compact
Cartan this map covers every character of each support. -/
def orientedSupportEquiv (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
    (hP : R.IsCartanPositiveSystem 𝔥 P) (hind : LinearIndependent ℝ F.form)
    (h : MatchesOrthogonal x φ) (hx : Discrete D x k) :
    {e : Index s → ℤ // OrientedSpectrum φ e} ≃
      (Σ U : {U // F.IsOrientedSupport.{u,v,w} μ φ U}, ↥U.val) := by
  let E := {e : Index s → ℤ // OrientedSpectrum φ e}
  let S := {U // F.IsOrientedSupport.{u,v,w} μ φ U}
  have ex (a : E) : ∃ U : S, F.weightLift a.val ∈ U.val := by
    obtain ⟨U,⟨hU,ha⟩,_⟩ := unique_orientedSupport.{u,v,w,r} (μ := μ) hc ht hP hind h hx a.property
    exact ⟨⟨U,hU⟩,ha⟩
  let f : E → (Σ U : S, ↥U.val) := fun a =>
    ⟨(ex a).choose,F.weightLift a.val,(ex a).choose_spec⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b hab
    have he : F.weightLift a.val = F.weightLift b.val := congrArg (fun p => p.2.val) hab
    refine Subtype.ext (ellipticCharacter_inj hc ht hP hP hind hx (a.property.signed h hx)
      (b.property.signed h hx) ?_)
    rwa [F.ellipticCharacter_self hc ht, F.ellipticCharacter_self hc ht]
  · rintro ⟨U,τ,hτ⟩
    obtain ⟨π,hπ,ho⟩ := U.property
    obtain ⟨e,he,rfl⟩ := hπ.weightLift_of_occurrence hc ht hP hind h hx ((ho _).mp hτ)
    let a : E := ⟨e,he⟩
    have hu : (ex a).choose = U := Subtype.ext ((ex a).choose.property.eq_of_mem hc ht hP
      U.property hind h hx (ex a).choose_spec hτ)
    subst U
    exact ⟨a,rfl⟩

/-- Choose a real Weyl origin independently in each support. -/
def orientedPartition (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
    (hP : R.IsCartanPositiveSystem 𝔥 P) (hind : LinearIndependent ℝ F.form)
    (h : MatchesOrthogonal x φ) (hx : Discrete D x k) :
    {e : Index s → ℤ // OrientedSpectrum φ e} ≃
      {U // F.IsOrientedSupport.{u,v,w} μ φ U} × Wc := by
  let S := {U // F.IsOrientedSupport.{u,v,w} μ φ U}
  let g : (Σ U : S, ↥U.val) ≃ (Σ _ : S, Wc) := Equiv.sigmaCongrRight
    fun U => (U.property.weylEquiv hc ht hP hind h hx).symm
  exact (orientedSupportEquiv hc ht hP hind h hx).trans (g.trans (Equiv.sigmaEquivProd S Wc))

include hc ht hP in
theorem card_orientedSupports_mul (hind : LinearIndependent ℝ F.form)
    (h : MatchesOrthogonal x φ) (hx : Discrete D x k) :
    Nat.card {U // F.IsOrientedSupport.{u,v,w} μ φ U} * Nat.card Wc = (m + 1).factorial * 2 ^ m := by
  rw [← Nat.card_prod, ← Nat.card_congr (orientedPartition hc ht hP hind h hx)]
  exact OrientedSpectrum.card h hx

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame
