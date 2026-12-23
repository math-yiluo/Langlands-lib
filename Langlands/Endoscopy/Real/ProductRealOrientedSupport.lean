import Langlands.Endoscopy.Real.ProductRealSupportOrbit
import Langlands.Endoscopy.Real.ProductRealSliceOrbit

/-! # The oriented spectrum of all coefficients of a discrete representation -/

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

include hc ht hP in
theorem weightLift_differential (F : Frame R 𝔥 P s) (hx : Discrete D x k)
    (he : SignedSpectrum x e) :
    R.IsRhoCoverDifferential 𝔥 P (F.weightLift e) (F.weightForm e) := by
  rw [← F.ellipticCharacter_self hc ht]
  exact F.ellipticCharacter_differential hc ht hP hP hx he

include ht in
theorem differential_unique {a b : 𝔥 →ₗ[ℝ] ℂ} (ha : R.IsRhoCoverDifferential 𝔥 P τ a)
    (hb : R.IsRhoCoverDifferential 𝔥 P τ b) : a = b := by
  refine LinearMap.ext fun X => ?_
  have hs : Function.Surjective (R.cartanZeroToCartan 𝔥) :=
    fun _ => exists_cartanZeroToCartan_eq (fun _ =>
      R.connectedComponentOfOne_le_zeroGroup_of_lieSplitComponent_eq_bot
        (R.lieSplitComponent_eq_bot_of_isCompactCartan ht) (R.exp_mem_connectedComponent_one _))
  obtain ⟨Y,rfl⟩ := hs X
  exact isRhoCoverDifferential_eq_on_cartanZeroLieAlgebra ha hb Y

theorem weightForm_injective (hind : LinearIndependent ℝ F.form) : Function.Injective F.weightForm := by
  intro a b heq
  funext i
  have hi : (a i : ℝ) = b i := Fintype.linearIndependent_iffₛ.mp hind
    (fun j => (a j : ℝ)) (fun j => (b j : ℝ)) heq i
  exact_mod_cast hi

theorem translate_eq_of_differential {a : 𝔥 →ₗ[ℝ] ℂ}
    (hd : R.IsRhoCoverDifferential 𝔥 P τ a) (hr : R.IsRegularParameter 𝔥 a)
    {w : Wc} (hw : R.IsRhoCoverDifferential 𝔥 P (τ.comp (wm w)) a) : w = 1 := by
  obtain ⟨n,rfl⟩ := QuotientGroup.mk_surjective w
  rw [rhoCoverWeylMap_mk] at hw
  have he := differential_unique ht
    (isRhoCoverDifferential_comp_rhoCoverWeylHom hI hh n hP hc hd) hw
  have hf : FixesCartanParameter R 𝔥 a (n.val.val)⁻¹ := fun X =>
    ⟨R.cartanAdjointInv (conjSubalgebra_eq_of_mem_normalizer hI hh n.property) X,
      rfl,LinearMap.congr_fun he X⟩
  rw [QuotientGroup.eq_one_iff]
  change n.val ∈ R.cartanSubgroup 𝔥
  exact (R.cartanSubgroup 𝔥).inv_mem_iff.mp (R.mem_cartanSubgroup.mpr
    ((fixesCartanParameter_iff_of_regular hI ht hr).mp hf))

/-- Each real Weyl translate of an oriented monomial has a differential of the
same orientation, including on a disconnected compact Cartan. -/
theorem oriented_translate (hind : LinearIndependent ℝ F.form) (h : MatchesOrthogonal x φ)
    (hx : Discrete D x k) (he : OrientedSpectrum φ e) (w : Wc) :
    ∃ d, OrientedSpectrum φ d ∧
      R.IsRhoCoverDifferential 𝔥 P ((F.weightLift e).comp (wm w)) (F.weightForm d) := by
  obtain ⟨v,rfl⟩ := (hx.chamber.signedSpectrum_iff hx e).mp (he.signed h hx)
  obtain ⟨n,rfl⟩ := QuotientGroup.mk_surjective w
  have hn : s.NO % 2 = 0 := by rw [h.degree hx]; simp
  obtain ⟨u,hu⟩ := normalizerTransport_exponent hc ht hP hind hn hx.chamber v n
  refine ⟨_,(he.iff_move h hx _).mpr ⟨u,rfl⟩,?_⟩
  rw [rhoCoverWeylMap_mk, ← hu]
  exact isRhoCoverDifferential_comp_rhoCoverWeylHom hI hh n hP hc
    (F.weightLift_differential hc ht hP hx (he.signed h hx))

variable [μ.IsHaarMeasure]

include hc ht hP in
theorem OrientedFamily.differential (hπ : F.OrientedFamily μ φ π)
    (hind : LinearIndependent ℝ F.form) (h : MatchesOrthogonal x φ) (hx : Discrete D x k)
    (ho : DiscreteOccurrence R 𝔥 P τ μ 1 π) :
    ∃! e, OrientedSpectrum φ e ∧ R.IsRhoCoverDifferential 𝔥 P τ (F.weightForm e) := by
  obtain ⟨e,he,hs⟩ := hπ
  obtain ⟨w,rfl,_⟩ := (occurrence_iff_weight_translate hc ht hP hind hx (he.signed h hx) hs τ).mp ho
  obtain ⟨d,hd,hf⟩ := oriented_translate hc ht hP hind h hx he w
  exact ⟨d,⟨hd,hf⟩,fun b hb => weightForm_injective hind (differential_unique ht hb.2 hf)⟩

include hc ht hP in
theorem OrientedFamily.eq_of_differential (hπ : F.OrientedFamily μ φ π)
    (hind : LinearIndependent ℝ F.form) (h : MatchesOrthogonal x φ) (hx : Discrete D x k)
    (ho : DiscreteOccurrence R 𝔥 P τ μ 1 π) (ho' : DiscreteOccurrence R 𝔥 P σ μ 1 π)
    (hd : R.IsRhoCoverDifferential 𝔥 P τ (F.weightForm e))
    (hd' : R.IsRhoCoverDifferential 𝔥 P σ (F.weightForm e)) : τ = σ := by
  obtain ⟨d,⟨he,hf⟩,_⟩ := hπ.differential hc ht hP hind h hx ho
  have eq := weightForm_injective hind (differential_unique ht hd hf)
  subst d
  have hr := weightForm_regular hc ht hP hind hx (he.signed h hx)
  obtain ⟨w,rfl,_⟩ := (occurrence_iff_translate hc ht hP ho (translate_injective hc ht hP hd hr)).mp ho'
  rw [translate_eq_of_differential hc ht hP hd hr hd', translate_one hc ht hP]

/-- The support in genuine characters embeds by differentiation in the oriented spectrum. -/
def OrientedFamily.supportEmbedding (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
    (hP : R.IsCartanPositiveSystem 𝔥 P) (hπ : F.OrientedFamily μ φ π)
    (hind : LinearIndependent ℝ F.form) (h : MatchesOrthogonal x φ) (hx : Discrete D x k) :
    {τ // DiscreteOccurrence R 𝔥 P τ μ 1 π} ↪ {e : Index s → ℤ // OrientedSpectrum φ e} := by
  let T := {τ // DiscreteOccurrence R 𝔥 P τ μ 1 π}
  have ex (a : T) := (hπ.differential hc ht hP hind h hx a.property).exists
  refine ⟨fun a => ⟨(ex a).choose,(ex a).choose_spec.1⟩,?_⟩
  intro a b hab
  have he : (ex a).choose = (ex b).choose := congrArg Subtype.val hab
  have hd := (ex a).choose_spec.2
  rw [he] at hd
  exact Subtype.ext (hπ.eq_of_differential hc ht hP hind h hx a.property b.property hd
    (ex b).choose_spec.2)

include hc ht hP in
theorem OrientedFamily.oriented (hπ : F.OrientedFamily μ φ π)
    (hind : LinearIndependent ℝ F.form) (h : MatchesOrthogonal x φ) (hx : Discrete D x k)
    (hd : R.IsRhoCoverDifferential 𝔥 P τ (F.weightForm e))
    (ho : DiscreteOccurrence R 𝔥 P τ μ 1 π) : OrientedSpectrum φ e := by
  obtain ⟨d,⟨he,hf⟩,_⟩ := hπ.differential hc ht hP hind h hx ho
  rw [weightForm_injective hind (differential_unique ht hd hf)]
  exact he

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame
