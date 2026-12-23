import Langlands.Endoscopy.Real.ProductRealOrientedFamily
import Langlands.Representation.RealReductive.ComponentCartanBound

/-! # Freeness of real Weyl transport of regular elliptic characters -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open RealReductive RealReductive.RealReductiveGroup CM Parameter Weil.Archimedean TorusCocycle
open scoped RealReductive

universe u v r
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P Q : Finset (𝔥 →ₗ[ℝ] ℂ)} (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P) (hQ : R.IsCartanPositiveSystem 𝔥 Q)
  {τ : R.rhoCover 𝔥 Q →* ℂˣ}

local notation "Wc" => R.cartanWeylGroup 𝔥
local notation "hI" => connectedRealPointsInnerType A G R hc
local notation "hh" => IsCompactCartan.isThetaStableCartan R ht
local notation "wm" => rhoCoverWeylMap hc hh hQ

variable {lam : 𝔥 →ₗ[ℝ] ℂ}

theorem translate_one (τ : R.rhoCover 𝔥 Q →* ℂˣ) : τ.comp (wm 1) = τ := by
  let N := Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup)
  refine MonoidHom.ext fun y => ?_
  change τ (wm ((1 : N) : Wc) y) = τ y
  rw [rhoCoverWeylMap_mk, rhoCoverWeylHom_one]

theorem translate_mul (τ : R.rhoCover 𝔥 Q →* ℂˣ) (a b : Wc) :
    τ.comp (wm (a * b)) = (τ.comp (wm b)).comp (wm a) := by
  refine MonoidHom.ext fun y => ?_
  rw [MonoidHom.comp_apply, rhoCoverWeylMap_mul]
  rfl

/-- A real Weyl element fixing a cover character with regular differential is trivial. -/
theorem translate_stabilizer (hd : R.IsRhoCoverDifferential 𝔥 Q τ lam)
    (hr : R.IsRegularParameter 𝔥 lam) {a : Wc} (ha : τ.comp (wm a) = τ) : a = 1 := by
  obtain ⟨n,rfl⟩ := QuotientGroup.mk_surjective a
  rw [rhoCoverWeylMap_mk] at ha
  have hd' := isRhoCoverDifferential_comp_rhoCoverWeylHom hI hh n hQ hc hd
  rw [ha] at hd'
  have hs : Function.Surjective (R.cartanZeroToCartan 𝔥) :=
    fun _ => exists_cartanZeroToCartan_eq (fun _ =>
      R.connectedComponentOfOne_le_zeroGroup_of_lieSplitComponent_eq_bot
        (R.lieSplitComponent_eq_bot_of_isCompactCartan ht) (R.exp_mem_connectedComponent_one _))
  have he : R.normalizerTransport hI hh n lam = lam := by
    refine LinearMap.ext fun X => ?_
    obtain ⟨Y,rfl⟩ := hs X
    exact isRhoCoverDifferential_eq_on_cartanZeroLieAlgebra hd' hd Y
  have hf : FixesCartanParameter R 𝔥 lam (n.val.val)⁻¹ := fun X =>
    ⟨R.cartanAdjointInv (conjSubalgebra_eq_of_mem_normalizer hI hh n.property) X,
      rfl,LinearMap.congr_fun he X⟩
  rw [QuotientGroup.eq_one_iff]
  change n.val ∈ R.cartanSubgroup 𝔥
  exact (R.cartanSubgroup 𝔥).inv_mem_iff.mp (R.mem_cartanSubgroup.mpr
    ((fixesCartanParameter_iff_of_regular hI ht hr).mp hf))

theorem translate_injective (hd : R.IsRhoCoverDifferential 𝔥 Q τ lam)
    (hr : R.IsRegularParameter 𝔥 lam) : Function.Injective (fun w : Wc => τ.comp (wm w)) := by
  intro a b hab
  change τ.comp (wm a) = τ.comp (wm b) at hab
  apply inv_mul_eq_one.mp
  apply translate_stabilizer hc ht hQ hd hr
  rw [translate_mul hc ht hQ, ← hab, ← translate_mul hc ht hQ, inv_mul_cancel, translate_one hc ht hQ]

/-- The full real Weyl orbit of a cover character of regular differential, indexed
without multiplicities by the real Weyl group. -/
def regularOrbit (hd : R.IsRhoCoverDifferential 𝔥 Q τ lam) (hr : R.IsRegularParameter 𝔥 lam) :
    Wc ↪ (R.rhoCover 𝔥 Q →* ℂˣ) := ⟨_,translate_injective hc ht hQ hd hr⟩

namespace Frame

variable {s : Shape} {k : s.I → ℕ} {D : RealData.{r} s} {x : RealSum}
  {F : Frame R 𝔥 P s} {e : Index s → ℤ} {m : ℕ} {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ}

include hc ht hP in
theorem weightForm_regular (hind : LinearIndependent ℝ F.form) (hx : Discrete D x k)
    (he : SignedSpectrum x e) : R.IsRegularParameter 𝔥 (F.weightForm e) := by
  obtain ⟨p,b,hd,_⟩ := F.exists_position hx he
  rw [hd]
  exact F.regular_position hx.chamber ht hP (F.standardCoroots hI ht hP hind) p b

include hP in
theorem ellipticCharacter_free (hind : LinearIndependent ℝ F.form) (hx : Discrete D x k)
    (he : SignedSpectrum x e) :
    Function.Injective (fun w : Wc => (F.ellipticCharacter hc ht Q e).comp (wm w)) :=
  translate_injective hc ht hQ (F.ellipticCharacter_differential hc ht hP hQ hx he)
    (weightForm_regular hc ht hP hind hx he)

include hP in
theorem EllipticParameter.free (hτ : F.EllipticParameter hc ht hQ φ τ)
    (hind : LinearIndependent ℝ F.form) (h : MatchesOrthogonal x φ) (hx : Discrete D x k) :
    Function.Injective (fun w : Wc => τ.comp (wm w)) := by
  obtain ⟨w,e,he,hw⟩ := (ellipticParameter_iff_oriented hc ht hQ h hx).mp hτ
  intro a b hab
  change τ.comp (wm a) = τ.comp (wm b) at hab
  apply mul_right_cancel (b := w⁻¹)
  apply ellipticCharacter_free hc ht hP hQ hind hx (he.signed h hx)
  simp only [← hw, ← translate_mul hc ht hQ, inv_mul_cancel_right, hab]

end Frame
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
