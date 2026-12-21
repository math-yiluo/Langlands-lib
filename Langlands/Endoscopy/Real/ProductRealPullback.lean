import Langlands.Endoscopy.Real.ProductRealBased
import Langlands.Endoscopy.Real.ProductRealTransport
import Langlands.Representation.RealReductive.CartanConjugateCompact
import Langlands.Representation.RealReductive.CompactCartanSplitCenter
import Langlands.Representation.RealReductive.EllipticCartanRootCharacter
import Langlands.Representation.RealReductive.RhoCoverDifferentialExistence

/-! # Pulling the ordinary torus parameter back to the compact Cartan -/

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
  {P Q : Finset (𝔥 →ₗ[ℝ] ℂ)} (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P) (hQ : R.IsCartanPositiveSystem 𝔥 Q)
  {τ : R.rhoCover 𝔥 Q →* ℂˣ} {Θ : R.zeroGroup → ℂ} {c : ℂ}

local notation "H" => R.cartanSubgroup 𝔥
local notation "W" => R.cartanWeylGroup 𝔥
local notation "hI" => connectedRealPointsInnerType A G R hc
local notation "hh" => IsCompactCartan.isThetaStableCartan R ht
local notation "wm" => rhoCoverWeylMap hc hh hQ

variable {s : Shape} {k : s.I → ℕ} {D : RealData.{r} s} {x : RealSum}
  {F : Frame R 𝔥 P s} {n : ℕ} {α : LRep .archimedean RealWeil (2 * (s.NS / 2))}
  {β : LRep .archimedean RealWeil n} {μ : Measure R.zeroGroup} {π : HilbertRepresentation.{v,w} G}

/-- The unitary coordinates of the compact Cartan. -/
def toTorus (F : Frame R 𝔥 P s) (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥) :
    H →* Torus s where
  toFun t j := ⟨(F.coord j t : ℂ), by
    let _ : CompactSpace H := R.compactSpace_cartanSubgroup_of_isEllipticCartan
      (connectedRealPointsInnerType A G R hc) ht.isEllipticCartan
    exact mem_sphere_zero_iff_norm.mpr (norm_eq_one_of_compactSpace _ (F.continuous j) t)⟩
  map_one' := by funext j; apply Circle.ext; simp
  map_mul' a b := funext fun j => Circle.ext (congrArg Units.val (map_mul (F.coord j) a b))

theorem continuous_toTorus (F : Frame R 𝔥 P s) : Continuous (F.toTorus hc ht) :=
  continuous_pi fun j => Continuous.subtype_mk (Units.continuous_val.comp (F.continuous j)) _

theorem torusBase_comp (F : Frame R 𝔥 P s) (e : Index s → ℤ) :
    (torusBase e).comp (F.toTorus hc ht) =
      (∏ j, F.coord j ^ e j) / ∏ j, F.coord j ^ (j.val + s.NO % 2) := by
  refine MonoidHom.ext fun t => ?_
  have hu (j : Index s) : Circle.toUnits (F.toTorus hc ht t j) = F.coord j t := Units.ext rfl
  simp only [MonoidHom.comp_apply, torusBase, MonoidHom.coe_mk, OneHom.coe_mk, map_zpow, hu,
    MonoidHom.div_apply, MonoidHom.finsetProd_apply, MonoidHom.zpow_apply, MonoidHom.pow_apply]
  rw [← Finset.prod_div_distrib]
  simp only [zpow_sub, rhoIndex, zpow_natCast, div_eq_mul_inv]

theorem torusBase_position (F : Frame R 𝔥 P s) (hx : Discrete D x k) {e : Index s → ℤ}
    (he : SignedSpectrum x e) : ∃ (p : Position s) (b : Orthogonal s → Bool),
      F.weightForm e = F.parameter k p b ∧ F.weightLift e = F.lift k p b ∧
        (torusBase e).comp (F.toTorus hc ht) = F.base k p b := by
  obtain ⟨p,b,hd,hl⟩ := F.exists_position hx he
  refine ⟨p,b,hd,hl,MonoidHom.ext fun t => ?_⟩
  obtain ⟨y,rfl⟩ := R.rhoCoverProjection_surjective 𝔥 P t
  rw [torusBase_comp]
  have h := DFunLike.congr_fun hl y
  rw [weightLift, lift, rhoCoverCharacter_apply, rhoCoverCharacter_apply] at h
  exact mul_left_cancel h

/-- The genuine parameter is the pullback of an ordinary torus character with
the prescribed standard trace, allowing a real Weyl translate and a change of
positive system. -/
def BasedParameter (F : Frame R 𝔥 P s) (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
    (hQ : R.IsCartanPositiveSystem 𝔥 Q) (β : LRep .archimedean RealWeil n)
    (τ : R.rhoCover 𝔥 Q →* ℂˣ) : Prop :=
  R.IsGenuineRhoCoverCharacter 𝔥 Q τ ∧ ∃ (w : W) (χ : Torus s →* ℂˣ),
    basedTrace χ = weilCircleTrace β ∧ τ.comp (rhoCoverWeylMap hc ht.isThetaStableCartan hQ w) =
      R.rhoCoverCharacter 𝔥 Q (adapt P Q (χ.comp (F.toTorus hc ht)))

include hP in
theorem SpectralParameter.based (hs : F.SpectralParameter hc ht x τ) (hx : Discrete D x k)
    (hf : AngularFactors s x α β) : F.BasedParameter hc ht hQ β τ := by
  obtain ⟨lam,w,e,hd,he,hw,hz⟩ := hs.2
  obtain ⟨p,b,hd',hl,he'⟩ := F.torusBase_position hc ht hx he
  refine ⟨hs.1,w,torusBase e,(basedTrace_iff hx hf _).mpr ⟨e,rfl,he⟩,?_⟩
  have hg : R.IsGenuineRhoCoverCharacter 𝔥 Q (τ.comp (wm w)) :=
    isGenuineRhoCoverCharacter_comp_rhoCoverWeylHom hI hh w.out hQ hs.1
  have hwd : R.IsRhoCoverDifferential 𝔥 Q (τ.comp (wm w)) (F.parameter k p b) := by
    rw [← hd', ← hw]
    exact isRhoCoverDifferential_comp_rhoCoverWeylHom hI hh w.out hQ hc hd
  have hb : rhoCoverCharacterToBase hg = adapt P Q (F.base k p b) := by
    rcases hz with hconn | hz
    · let _ := hconn
      refine MonoidHom.ext fun t => F.base_eq_on_component hc ht hP hQ k p b hg hwd t ?_
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      exact Set.mem_univ _
    · refine F.base_eq_adapt hc ht hP hQ k p b hg hwd ?_
      rw [← hl, ← hz]
      refine MonoidHom.ext fun z => ?_
      change τ (wm w (rhoCoverCentralLift hI Q z)) = τ (rhoCoverCentralLift hI Q z)
      rw [rhoCoverWeylMap_centralLift]
  rw [he', ← hb]
  refine MonoidHom.ext fun y => ?_
  rw [rhoCoverCharacter_apply, rhoCoverCharacterToBase_apply, mul_div_cancel]

include hP in
theorem BasedParameter.spectral (hb : F.BasedParameter hc ht hQ β τ) (hx : Discrete D x k)
    (hf : AngularFactors s x α β) : F.SpectralParameter hc ht x τ := by
  obtain ⟨w,χ,htr,hw⟩ := hb.2
  obtain ⟨e,rfl,he⟩ := (basedTrace_iff hx hf χ).mp htr
  obtain ⟨p,b,hd',hl,he'⟩ := F.torusBase_position hc ht hx he
  rw [he'] at hw
  obtain ⟨lam,hd⟩ := R.exists_isRhoCoverDifferential hc hh hQ hb.1.1
  refine ⟨hb.1,lam,w,e,hd,he,?_,Or.inr ?_⟩
  · have hw' : R.IsRhoCoverDifferential 𝔥 Q (τ.comp (wm w)) (F.parameter k p b) := by
      rw [hw]
      exact isRhoCoverDifferential_rhoCoverCharacter hh
        (fun _ hα => R.finrank_cartanRootSpace_eq_one hh hα) hQ (F.adapt_exp ht hP hQ k p b)
    have hwd : R.IsRhoCoverDifferential 𝔥 Q (τ.comp (wm w)) (R.sliceWeylRate hI hh lam w) :=
      isRhoCoverDifferential_comp_rhoCoverWeylHom hI hh w.out hQ hc hd
    rw [hd']
    refine LinearMap.ext fun X => ?_
    have hs : Function.Surjective (R.cartanZeroToCartan 𝔥) :=
      fun _ => exists_cartanZeroToCartan_eq (fun _ =>
        R.connectedComponentOfOne_le_zeroGroup_of_lieSplitComponent_eq_bot
          (R.lieSplitComponent_eq_bot_of_isCompactCartan ht) (R.exp_mem_connectedComponent_one _))
    obtain ⟨Y,rfl⟩ := hs X
    exact isRhoCoverDifferential_eq_on_cartanZeroLieAlgebra hwd hw' Y
  · rw [hl]
    refine MonoidHom.ext fun z => ?_
    have hz := DFunLike.congr_fun hw (rhoCoverCentralLift hI Q z)
    rw [MonoidHom.comp_apply, rhoCoverWeylMap_centralLift, rhoCoverCharacter_apply] at hz
    have hξ : R.rhoShiftCharacter 𝔥 P Q z.val = 1 := by
      rw [rhoShiftCharacter_apply]
      exact Finset.prod_eq_one fun a _ => cartanRootCharacter_eq_one_of_mem_cartanCentralSubgroup hI a z
    change τ (rhoCoverCentralLift hI Q z) = 1 * (F.base k p b z.val / R.rhoShiftCharacter 𝔥 P Q z.val) at hz
    rw [hξ, div_one] at hz
    exact hz

include hP in
theorem BasedParameter.occurs (hb : F.BasedParameter hc ht hQ β τ) (hx : Discrete D x k)
    (hf : AngularFactors s x α β) (hind : LinearIndependent ℝ F.form)
    (hπ : R.IsDiscreteSeriesModuloSplit μ 1 π) (hΘ : IsRegularCharacterFunction π 1 μ Θ)
    (hn : c ≠ 0) (h : StrongFormula Q (rhoCoverCharacterToBase hb.1) Θ c) :
    F.SpectralFamily μ x π :=
  (hb.spectral hc ht hP hQ hx hf).occurs hc ht hP hQ hind hx hπ hΘ hn h

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame
