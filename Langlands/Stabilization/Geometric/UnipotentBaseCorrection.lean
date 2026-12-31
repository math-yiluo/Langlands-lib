import Langlands.Stabilization.Geometric.UnipotentRelativeFactors
import Langlands.Endoscopy.Global.AuxiliaryTwistTransport
import Langlands.Global.AdelicLocalDensity
import Langlands.Stabilization.Ordinary.RealizedDomains

/-! # Correction at a rational base point under auxiliary change -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology Function
open scoped Classical CategoryTheory.MonObj
open Langlands.Global Langlands.Endoscopy.Global Langlands.Endoscopy.Data
open Langlands.Stabilization.Geometric Langlands.Stabilization.Geometric.RegularOrbit
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] [NumberField F]

namespace Langlands.Stabilization.Geometric.RegularOrbit.Reference

variable {S S' : Setting F} {m : S.Datum} {m' : S'.Datum}
    {Z : GlobalCentralTorus S.G} {Z' : GlobalCentralTorus S'.G}
    {R : Realization m} {R' : Realization m'} {ξ : Z.Character} {ξ' : Z'.Character}
    {T : TransferSetup R ξ} {T' : TransferSetup R' ξ'}
    {Y : TransferData T} {P : T.ProductFormula} {b : T.BasePoint}
    {Y' : TransferData T'} {P' : T'.ProductFormula} {b' : T'.BasePoint}
    {V : Finset (Place F)}

/-- A global limit of the scalar products determines their product on the
specified level, using the canonical comparison only outside that level. -/
theorem correction (l : Y.Normalization P b) (r : Y'.Normalization P' b')
    (hV : S.IsAdmissible V) (hV' : S'.IsAdmissible V) (χ : Place F → ℂˣ)
    (hχ : Tendsto (fun U : Finset (Place F) => ∏ v ∈ U, χ v) atTop (𝓝 (P.pairing b / P'.pairing b')))
    (hout : ∀ v ∉ V, χ v * P.canonical v (b.atPlace v) = P'.canonical v (b'.atPlace v)) :
    (∏ v ∈ V, χ v) =
      ((ofNormalization l hV).pairing * (ofNormalization l hV).outside) /
      ((ofNormalization r hV').pairing * (ofNormalization r hV').outside) := by
  let a := fun v => Y.value v (b.atPlace v)
  let a' := fun v => Y'.value v (b'.atPlace v)
  let f := fun v => χ v * a v / a' v
  have he : ∀ v ∉ V, f v = 1 := by
    intro v hv
    dsimp [f,a,a']
    rw [l.value_eq_canonical (fun h => hv (hV h)),r.value_eq_canonical (fun h => hv (hV' h)),
      hout v hv,div_self']
  have ha : HasFiniteMulSupport a := l.finite b.toAdelicPair
  have ha' : HasFiniteMulSupport a' := r.finite b'.toAdelicPair
  have hlim := (hχ.mul_const (P.pairing b)⁻¹).div_const (P'.pairing b')⁻¹
  have hev : (fun _ : Finset (Place F) => ∏ v ∈ V, f v) =ᶠ[atTop]
      (fun U => (∏ v ∈ U, χ v) * (P.pairing b)⁻¹ / (P'.pairing b')⁻¹) := by
    filter_upwards [eventually_ge_atTop V,eventually_ge_atTop ha.toFinset,
      eventually_ge_atTop ha'.toFinset] with U h h₁ h₂
    have e₁ : ∏ v ∈ U, a v = (P.pairing b)⁻¹ :=
      (finprod_eq_prod_of_mulSupport_toFinset_subset a ha h₁).symm.trans l.base
    have e₂ : ∏ v ∈ U, a' v = (P'.pairing b')⁻¹ :=
      (finprod_eq_prod_of_mulSupport_toFinset_subset a' ha' h₂).symm.trans r.base
    rw [Finset.prod_subset h (fun v _ hv => he v hv)]
    simp only [f,Finset.prod_div_distrib,Finset.prod_mul_distrib,e₁,e₂]
  have hprod : ∏ v ∈ V, f v = P.pairing b / P'.pairing b' * (P.pairing b)⁻¹ / (P'.pairing b')⁻¹ :=
    tendsto_nhds_unique tendsto_const_nhds (hlim.congr' hev.symm)
  have hp : ∏ v ∈ V, f v = 1 := by
    rw [hprod,div_eq_one,div_eq_mul_inv,mul_right_comm,mul_inv_cancel,one_mul]
  have e₁ : ∏ v ∈ V, a v = ((ofNormalization l hV).pairing * (ofNormalization l hV).outside)⁻¹ :=
    (ofNormalization l hV).product
  have e₂ : ∏ v ∈ V, a' v = ((ofNormalization r hV').pairing * (ofNormalization r hV').outside)⁻¹ :=
    (ofNormalization r hV').product
  simp only [f,Finset.prod_div_distrib,Finset.prod_mul_distrib,e₁,e₂,div_eq_one] at hp
  exact (mul_inv_eq_iff_eq_mul.mp hp).trans ((mul_comm _ _).trans (div_eq_mul_inv _ _).symm)

end Langlands.Stabilization.Geometric.RegularOrbit.Reference

namespace Langlands.Endoscopy.Global.Realization.QuasiSplitAuxiliary.Attached.Hom.Cocenter

local instance : DecidableEq (Place F) := Classical.decEq _

variable {S : Setting F} {D : S.Datum} {R : Realization D}
    {pair : GlobalTorusPairingFamily F S.W} {C A : R.QuasiSplitAuxiliary}
    {P : Attached pair C} {Q : Attached pair A} {h : Hom P Q}
    {Z : GlobalCentralTorus S.G} {ζ : Z.Character} {e : Z.Z.toGrp ⟶ S.twist.star.G}
    {J : CentralDualProjection S.projection.toMonoidHom S.dualModel e}
    {U : Side P ζ J} {s : TransferLevels S.G} (L : h.Cocenter)
    {M : S.WeilModel} (hn : M.Normalized pair)

/-- The inverse character that occurs in the pullback of tests, evaluated
at the local coordinates of the finer base point. -/
def baseWeight (b : (U.setup s).BasePoint) (v : Place F) : ℂˣ :=
  L.weight v (b.atPlace v).q.val.2.val

include hn in
theorem baseWeight_tendsto (b : (U.setup s).BasePoint) :
    Tendsto (fun V : Finset (Place F) => ∏ v ∈ V, L.baseWeight b v) atTop (𝓝 1) := by
  let := C.group.reductive.isAffineHom
  let := isAffine_of_isAffineHom C.group.G.X.hom
  have hlim := ((map_continuous L.character).tendsto b.δ).comp
    (AdelicGroupPoints.tendsto_truncate F C.group.G b.δ)
  have he : L.character b.δ = 1 := by
    obtain ⟨x,hx⟩ := b.rational
    rw [hx]
    exact L.automorphic hn x
  rw [he] at hlim
  have hv (v : Place F) :
      L.baseWeight b v = (L.character (AdelicGroupPoints.ofPlace F C.group.G v
        (AdelicGroupPoints.atPlace F C.group.G v b.δ)))⁻¹ := by
    unfold baseWeight
    rw [b.target v]
    change (L.character (AdelicGroupPoints.ofPlace F C.group.G v
      (((C.H.localization v).component C.index).toPlacePoints
        (((C.H.localization v).component C.index).atPlace b.δ))))⁻¹ = _
    rw [Langlands.Stabilization.Ordinary.RealizedLevels.toPlacePoints_atPlace]
  have ht (V : Finset (Place F)) : (∏ v ∈ V, L.baseWeight b v) =
      (L.character (AdelicGroupPoints.truncate F C.group.G V b.δ))⁻¹ := by
    induction V using Finset.induction_on with
    | empty => simp
    | insert v V hv' ih =>
      rw [Finset.prod_insert hv',hv,ih,
        AdelicGroupPoints.truncate_insert F C.group.G V b.δ v hv',map_mul,mul_inv]
  simp only [ht]
  simpa only [inv_one,Function.comp_def] using hlim.inv

variable {S₀ : Setting F} {m₀ : S₀.Datum} {R₀ : Realization m₀}
    {Z₀ : GlobalCentralTorus S₀.G} {ξ₀ : Z₀.Character} {T : TransferSetup R₀ ξ₀}
    {Y : TransferData T} {p : T.ProductFormula} {b : T.BasePoint}
    {Y' : TransferData (U.setup s)} {p' : (U.setup s).ProductFormula} {b' : (U.setup s).BasePoint}
    {V : Finset (Place F)}

include hn in
theorem baseWeight_product (l : Y.Normalization p b) (r : Y'.Normalization p' b')
    (hV : S₀.IsAdmissible V) (hV' : S.IsAdmissible V)
    (he : p.pairing b = p'.pairing b')
    (hout : ∀ v ∉ V, L.baseWeight b' v * p.canonical v (b.atPlace v) =
      p'.canonical v (b'.atPlace v)) :
    (∏ v ∈ V, L.baseWeight b' v) =
      ((Reference.ofNormalization l hV).pairing * (Reference.ofNormalization l hV).outside) /
      ((Reference.ofNormalization r hV').pairing * (Reference.ofNormalization r hV').outside) := by
  apply Reference.correction l r hV hV' _ _ hout
  rw [he,div_self']
  exact L.baseWeight_tendsto hn b'

end Langlands.Endoscopy.Global.Realization.QuasiSplitAuxiliary.Attached.Hom.Cocenter
