import Langlands.Stabilization.Local.WeightedPadic.AdjointPrincipal
import Langlands.Stabilization.Local.WeightedPadic.SingularOrbitalReduction
import Langlands.Endoscopy.LieTrace.NullTripleProof
import Langlands.Endoscopy.LieTrace.Sl2DilationProof
import Langlands.Endoscopy.LieKernel.RegularAe
import Langlands.Endoscopy.Weighted.AbelianToral
import Langlands.Endoscopy.Weighted.ToralOrbitClosed
import Langlands.HarmonicAnalysis.FiniteDimensionalQuotient
import Langlands.LocalField.NonzeroParameter
import Langlands.AlgebraicGeometry.PointTopology.RationalPointEvaluation

/-! # Separating the center in adjoint descent -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology Function
open scoped CategoryTheory.MonObj
namespace Langlands.Stabilization.Local.WeightedPadic.AdjointDescent
open GroupScheme Endoscopy Endoscopy.Weighted.RationalLie HarmonicAnalysis Hecke.TestFunction
open scoped GroupScheme.Lie.FieldLie Endoscopy.Weighted.RationalLie Endoscopy.LieKernel.Instances
open Langlands.Algebra LieAlgebra

set_option maxRecDepth 6000
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false

variable {F : Type} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

open private center_fixed triple_of_derived from Langlands.Endoscopy.LieTrace.NullTripleProof

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

lemma regular_translate (hG : IsConnectedReductive G) {x : Space G} (hx : RegularTorus x)
    (z : LieAlgebra.center F (Space G)) : RegularTorus (z.val + x) := by
  apply AbelianToral.regular hG
  refine ⟨?_, ?_⟩
  · have he : MulAction.stabilizer (rationalPoints G) (z.val + x) =
        MulAction.stabilizer (rationalPoints G) x := by
      ext g
      change conjugation G g (z.val + x) = z.val + x ↔ conjugation G g x = x
      rw [map_add, center_fixed hG g _ z.property, add_right_inj]
    rw [he]
    exact hx.abelianToral.1
  · obtain ⟨-,T,t,ht,hc⟩ := hx
    have : IsAffineHom T.toGrp.X.hom := ht.2.1.isAffineHom
    obtain ⟨w,hw⟩ := (LieKernel.RegularCartan.mem_range_iff_lie_eq_zero x t hc (z.val + x)).mpr
      (by rw [lie_add, z.property x, lie_self, add_zero])
    exact ⟨T,t,ht,w.toMul,hw⟩

lemma regular_scalar (hG : IsConnectedReductive G) {x : Space G} (hx : RegularTorus x)
    (a : Fˣ) : RegularTorus (a.val • x) := by
  apply AbelianToral.regular hG
  refine ⟨?_, ?_⟩
  · have he : MulAction.stabilizer (rationalPoints G) (a.val • x) =
        MulAction.stabilizer (rationalPoints G) x := by
      ext g
      change conjugation G g (a.val • x) = a.val • x ↔ conjugation G g x = x
      rw [map_smul]
      exact (smul_right_injective _ a.ne_zero).eq_iff
    rw [he]
    exact hx.abelianToral.1
  · obtain ⟨-,T,t,ht,hc⟩ := hx
    have : IsAffineHom T.toGrp.X.hom := ht.2.1.isAffineHom
    obtain ⟨w,hw⟩ := (LieKernel.RegularCartan.mem_range_iff_lie_eq_zero x t hc (a.val • x)).mpr
      (by rw [lie_smul, lie_self, smul_zero])
    exact ⟨T,t,ht,w.toMul,hw⟩

theorem tdVector (F V : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [AddCommGroup V] [Module F V] [TopologicalSpace V]
    [FiniteDimensional F V] [IsModuleTopology F V] : TotallyDisconnectedSpace V := by
  have := LocalField.nonarchimedeanLocalFieldTotallyDisconnected F
  have := IsModuleTopology.toContinuousAdd F V
  have := IsModuleTopology.toContinuousSMul F V
  let e := (Module.finBasis F V).equivFun.symm
  let h : (Fin (Module.finrank F V) → F) ≃ₜ V :=
    ⟨e.toEquiv, IsModuleTopology.continuous_of_linearMap e.toLinearMap,
      IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap⟩
  exact h.totallyDisconnectedSpace

open Langlands.AlgebraicGeometry.PointTopology
local instance ptT2 : T2Space (rationalPoints G) := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  exact rationalPoint_t2Space F G
local instance ptLc : LocallyCompactSpace (rationalPoints G) := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  exact rationalPoint_locallyCompactSpace F G
local instance ptTd : TotallyDisconnectedSpace (rationalPoints G) := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  exact rationalPoint_totallyDisconnectedSpace_of_localField F G.X
local instance lieT2 : T2Space (Space G) := t2Space_of_finiteDimensional F (Space G)
local instance lieLc : LocallyCompactSpace (Space G) := locallyCompactSpace_of_finiteDimensional F (Space G)
local instance lieTd : TotallyDisconnectedSpace (Space G) := tdVector F (Space G)
local instance cont : ContinuousSMul (rationalPoints G) (Space G) := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  exact adjoint_continuous G

namespace Datum
variable (A : Datum F)

abbrev Z := ↥(LieAlgebra.center F (Space A.G))

local instance killing : IsKilling F (Space A.G ⧸ LieAlgebra.center F (Space A.G)) := by
  have : HasCentralRadical F (Space A.G) := Lie.hasCentralRadical_of_isConnectedReductive A.G A.reductive
  exact isKilling_centerQuotient (HasCentralRadical.radical_eq_center (R := F) (L := Space A.G))

local instance zmod : IsModuleTopology F A.Z := isModuleTopology_submodule
  (LieAlgebra.center F (Space A.G)).toSubmodule
local instance vmod : IsModuleTopology F A.V := isModuleTopology_submodule
  (LieAlgebra.derivedSeries F (Space A.G) 1).toSubmodule
local instance zlc : LocallyCompactSpace A.Z := locallyCompactSpace_of_finiteDimensional F A.Z
local instance vlc : LocallyCompactSpace A.V := locallyCompactSpace_of_finiteDimensional F A.V

local instance zt : T2Space A.Z := t2Space_of_finiteDimensional F A.Z
local instance vt : T2Space A.V := t2Space_of_finiteDimensional F A.V
local instance ztd : TotallyDisconnectedSpace A.Z := tdVector F A.Z
local instance vtd : TotallyDisconnectedSpace A.V := tdVector F A.V

def split : A.Z × A.V ≃ₜ Space A.G := by
  have := IsModuleTopology.toContinuousAdd F A.Z
  have := IsModuleTopology.toContinuousSMul F A.Z
  have := IsModuleTopology.toContinuousAdd F A.V
  have := IsModuleTopology.toContinuousSMul F A.V
  have : ContinuousAdd (A.Z × A.V) := inferInstance
  have : ContinuousSMul F (A.Z × A.V) := inferInstance
  let e : (A.Z × A.V) ≃ₗ[F] Space A.G := (centerProdDerivedEquiv (K := F) (L := Space A.G)).toLinearEquiv
  exact ⟨e.toEquiv, IsModuleTopology.continuous_of_linearMap e.toLinearMap,
    IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap⟩

lemma split_apply (z : A.Z) (v : A.V) : A.split (z,v) = z.val + v.val := rfl

local instance act : MulAction (rationalPoints A.G) A.V where
  smul := fun g v => A.action g v
  one_smul v := Subtype.ext (one_smul (rationalPoints A.G) v.val)
  mul_smul g h v := Subtype.ext (mul_smul g h v.val)

local instance actCont : ContinuousSMul (rationalPoints A.G) A.V :=
  ⟨(continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

lemma split_equiv (g : rationalPoints A.G) (z : A.Z) (v : A.V) :
    g • A.split (z,v) = A.split (z,g • v) := by
  change conjugation A.G g (z.val + v.val) = z.val + conjugation A.G g v.val
  rw [map_add, center_fixed A.reductive g _ z.property]

lemma split_regular (z : A.Z) (v : A.V) : LieKernel.Regular A.G (A.split (z,v)) ↔
    LieKernel.Regular A.G v.val := by
  constructor
  · intro h
    have h' := regular_translate A.reductive h (-z)
    change RegularTorus (-z.val + (z.val + v.val)) at h'
    rwa [neg_add_cancel_left] at h'
  · exact fun h => regular_translate A.reductive h z

lemma cov_iff (D : Distribution A.V) : A.Covariant D ↔ Cov A.χ D := by
  refine ⟨fun h g f => h g f _ (fun _ => rfl), fun h g f t ht => ?_⟩
  have he : t = pullback (Homeomorph.smul g) f := by ext v; exact ht v
  rw [he, h g]

lemma kernel_iff (f : SchwartzBruhat A.V) : A.RegularKernel f ↔
    Kernel A.χ (fun v : A.V => LieKernel.Regular A.G v.val) f := by
  constructor
  · intro hf v hv D hs hc
    apply hf D
    refine ⟨(A.cov_iff D).mpr hc, v, hv, 1, ?_⟩
    simpa only [one_smul] using (show D ∈ Distribution.supportedOn
      (Set.range (fun g : rationalPoints A.G => A.action g v)) from hs)
  · rintro hf D ⟨hc,v,hv,a,hs⟩
    apply hf (a • v) (regular_scalar A.reductive hv a) D _ ((A.cov_iff D).mp hc)
    have e : MulAction.orbit (rationalPoints A.G) (a • v) =
        Set.range (fun g => a • A.action g v) := by
      change Set.range (fun g => A.action g (a.val • v)) = Set.range (fun g => a.val • A.action g v)
      simp only [map_smul]
    rw [e]
    exact hs

lemma full_density (hd : A.Density) (f : SchwartzBruhat (Space A.G))
    (hf : Kernel A.χ (LieKernel.Regular A.G) f) (D : Distribution (Space A.G)) (hD : Cov A.χ D) :
    D f = 0 := by
  apply product_density A.split A.split_equiv A.split_regular _ f hf D hD
  exact fun b hb S hS => hd b ((A.kernel_iff b).mpr hb) S ((A.cov_iff S).mpr hS)

lemma nilpotent_mem (v : A.V) (hn : IsNilpotent (ad F (Space A.G) v.val)) : v ∈ A.cone := by
  by_cases hv : v.val = 0
  · exact fun p _ _ => congrArg p hv
  have : HasCentralRadical F (Space A.G) := Lie.hasCentralRadical_of_isConnectedReductive A.G A.reductive
  obtain ⟨h,f,ht⟩ := triple_of_derived hv v.property hn
  intro p hp hi
  have := LocalField.nhdsNE_zero_neBot F
  have hlim : Tendsto (fun a : F => p (a^2 • v.val)) (𝓝[≠] 0) (𝓝 (p 0)) := by
    have := IsModuleTopology.toContinuousSMul F (Space A.G)
    have hcont : Continuous (fun a : F => p (a^2 • v.val)) :=
      hp.comp ((continuous_id.pow 2).smul continuous_const)
    simpa using hcont.continuousWithinAt (s := {0}ᶜ) (x := 0) |>.tendsto
  have he : (fun a : F => p (a^2 • v.val)) =ᶠ[𝓝[≠] 0] fun _ => p v.val := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    obtain ⟨g,hg⟩ := LieTrace.sl2Dilation A.G ht (Units.mk0 a ha)
    have hgv := hg v.val 2 (by simpa using ht.lie_h_e_smul F)
    have heq : g • v.val = a^2 • v.val := by
      change g • v.val = a ^ (2 : ℤ) • v.val at hgv
      simpa using hgv
    exact (congrArg p heq.symm).trans (hi g _)
  exact tendsto_nhds_unique tendsto_const_nhds (hlim.congr' he)

/-- It suffices to deal with tests on the entire algebra supported where the
adjoint endomorphism is not nilpotent. -/
lemma reduce (off : ∀ f, Kernel A.χ (LieKernel.Regular A.G) f →
    (∀ x ∈ support (f : Space A.G → ℂ), ¬ IsNilpotent (ad F (Space A.G) x)) →
    ∀ D, Cov A.χ D → D f = 0)
    (f : SchwartzBruhat A.V) (hf : A.RegularKernel f)
    (hn : 0 < Module.finrank F A.V → ∀ v ∈ A.cone, f v = 0)
    (D : Distribution A.V) (hD : A.Covariant D) : D f = 0 := by
  by_cases hd : 0 < Module.finrank F A.V
  · obtain ⟨U,hUc,hU,h0,-⟩ := exists_compact_clopen (univ_mem : Set.univ ∈ 𝓝 (0 : A.Z))
    let a := characteristic hU hUc
    have ha : a 0 = 1 := by rw [show a = characteristic hU hUc from rfl, characteristic_apply,
      Set.indicator_of_mem h0]
    have hk := ((A.kernel_iff f).mp hf).along A.split A.split_equiv A.split_regular a
    have hs (x) (hx : x ∈ support (along A.split a f : Space A.G → ℂ))
        (hh : IsNilpotent (ad F (Space A.G) x)) : False := by
      obtain ⟨⟨z,v⟩,rfl⟩ := A.split.surjective x
      have he : ad F (Space A.G) (A.split (z,v)) = ad F (Space A.G) v.val := by
        apply LinearMap.ext
        intro y
        change ⁅z.val + v.val, y⁆ = ⁅v.val, y⁆
        rw [add_lie, ← lie_skew z.val y, z.property y, neg_zero, zero_add]
      rw [he] at hh
      exact hx (by rw [along_apply, hn hd v (A.nilpotent_mem v hh), mul_zero])
    have e := off _ hk hs _ (((A.cov_iff D).mp hD).fiber A.split A.split_equiv 0)
    have he : fiber A.split 0 (along A.split a f) = f := by
      ext v
      change along A.split a f (A.split (0,v)) = f v
      rw [along_apply, ha, one_mul]
    rwa [LinearMap.comp_apply, he] at e
  · have := Module.finrank_zero_iff.mp (Nat.eq_zero_of_not_pos hd : Module.finrank F A.V = 0)
    have := IsModuleTopology.isTopologicalAddGroup F (Space A.G)
    obtain ⟨x,hx⟩ := (LieKernel.RegularGeneric.ae_regular A.reductive Measure.addHaar).exists
    obtain ⟨⟨z,v⟩,rfl⟩ := A.split.surjective x
    apply (A.kernel_iff f).mp hf v ((A.split_regular z v).mp hx) D _ ((A.cov_iff D).mp hD)
    intro t ht
    have he : t = 0 := by
      ext w
      exact ht w (MulAction.mem_orbit_iff.mpr ⟨1,Subsingleton.elim _ _⟩)
    rw [he, map_zero]

end Datum
end Langlands.Stabilization.Local.WeightedPadic.AdjointDescent
