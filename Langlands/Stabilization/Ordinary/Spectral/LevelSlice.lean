import Langlands.Stabilization.Ordinary.Spectral.ProjectionContinuity
import Langlands.TraceFormula.Ordinary.ProjectedTests

/-! Restriction of projected ordinary tests to a compatible finite level. -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported Pointwise
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula.Ordinary CentralFibre

namespace Langlands.Stabilization.Ordinary.Spectral

attribute [local instance] CentralDatum.invariant CentralDatum.finite

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {A : CentralDatum F G} (L : A.Level)

local notation "H" => normOneSubgroup F G
local notation "P" => localDomain L.V A.Z
local notation "W" => awaySubgroup F G L.V

/-- Insertion of the identity in the coordinates away from the level. -/
def levelInclusion : P →* domain A.Z where
  toFun p := ⟨ofPlaces F G L.V p.val, p.property⟩
  map_one' := Subtype.ext (map_one (ofPlaces F G L.V))
  map_mul' p q := Subtype.ext (map_mul (ofPlaces F G L.V) p.val q.val)

/-- Restriction of a height projection to its coordinates at the level. -/
def levelSlice (f : A.D.normOne) (p : P) : ℂ := A.project f (levelInclusion L p)

variable [LocallyOfFiniteType G.X.hom]

theorem levelSlice_mem_continuous (hd : IsClosed (domain A.Z : Set (AdelicGroupPoints F G)))
    (f : A.D.normOne) : levelSlice L f ∈ continuousTestSubmodule _ L.character := by
  have hg := height_project_mem A.Z A.central A.closed hd A.dz A.ζ A.continuous f.val
  have hi : Continuous (levelInclusion L) :=
    ((ofPlaces F G L.V).continuous.comp continuous_subtype_val).subtype_mk _
  refine ⟨hg.1.comp hi, ?_, ?_⟩
  · intro z p
    unfold levelSlice
    rw [map_mul]
    exact project_mul A.Z A.dz A.ζ f.val (localInclusion L.V A.Z ⟨z.val.val, z.property⟩)
      (levelInclusion L p)
  · obtain ⟨C, hc, hs⟩ := hg.2.2
    let r (x : domain A.Z) := atPlaces F G L.V x.val
    have hr : Continuous r := (atPlaces F G L.V).continuous.comp continuous_subtype_val
    have hp : IsClosed (P : Set (PlacesPoints F G L.V)) := hd.preimage (ofPlaces F G L.V).continuous
    let B := (Subtype.val : P → PlacesPoints F G L.V) ⁻¹' (r '' C)
    have hb : IsCompact B := hp.isClosedEmbedding_subtypeVal.isCompact_preimage (hc.image hr)
    have hz : IsClosed ((localCenter L.V A.Z).subgroupOf P : Set P) :=
      A.closed.preimage ((ofPlaces F G L.V).continuous.comp continuous_subtype_val)
    refine ⟨B, hb, closure_minimal ?_ (hz.mul_right_of_isCompact hb)⟩
    intro p hne
    obtain ⟨z, hzc, c, hC, he⟩ := hs (subset_closure (show levelInclusion L p ∈
      Function.support (project A.Z A.dz A.ζ f.val) from hne))
    have hzr : r z ∈ localCenter L.V A.Z := L.split _ hzc
    let a : P := ⟨r z, localCenter_le L.V A.Z hzr⟩
    refine ⟨a, hzr, a⁻¹ * p, ⟨c, hC, ?_⟩, mul_inv_cancel_left _ _⟩
    have he' := congrArg r he
    change atPlaces F G L.V (z.val * c.val) = atPlaces F G L.V (ofPlaces F G L.V p.val) at he'
    rw [map_mul, atPlaces_ofPlaces] at he'
    exact eq_inv_mul_iff_mul_eq.mpr he'

omit [LocallyOfFiniteType G.X.hom] in
theorem level_mem_normOne {k : W} (hk : k ∈ L.K) : k.val ∈ H :=
  (characterLog_eq_zero_iff F G k.val).mp (awayHeight_eq_one_of_compact F G L.V L.K L.compact hk)

/-- A test supported at the outside level and invariant on the right under it. -/
def FitsLevel (f : A.D.normOne) : Prop :=
  (∀ y : H, f.val y ≠ 0 → awayPart F G L.V y.val ∈ L.K) ∧
    ∀ (k : W) (hk : k ∈ L.K) (y : H), f.val (y * ⟨k.val, level_mem_normOne L hk⟩) = f.val y

omit [LocallyOfFiniteType G.X.hom] in
theorem project_right_mul {f : A.D.normOne} (hf : FitsLevel L f) (x : domain A.Z)
    {k : W} (hk : k ∈ L.K) :
    A.project f (x * ofNormOne A.Z ⟨k.val, level_mem_normOne L hk⟩) = A.project f x := by
  let z := shift A.Z x
  let t : H := ⟨k.val, level_mem_normOne L hk⟩
  have hm : z.val * (x * ofNormOne A.Z t).val ∈ H := by
    change z.val * (x.val * t.val) ∈ H
    rw [← mul_assoc]
    exact Subgroup.mul_mem _ (shift_mem A.Z x) t.property
  rw [A.project_apply, project_integral A.Z A.dz A.ζ f.val _ z hm,
    project_integral A.Z A.dz A.ζ f.val x z (shift_mem A.Z x)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  have he : u.val * (⟨_, hm⟩ : H) = (u.val * ⟨_, shift_mem A.Z x⟩) * t := by
    apply Subtype.ext
    change u.val.val * (z.val * (x.val * t.val)) = u.val.val * (z.val * x.val) * t.val
    rw [mul_assoc, mul_assoc]
  exact congrArg₂ (· * ·) ((congrArg f.val he).trans (hf.2 k hk _)) rfl

omit [LocallyOfFiniteType G.X.hom] in
theorem awayPart_mem_of_project_ne_zero {f : A.D.normOne} (hf : FitsLevel L f)
    {x : domain A.Z} (hx : A.project f x ≠ 0) :
    awayPart F G L.V x.val ∈ (L.K : Set W) * (awayCenter L.V A.Z : Set W) := by
  let s := shift A.Z x
  let t : H := ⟨_, shift_mem A.Z x⟩
  obtain ⟨u, hu⟩ : ∃ u : kernel A.Z, f.val (u.val * t) ≠ 0 := by
    by_contra! he
    apply hx
    rw [A.project_apply, project_integral A.Z A.dz A.ζ f.val x s (shift_mem A.Z x)]
    change (∫ u : kernel A.Z, f.val (u.val * t) * _ ∂A.dz) = 0
    simp only [he, zero_mul, integral_zero]
  let z := inclusion A.Z u * s
  have hz : awayPart F G L.V z.val ∈ awayCenter L.V A.Z :=
    A.Z.mul_mem (A.Z.inv_mem (L.split z.val z.property)) z.property
  refine ⟨_, hf.1 _ hu, _, (awayCenter L.V A.Z).inv_mem hz, ?_⟩
  have he : (u.val * t).val = x.val * z.val := by
    rw [Subgroup.mem_center_iff.mp (A.central z.property) x.val]
    exact (mul_assoc u.val.val s.val x.val).symm
  rw [he]
  have hr := congrArg Prod.snd (map_mul (placesDecomposition F G L.V).symm x.val z.val)
  exact mul_inv_eq_iff_eq_mul.mpr hr

omit [LocallyOfFiniteType G.X.hom] in
theorem project_eq_extend_levelSlice {f : A.D.normOne} (hf : FitsLevel L f) :
    A.project f = extend L.V A.Z L.K A.ζ (levelSlice L f) := by
  funext x
  rw [extend_apply]
  by_cases hw : awayPart F G L.V x.val ∈ (L.K : Set W) * (awayCenter L.V A.Z : Set W)
  · obtain ⟨k, hk, w, hw, he⟩ := hw
    let z : awayCenter L.V A.Z := ⟨w, hw⟩
    let a := awayInclusion L.V A.Z z
    let t : H := ⟨k.val, level_mem_normOne L hk⟩
    have hx : ofPlaces F G L.V (atPlaces F G L.V x.val) * (k.val * w.val) = x.val := by
      exact (congrArg (fun y : W => ofPlaces F G L.V (atPlaces F G L.V x.val) * y.val) he).trans
        ((placesDecomposition F G L.V).apply_symm_apply x.val)
    have hp : atPlaces F G L.V x.val ∈ P := by
      have hm := (domain A.Z).mul_mem (ofNormOne A.Z t).property (ofCentral A.Z a).property
      change ofPlaces F G L.V (atPlaces F G L.V x.val) ∈ domain A.Z
      exact ((domain A.Z).mul_mem_cancel_right hm).mp (hx.symm ▸ x.property)
    rw [extendByZero_of_mem _ hp, ← he,
      awayUnit_mul (ζ := A.ζ.comp (awayInclusion L.V A.Z)) L.unramified hk z]
    let p : P := ⟨_, hp⟩
    have he' : ofCentral A.Z a * (levelInclusion L p * ofNormOne A.Z t) = x := by
      apply Subtype.ext
      change a.val * (ofPlaces F G L.V p.val * k.val) = x.val
      rw [← Subgroup.mem_center_iff.mp (A.central a.property), mul_assoc]
      exact hx
    calc
      A.project f x = A.project f (ofCentral A.Z a * (levelInclusion L p * ofNormOne A.Z t)) :=
        congrArg _ he'.symm
      _ = (A.ζ a : ℂ)⁻¹ * A.project f (levelInclusion L p * ofNormOne A.Z t) :=
        project_mul A.Z A.dz A.ζ f.val a _
      _ = _ := by rw [project_right_mul L hf _ hk, mul_comm]; rfl
  · rw [awayUnit_eq_zero hw, mul_zero]
    exact of_not_not (fun hn => hw (awayPart_mem_of_project_ne_zero L hf hn))

theorem exists_adelic_of_fitsLevel (hd : IsClosed (domain A.Z : Set (AdelicGroupPoints F G)))
    {f : A.D.normOne} (hf : FitsLevel L f) : ∃ g : L.space, A.project f = (L.adelic g).val := by
  have he := project_eq_extend_levelSlice L hf
  exact ⟨⟨levelSlice L f, (L.mem_space _).mpr ⟨levelSlice_mem_continuous L hd f, f, he⟩⟩, he⟩

end Langlands.Stabilization.Ordinary.Spectral
