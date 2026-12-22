import Langlands.Stabilization.Ordinary.Spectral.AdelicAction
import Langlands.Stabilization.Ordinary.Spectral.LevelCoverage

/-! # A common finite level for all archimedean transforms of an ambient test -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2500

open CategoryTheory AlgebraicGeometry Filter
open NumberField hiding FinitePlace InfinitePlace
open scoped CategoryTheory.MonObj CompactlySupported Topology
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.TraceFormula.Ordinary CentralFibre

namespace Langlands.Stabilization.Ordinary.Spectral

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {A : CentralDatum F G} (L : A.Level)

local notation "B" => AdelicGroupPoints F G
local notation "Bf" => FiniteAdelicGroupPoints F G
local notation "M" => InfiniteAdelicGroupPoints F G
local notation "W" => awaySubgroup F G L.V
local notation "sl" => functionInfiniteSlice F G
local notation "Op" => (M → ℂ) →ₗ[ℂ] (M → ℂ)

/-- Ambient tests supported in the outside level and right invariant under it.
These requirements apply before restriction to the norm-one group. -/
def ambientLevel : Submodule ℂ A.D.ordinary.space where
  carrier := {f | (∀ y : B, f.val y ≠ 0 → awayPart F G L.V y ∈ L.K) ∧
    ∀ k : W, k ∈ L.K → ∀ y : B, f.val (y * k.val) = f.val y}
  zero_mem' := ⟨fun _ h => (h rfl).elim, fun _ _ _ => rfl⟩
  add_mem' := by
    intro f g hf hg
    constructor
    · intro y hy
      by_cases he : f.val y = 0
      · exact hg.1 y (fun h => hy (show f.val y + g.val y = 0 by rw [he, h, add_zero]))
      · exact hf.1 y he
    · exact fun k hk y => congrArg₂ (· + ·) (hf.2 k hk y) (hg.2 k hk y)
  smul_mem' := by
    intro c f hf
    refine ⟨fun y hy => hf.1 y ?_, fun k hk y => congrArg (c • ·) (hf.2 k hk y)⟩
    exact fun he => hy (show c • f.val y = 0 by rw [he, smul_zero])

theorem fitsLevel_of_ambient {f : A.D.ordinary.space} (hf : f ∈ ambientLevel L) :
    FitsLevel L (A.D.toNormOne f) :=
  ⟨fun y hy => hf.1 y.val hy, fun k hk y => hf.2 k hk y.val⟩

variable (ha : ∀ w : InfinitePlace F, Sum.inl w ∈ L.V)

include ha in
private theorem away_eq {x y : B} (he : finite F G x = finite F G y) :
    awayPart F G L.V x = awayPart F G L.V y := by
  apply Subtype.ext
  apply ext_atPlace F G
  intro i
  by_cases hi : i ∈ L.V
  · rw [(mem_awaySubgroup F G L.V).mp (awayPart F G L.V x).property i hi,
        (mem_awaySubgroup F G L.V).mp (awayPart F G L.V y).property i hi]
  · rw [atPlace_awayPart_of_notMem F G L.V hi, atPlace_awayPart_of_notMem F G L.V hi]
    cases i with
    | inl w => exact (hi (ha w)).elim
    | inr v =>
      change atFinitePlace F G v x = atFinitePlace F G v y
      rw [atFinitePlace_eq_finite, atFinitePlace_eq_finite, he]

include ha in
private theorem pair_right (y : B) (k : W) (a : M) :
    pair F G a (finite F G (y * k.val)) = pair F G a (finite F G y) * k.val := by
  have hi : infinite F G k.val = 1 := by
    rw [← ofFinite_away ha k, infinite_ofFinite]
  apply (split F G).injective
  simp [hi]

include ha in
/-- The finite support constraint and right invariance survive any archimedean
operator acting by the slice construction. -/
theorem action_mem_ambient {T : Op} (hT : A.D.PreservesArch T)
    {f : A.D.ordinary.space} (hf : f ∈ ambientLevel L) : hT.action f ∈ ambientLevel L := by
  constructor
  · intro y hy
    by_contra hn
    have hz : sl f.val (finite F G y) = 0 := by
      funext a
      by_contra he
      have hm := hf.1 (pair F G a (finite F G y)) he
      rw [away_eq L ha (finite_pair F G a (finite F G y))] at hm
      exact hn hm
    change T (sl f.val (finite F G y)) (infinite F G y) ≠ 0 at hy
    exact hy (by rw [hz, map_zero]; rfl)
  · intro k hk y
    have he : sl f.val (finite F G (y * k.val)) = sl f.val (finite F G y) := by
      funext a
      change f.val (pair F G a (finite F G (y * k.val))) = f.val (pair F G a (finite F G y))
      rw [pair_right L ha, hf.2 k hk]
    have hi : infinite F G k.val = 1 := by
      rw [← ofFinite_away ha k, infinite_ofFinite]
    change T (sl f.val (finite F G (y * k.val))) (infinite F G (y * k.val)) =
      T (sl f.val (finite F G y)) (infinite F G y)
    rw [he, map_mul, hi, mul_one]

/-- Restriction of the lifted archimedean operator to the ambient level. -/
def levelAction (ha : ∀ w : InfinitePlace F, Sum.inl w ∈ L.V) {T : Op}
    (hT : A.D.PreservesArch T) : Module.End ℂ (ambientLevel L) :=
  hT.action.restrict fun _ hf => action_mem_ambient L ha hT hf

theorem eventually_ambientLevel {U : OpenSubgroup Bf} (hu : IsCompact (U : Set Bf))
    (hs : ∀ V, ∀ x ∈ A.Z, ofPlaces F G V (atPlaces F G V x) ∈ A.Z) (f : A.D.ordinary.space) :
    ∀ᶠ V : Finset (Place F) in atTop, ∃ L : A.Level, L.V = V ∧ L.K = outsideLevel U L.V ∧
      (∀ w : InfinitePlace F, Sum.inl w ∈ L.V) ∧ f ∈ ambientLevel L := by
  classical
  obtain ⟨b, _, _, _, hr⟩ := f.property.2.2.2
  have hc : IsCompact (tsupport f.val) := (A.D.isTest f).2.1
  have h1 (R : OpenSubgroup Bf) : (1 : B) ∈ finite F G ⁻¹' (R : Set Bf) := by
    change finite F G 1 ∈ R
    rw [map_one]
    exact R.one_mem
  have hr' := eventually_away_mem (hu.image (ofFinite F G).continuous)
    (b.level.isOpen.preimage (finite F G).continuous) (h1 b.level)
  filter_upwards [eventually_unramified A hu,
    eventually_awayPart_mem hc (U.isOpen.preimage (finite F G).continuous) (h1 U), hr',
    eventually_ge_atTop (Finset.univ.image (Sum.inl : InfinitePlace F → Place F))]
    with V hz hV hV' hv
  have harch : ∀ w : InfinitePlace F, Sum.inl w ∈ V := fun w =>
    hv (Finset.mem_image_of_mem _ (Finset.mem_univ w))
  let L' : A.Level := ⟨V, outsideLevel U V, isCompact_outsideLevel hu harch,
    isOpen_outsideLevel U V, hz, hs V⟩
  refine ⟨L', rfl, rfl, harch, fun y hy => hV y (subset_tsupport _ hy), ?_⟩
  intro k hk y
  have he := hr (finite F G k.val)
    (hV' k.val ⟨finite F G k.val, hk, ofFinite_away harch k⟩ k.property) y
  change f.val (y * ofFinite F G (finite F G k.val)) = f.val y at he
  rw [ofFinite_away harch k] at he
  exact he

variable [LocallyOfFiniteType G.X.hom]

/-- The projected level test corresponding to an ambient test at that level. -/
def atLevel (hd : IsClosed (domain A.Z : Set B)) : ambientLevel L →ₗ[ℂ] L.space := by
  let q (f : ambientLevel L) := exists_adelic_of_fitsLevel L hd (fitsLevel_of_ambient L f.property)
  refine { toFun := fun f => (q f).choose, map_add' := ?_, map_smul' := ?_ }
  · intro f g
    apply L.adelic_injective
    apply Subtype.ext
    rw [map_add, ← (q (f + g)).choose_spec]
    change _ = (L.adelic (q f).choose).val + (L.adelic (q g).choose).val
    rw [← (q f).choose_spec, ← (q g).choose_spec]
    simp only [Submodule.coe_add, map_add]
  · intro c f
    apply L.adelic_injective
    apply Subtype.ext
    rw [map_smul, ← (q (c • f)).choose_spec]
    change _ = c • (L.adelic (q f).choose).val
    rw [← (q f).choose_spec]
    simp only [Submodule.coe_smul_of_tower, map_smul]

theorem adelic_atLevel (hd : IsClosed (domain A.Z : Set B)) (f : ambientLevel L) :
    (L.adelic (atLevel L hd f)).val = A.project (A.D.toNormOne f.val) :=
  (exists_adelic_of_fitsLevel L hd (fitsLevel_of_ambient L f.property)).choose_spec.symm

omit [LocallyOfFiniteType G.X.hom] in
theorem levelAction_pow_val (ha : ∀ w : InfinitePlace F, Sum.inl w ∈ L.V) {T : Op}
    (hT : A.D.PreservesArch T) (n : ℕ) (f : ambientLevel L) :
    ((levelAction L ha hT ^ n) f).val = (hT.action ^ n) f.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
    exact congrArg hT.action ih

/-- Once the set of places is large enough, the same outside level works for
every power of every archimedean operator preserving the test conditions. -/
theorem eventually_common_level {U : OpenSubgroup Bf} (hu : IsCompact (U : Set Bf))
    (hs : ∀ V, ∀ x ∈ A.Z, ofPlaces F G V (atPlaces F G V x) ∈ A.Z)
    (hd : IsClosed (domain A.Z : Set B)) (f : A.D.ordinary.space) :
    ∀ᶠ V : Finset (Place F) in atTop, ∃ L : A.Level, L.V = V ∧ L.K = outsideLevel U L.V ∧
      ∀ (T : Op) (hT : A.D.PreservesArch T) (n : ℕ), ∃ g : L.space,
        (L.adelic g).val = A.project (A.D.toNormOne ((hT.action ^ n) f)) := by
  filter_upwards [eventually_ambientLevel hu hs f] with V hv
  obtain ⟨L', hV, hK, ha, hf⟩ := hv
  refine ⟨L', hV, hK, fun _ hT n => ⟨atLevel L' hd ((levelAction L' ha hT ^ n) ⟨f, hf⟩), ?_⟩⟩
  rw [adelic_atLevel, levelAction_pow_val]

end Langlands.Stabilization.Ordinary.Spectral
