import Langlands.Stabilization.Global.HeckeBiInvariant
import Langlands.Stabilization.Global.HeckeTestChart
import Langlands.Global.AdelicGroupProductNaturality

/-! # Common compact types for the constituents visible at a Hecke bound -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 1800000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.TraceFormula
open Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Global.HeckeShellTypes
open Spectral
universe v w

section Orbit

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] {J : Type}

/-- A cyclic model of a family of translates, retaining every linear relation
between translates. -/
structure Model (u : K → J → ℂ) where
  T : CompactTypeData K
  vector : K → Fin T.dimension → ℂ
  orbit : ∀ k l, T.representation k (vector l) = vector (k * l)
  generates : Submodule.span ℂ (Set.range vector) = ⊤
  relation : LinearMap.ker (Finsupp.linearCombination ℂ vector) ≤
    LinearMap.ker (Finsupp.linearCombination ℂ u)

theorem model (u : K → J → ℂ) (hc : Continuous u)
    (hd : FiniteDimensional ℂ (Submodule.span ℂ (Set.range u)))
    (ht : ∀ k j, ∃ i, ∀ l, u (k * l) j = u l i) : Nonempty (Model u) := by
  choose shift hshift using ht
  let E := Submodule.span ℂ (Set.range u)
  let _ : FiniteDimensional ℂ E := hd
  let n := Module.finrank ℂ E
  let e : E ≃ₗ[ℂ] (Fin n → ℂ) := (Module.finBasis ℂ E).equivFun
  let a (k : K) : E := ⟨u k, Submodule.subset_span (Set.mem_range_self k)⟩
  let g (k : K) := e (a k)
  let back := E.subtype.comp e.symm.toLinearMap
  have hg (k : K) : back (g k) = u k := by
    change (e.symm (e (a k))).val = u k
    rw [LinearEquiv.symm_apply_apply]
  have hcomp : back.comp (Finsupp.linearCombination ℂ g) = Finsupp.linearCombination ℂ u := by
    ext k
    simp [hg]
  have inj : Function.Injective back := E.subtype_injective.comp e.symm.injective
  have top : Submodule.span ℂ (Set.range g) = ⊤ := by
    rw [← Finsupp.range_linearCombination, LinearMap.range_eq_top]
    intro y
    have hy : back y ∈ LinearMap.range (Finsupp.linearCombination ℂ u) := by
      rw [Finsupp.range_linearCombination]
      exact (e.symm y).property
    rw [← hcomp] at hy
    obtain ⟨z, hz⟩ := hy
    exact ⟨z, inj hz⟩
  let op (k : K) : (J → ℂ) →ₗ[ℂ] (J → ℂ) :=
    { toFun := fun f j => f (shift k j)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hu (k l : K) : op k (u l) = u (k * l) := funext fun j => (hshift k j l).symm
  have stable (k : K) : E ≤ E.comap (op k) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l, rfl⟩
    change op k (u l) ∈ E
    rw [hu]
    exact Submodule.subset_span (Set.mem_range_self _)
  let act (k : K) := e.toLinearMap.comp (((op k).restrict (stable k)).comp e.symm.toLinearMap)
  have ha (k l : K) : act k (g l) = g (k * l) := by
    change e ((op k).restrict (stable k) (e.symm (e (a l)))) = e (a (k * l))
    rw [LinearEquiv.symm_apply_apply]
    exact congrArg e (Subtype.ext (hu k l))
  let ρ : Representation ℂ K (Fin n → ℂ) :=
    { toFun := act
      map_one' := LinearMap.ext_on_range top fun l => by rw [ha, one_mul]; rfl
      map_mul' := fun k h => LinearMap.ext_on_range top fun l => by
        change act (k * h) (g l) = act k (act h (g l))
        rw [ha, ha, ha, mul_assoc] }
  have cg : Continuous g :=
    e.toLinearMap.continuous_of_finiteDimensional.comp (hc.subtype_mk fun k => (a k).property)
  have ca (y : Fin n → ℂ) : Continuous (fun k => ρ k y) := by
    have hy : y ∈ Submodule.span ℂ (Set.range g) := by rw [top]; trivial
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      exact (cg.comp (continuous_id.mul continuous_const)).congr fun k => (ha k l).symm
    | zero => simp only [map_zero]; exact continuous_const
    | add x y _ _ hx hy => simp only [map_add]; exact hx.add hy
    | smul a x _ hx => simp only [map_smul]; exact hx.const_smul a
  refine ⟨⟨⟨n, ρ, ca⟩, g, ha, top, ?_⟩⟩
  intro z hz
  rw [LinearMap.mem_ker, ← hcomp, LinearMap.comp_apply, LinearMap.mem_ker.mp hz, map_zero]

omit [IsTopologicalGroup K] in
theorem Model.intertwiner {u : K → J → ℂ} (M : Model u)
    {H : Type v} [AddCommGroup H] [Module ℂ H] (ρ : Representation ℂ K H)
    (x : H) (hx : x ≠ 0) (hr : LinearMap.ker (Finsupp.linearCombination ℂ u) ≤
      LinearMap.ker (Finsupp.linearCombination ℂ fun k => ρ k x)) :
    ∃ f : M.T.representation.IntertwiningMap ρ, f ≠ 0 := by
  let a := Finsupp.linearCombination ℂ M.vector
  have hs : Function.Surjective a := by
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, M.generates]
  let b := Finsupp.linearCombination ℂ fun k => ρ k x
  let L := a.liftOfSurjective hs ⟨b, M.relation.trans hr⟩
  have hl (k : K) : L (M.vector k) = ρ k x := by
    have h : L (a (Finsupp.single k 1)) = b (Finsupp.single k 1) :=
      LinearMap.equivOfSurjective_apply hs _
    simpa [a, b] using h
  have hi (k : K) : L.comp (M.T.representation k) = (ρ k).comp L := by
    apply LinearMap.ext_on_range M.generates
    intro l
    rw [LinearMap.comp_apply, LinearMap.comp_apply, M.orbit, hl, hl, map_mul]
    rfl
  refine ⟨⟨L, hi⟩, fun he => hx ?_⟩
  have h : L (M.vector 1) = 0 := congrArg
    (fun f : M.T.representation.IntertwiningMap ρ => f (M.vector 1)) he
  simpa only [hl, map_one, Module.End.one_apply] using h

end Orbit

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {D : AdelicTwist F G}

local notation "A" => AdelicGroupPoints F G

def translates (B : Set D.Test) (k : D.K) (p : B × A) : ℂ :=
  p.1.val.val ((D.infiniteCompact k)⁻¹ * p.2)

theorem common_model (B : Set D.Test) (E : Submodule ℂ (D.K → ℂ)) [FiniteDimensional ℂ E]
    (hb : ∀ f ∈ B, ∀ x, (fun k => f.val ((D.infiniteCompact k)⁻¹ * x)) ∈ E) :
    Nonempty (Model (translates B)) := by
  apply model
  · apply continuous_pi
    intro p
    exact p.1.val.property.1.1.1.comp
      (((ofInfinite F G).continuous.comp continuous_subtype_val).inv.mul continuous_const)
  · rw [HeckeStage.finite_rows_iff_columns]
    have le : Submodule.span ℂ (Set.range fun p k => translates B k p) ≤ E := by
      apply Submodule.span_le.mpr
      rintro _ ⟨p, rfl⟩
      exact hb _ p.1.property p.2
    exact FiniteDimensional.of_injective (Submodule.inclusion le) (Submodule.inclusion_injective _)
  · intro k p
    exact ⟨(p.1, (D.infiniteCompact k)⁻¹ * p.2), fun l => by
      simp only [translates, map_mul, mul_inv_rev, mul_assoc]⟩

variable (π : AdelicOmegaRep.{0,v} D)

theorem translated_entry (f : D.Test) (x : π.V) (l : π.V →L[ℂ] ℂ) (k : A) :
    l (π.rho k (π.integrated f x)) =
      ∫ y : A, f.val (k⁻¹ * y) * l (π.rho y x) ∂Measure.haar := by
  change (l.comp (π.rho k)) ((π.integrals f).choose x) = _
  rw [(π.integrals f).choose_spec.2, ← integral_mul_left_eq_self
    (fun y => f.val (k⁻¹ * y) * l (π.rho y x)) k]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => by
    simp only [inv_mul_cancel_left, map_mul]; rfl)

theorem relation_integrated {B : Set D.Test} (f : B) (x : π.V) :
    LinearMap.ker (Finsupp.linearCombination ℂ (translates B)) ≤
      LinearMap.ker (Finsupp.linearCombination ℂ fun k =>
        π.rho (D.infiniteCompact k) (π.integrated f.val x)) := by
  intro z hz
  rw [LinearMap.mem_ker, Finsupp.linearCombination_apply, Finsupp.sum] at hz ⊢
  apply (SeparatingDual.eq_zero_iff_forall_dual_eq_zero (R := ℂ) _).mpr
  intro l
  let w (k : D.K) (y : A) := z k * (translates B k (f, y) * l (π.rho y x))
  have hw (k : D.K) : Integrable (w k) Measure.haar := by
    apply Integrable.const_mul
    apply Continuous.integrable_of_hasCompactSupport
    · exact (f.val.property.1.1.1.comp (continuous_const.mul continuous_id)).mul
        (l.continuous.comp (π.continuous_action.comp (continuous_id.prodMk continuous_const)))
    · exact (f.val.property.1.2.1.comp_homeomorph
        (Homeomorph.mulLeft (D.infiniteCompact k)⁻¹)).mul_right
  have hzero (y : A) : ∑ k ∈ z.support, w k y = 0 := by
    have hz' := congrFun hz (f, y)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hz'
    simp only [w, ← mul_assoc, ← Finset.sum_mul, hz', zero_mul]
  rw [map_sum]
  calc
    _ = ∑ k ∈ z.support, ∫ y : A, w k y ∂Measure.haar := by
      apply Finset.sum_congr rfl
      intro k _
      rw [map_smul, translated_entry]
      simp only [w, translates, smul_eq_mul, integral_const_mul]
    _ = 0 := by
      rw [← integral_finsetSum _ (fun k _ => hw k)]
      simp only [hzero, integral_zero]

theorem detects {B : Set D.Test} (M : Model (translates B))
    (f : B) (hne : π.character f.val ≠ 0) : π.HasInfiniteType M.T := by
  have ne : ∃ x, π.integrated f.val x ≠ 0 := by
    by_contra! h
    have hz : π.twistedOperator f.val = 0 := by
      apply Subtype.ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      exact h (π.twist x.val)
    exact hne (by rw [AdelicOmegaRep.character, hz, map_zero])
  obtain ⟨x, hx⟩ := ne
  exact M.intertwiner (π.ordinary.comp D.infiniteCompact) _ hx (relation_integrated π f x)

omit [LocallyOfFiniteType G.X.hom] in
theorem displayed_closed (V : Finset (FinitePlace F)) :
    IsClosed (displayedFinite F G V : Set A) := by
  simp only [displayedFinite, Subgroup.coe_inf, Subgroup.coe_iInf]
  refine IsClosed.inter ?_ (isClosed_iInter fun p => isClosed_iInter fun _ => ?_)
  · exact isClosed_eq (infinite F G).continuous continuous_const
  · exact isClosed_eq (atPlace F G (.inr p)).continuous continuous_const

variable {X : HeckeStage F} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
  {T : AdelicTwist F X.G} {K : AdelicLevels F X.G}
  (C : X.TestChart T K) (b : X.D.Bound)

include C in
theorem finite_level (V : Finset (FinitePlace F)) :
    ∃ J : OpenSubgroup (displayedFinite F X.G V), IsCompact (J : Set (displayedFinite F X.G V)) ∧
      ∀ f : T.Test, X.D.HasBound b f.val → ∀ k ∈ J, ∀ x : AdelicGroupPoints F X.G,
        f.val (k.val * x) = f.val x ∧ f.val (x * k.val) = f.val x := by
  let L := displayedFinite F X.G V
  let θ := AdelicGroupAutomorphism.adelicAut F T.theta
  let J : OpenSubgroup L :=
    OpenSubgroup.comap ((finite F X.G).toMonoidHom.comp L.subtype)
      ((finite F X.G).continuous.comp continuous_subtype_val) b.level ⊓
    OpenSubgroup.comap ((finite F X.G).toMonoidHom.comp (θ.symm.toMonoidHom.comp L.subtype))
      ((finite F X.G).continuous.comp (θ.symm.continuous.comp continuous_subtype_val)) b.level
  have hfin (k : L) : ofFinite F X.G (finite F X.G k.val) = k.val := by
    have hk : infinite F X.G k.val = 1 := k.property.1
    rw [ofFinite_eq_pair, ← hk, pair_projections]
  refine ⟨J, ?_, ?_⟩
  · apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    apply (X.D.compact_finite.image (ofFinite F X.G).continuous).of_isClosed_subset
    · exact (displayed_closed V).isClosedEmbedding_subtypeVal.isClosedMap _ J.isClosed
    · rintro _ ⟨k, hk, rfl⟩
      exact ⟨_, b.le hk.1, hfin k⟩
  · intro f hf k hk x
    have ht : infinite F X.G (θ.symm k.val) = 1 := by
      have he : infinite F X.G k.val = 1 := k.property.1
      rw [AdelicGroupAutomorphism.adelicAut_symm_apply, infinite_map', he, map_one]
    have hr : X.D.θ (ofFinite F X.G (finite F X.G (θ.symm k.val))) = k.val := by
      rw [C.theta, ofFinite_eq_pair, ← ht, pair_projections]
      exact θ.apply_symm_apply k.val
    exact ⟨by simpa only [hfin k] using hf.2.2.1 (finite F X.G k.val) hk.1 x,
      by simpa only [hr] using hf.2.2.2 (finite F X.G (θ.symm k.val)) hk.2 x⟩

include C in
theorem infinite_type :
    ∃ U : CompactTypeData T.K, ∀ (π : AdelicOmegaRep.{0,v} T) (f : T.Test),
      X.D.HasBound b f.val → π.character f ≠ 0 → π.HasInfiniteType U := by
  let j (k : T.K) : X.D.K := ⟨k.val, by rw [← C.compact]; exact k.property⟩
  let L : (X.D.K → ℂ) →ₗ[ℂ] (T.K → ℂ) :=
    { toFun := fun h k => h (j k)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let _ := b.finite
  let B := {f : T.Test | X.D.HasBound b f.val}
  obtain ⟨M⟩ := common_model B (b.coeff.map L) (fun f hf x => ⟨_, hf.1 x, rfl⟩)
  exact ⟨M.T, fun π f hf h => detects π M ⟨f, hf⟩ h⟩

variable {ram : Finset (FinitePlace F)} {I : Type w}
  (S : AdelicSpectrum.{v,w} T K ram I) (d : I → ℂ)

omit [IsAffineHom X.G.X.hom] in
theorem nonzero_part (V : Finset (FinitePlace F))
    (ν : CanonicalInfinitesimalCharacter F X.G T.smooth) (c : K.Character V) (f : T.Test)
    (h : S.trace (S.part d V ν c) f ≠ 0) :
    ∃ i, S.part d V ν c i ≠ 0 ∧ (S.rep i).character f ≠ 0 := by
  by_contra! hn
  apply h
  rw [HeckeBiInvariant.trace_part]
  trans ∑' _ : I, (0 : ℂ)
  · apply tsum_congr
    intro i
    by_cases hi : S.part d V ν c i = 0
    · rw [hi, zero_mul]
    · rw [hn i hi, mul_zero]
  · exact tsum_zero

end Langlands.Stabilization.Global.HeckeShellTypes

namespace Langlands.Stabilization.Global
open Spectral HeckeRegroup
universe v w

/-- One finite set of pairs works for all tests at a given Hecke bound
and all infinitesimal characters up to a given imaginary size. -/
def HeckeShellTypesStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {X : HeckeStage F} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {T : AdelicTwist F X.G} {K : AdelicLevels F X.G}
    {ram : Finset (FinitePlace F)} {I : Type w},
    X.TestChart T K → ∀ (S : AdelicSpectrum.{v,w} T K ram I)
    (N : AdelicSpectralNorms T) (d : I → ℂ), S.IsSemiFinite N d →
    ∀ V, ram ⊆ V → ∀ (b : X.D.Bound) (R : ℝ),
      ∃ s : Finset (CanonicalInfinitesimalCharacter F X.G T.smooth × K.Character V),
        ∀ f : T.Test, X.D.HasBound b f.val → ∀ ν c, N.imaginarySize ν ≤ R →
          S.trace (S.part d V ν c) f ≠ 0 → (ν, c) ∈ s

theorem HeckeShellTypes.finite_shell (hs : HeckeShellTypesStatement.{v,w})
    {F : Type} [Field F] [NumberField F]
    {X : HeckeStage F} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {T : AdelicTwist F X.G} {K : AdelicLevels F X.G}
    {ram : Finset (FinitePlace F)} {I : Type w}
    (C : X.TestChart T K) (S : AdelicSpectrum.{v,w} T K ram I)
    (N : AdelicSpectralNorms T) (d : I → ℂ) (hd : S.IsSemiFinite N d)
    (V : Finset (FinitePlace F)) (hV : ram ⊆ V) (b : X.D.Bound) (t : ℝ) :
    ∃ s : Finset (Shell N t × K.Character V), ∀ f : T.Test, X.D.HasBound b f.val →
      Function.support (fun a : Shell N t × K.Character V =>
        S.trace (S.part d V a.1.val a.2) f) ⊆ ↑s := by
  obtain ⟨s, h⟩ := hs C S N d hd V hV b t
  let p := fun a : Shell N t × K.Character V => (a.1.val, a.2)
  have hp : Function.Injective p := fun _ _ e =>
    Prod.ext (Subtype.ext (Prod.mk.inj e).1) (Prod.mk.inj e).2
  have hf := s.finite_toSet.preimage hp.injOn
  refine ⟨hf.toFinset, fun f hfb a ha => hf.mem_toFinset.mpr ?_⟩
  exact h f hfb _ _ a.1.property.le ha

end Langlands.Stabilization.Global
