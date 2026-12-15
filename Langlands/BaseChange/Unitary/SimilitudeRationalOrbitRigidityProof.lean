import Langlands.BaseChange.Unitary.SimilitudeRationalOrbitRigidity
import Langlands.BaseChange.Unitary.SimilitudeRationalOrbitClosedProof
import Langlands.BaseChange.Unitary.SimilitudeUnitStableSumProof
import Langlands.TraceFormula.AdelicTwistedOrbitLocalGlobalProof
import Langlands.TraceFormula.CompactTwistedTraceGeometry
import Langlands.TraceFormula.RestrictedTensor.Tail

/-! # Finiteness of single-place exceptions for rational orbits -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

open AlgebraicGeometry CategoryTheory Filter
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.TraceFormula Langlands.TraceFormula.AdelicGroupAutomorphism
open Langlands.QuotientIntegration
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

variable {k : Type} [Field k] [NumberField k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "A" => AdelicGroupPoints k G
local notation "N" => normOneSubgroup k G
local notation "π" => atPlace k G
local notation "σ[" τ ", " v "]" => G.affinePointsTarget (τ : Aut G).asIso.hom (placeCompletion k v)

/-- A compact subset of the full group meets only finitely many adelic
orbits of rational elements. -/
theorem finite_rational_orbit_cover
    (i : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G) (d : SimilitudeTraceNormalization k G i)
    (τ : Aut G) (hτ : ∀ a, adelicAut k τ (positivePointMap k G _ i a) = positivePointMap k G _ i a)
    {B : Set A} (hB : IsCompact B) :
    ∃ (m : ℕ) (b : Fin m → A), ∀ r : RationalGroupPoints k G,
      (∃ x ∈ B, x ∈ TwistedOrbit (adelicAut k τ) (rational k G r)) →
        ∃ j, rational k G r ∈ TwistedOrbit (adelicAut k τ) (b j) := by
  classical
  let T := Gm (Spec (CommRingCat.of k))
  let Γ := rationalNormOneSubgroup k G
  let := d.finiteIndex
  let : CompactSpace (PositiveRationalQuotient k G T i) := d.compact
  let e := splitTorus.gmIso (Spec (CommRingCat.of k))
  let : CompactSpace (LeftQuotient Γ) :=
    (positiveQuotientHomeomorph k G T i d.injective PUnit e d.central).symm.compactSpace
  let : DiscreteTopology Γ := SetLike.isDiscrete_iff_discreteTopology.mp
    (isDiscrete_rationalNormOneSubgroup k G)
  let C : Set N := Subtype.val ⁻¹' B
  have hC : IsCompact C := (isClosed_normOneSubgroup k G).isClosedEmbedding_subtypeVal.isCompact_preimage hB
  let f := C.indicator (fun _ => (1 : ℂ))
  have hf : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact hC
    (by intro x hx; by_contra hn; exact hx (Set.indicator_of_notMem hn _))
  obtain ⟨R⟩ := nonempty_contributingTwistedClasses Γ (normOneAut k τ).toMonoidHom
    (normOneAut k τ).continuous (fun q hq => (normOneAut_mem_rationalNormOneSubgroup_iff k τ q).mpr hq) f hf
  refine ⟨R.count, fun j => (R.representative j).val.val, ?_⟩
  rintro r ⟨_, hx, x, rfl⟩
  obtain ⟨⟨a, y⟩, rfl⟩ := (normOneDecomposition k G T i d.injective PUnit e).surjective x
  let q : Γ := ⟨rationalNormOne k G r, r, rfl⟩
  have hy : twistedConj (normOneAut k τ).toMonoidHom y q.val ∈ C := by
    change (y.val)⁻¹ * rational k G r * adelicAut k τ y.val ∈ B
    change twistedConj (adelicAut k τ) (positivePointMap k G T i a * y.val) (rational k G r) ∈ B at hx
    have hc := positivePointMap_commute k G T i d.central a (rational k G r)
    rw [twistedConj_apply, mul_inv_rev, map_mul, hτ, mul_assoc _ _ (rational k G r), hc.inv_left.eq] at hx
    simpa only [T, mul_assoc, inv_mul_cancel_left] using hx
  obtain ⟨j, c, _, hc⟩ := R.covers q ⟨y, by unfold f; rw [Set.indicator_of_mem hy]; exact one_ne_zero⟩
  exact ⟨j, c.val, congrArg Subtype.val hc⟩

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
private theorem eventually_agree (τ : Aut G) (x b : A) (w : Place k) :
    ∀ᶠ v : Langlands.Global.FinitePlace k in cofinite,
      (∀ u : Place k, u ≠ w → u ≠ .inr v → IsTwistedConjugate ⊤ (σ[τ, u]) (π u b) (π u x)) →
        IsTwistedConjugate ⊤ (σ[τ, .inr v]) (π (.inr v) b) (π (.inr v) x) := by
  by_cases h : ∀ u, u ≠ w → IsTwistedConjugate ⊤ (σ[τ, u]) (π u b) (π u x)
  · have hn : ∀ᶠ v : Langlands.Global.FinitePlace k in cofinite, (Sum.inr v : Place k) ≠ w := by
      cases w with
      | inl w => simp
      | inr w => simp
    filter_upwards [hn] with v hv using fun _ => h _ hv
  push Not at h
  obtain ⟨u, hw, hu⟩ := h
  have hn : ∀ᶠ v : Langlands.Global.FinitePlace k in cofinite, u ≠ .inr v := by
    cases u with
    | inl u => simp
    | inr u => simp
  filter_upwards [hn] with v hv using fun he => (hu (he u hw hv)).elim

/-- The two local representatives can be installed in a fixed compact set.
A finite rational orbit cover then bounds the set of possible exceptions. -/
theorem similitudeRationalOrbitRigidity : SimilitudeRationalOrbitRigidity := by
  classical
  intro k _ _ G _ _ S U i d τ hτ x w K hK
  let J := {a : FiniteAdelicGroupPoints k G | ∀ v, finiteTensorProjection k G v a ∈ U.level v}
  let patch := fun p : PlaceGroupPoints k G w × FiniteAdelicGroupPoints k G =>
    ofPlace k G w (p.1 * (atPlace k G w x)⁻¹) * pair k G 1 p.2 * x
  have hB : IsCompact (patch '' (K ×ˢ J)) := (hK.prod U.compactProduct).image
    ((((continuous_ofPlace k G w).comp (continuous_fst.mul continuous_const)).mul
      ((continuous_pair k G).comp (continuous_const.prodMk continuous_snd))).mul continuous_const)
  obtain ⟨m, b, hb⟩ := finite_rational_orbit_cover i d τ hτ hB
  have hn : ∀ᶠ v : Langlands.Global.FinitePlace k in cofinite, (Sum.inr v : Place k) ≠ w := by
    cases w <;> simp
  filter_upwards [hn, (similitudeUnitStableSum k G U).1 x,
    eventually_all.mpr (fun j => eventually_agree τ x (b j) w)] with v hv hvx hall
  rintro r ⟨a, ha, hra⟩ ⟨z, hz, hrz⟩ hr
  let Z := ofPlace k G (.inr v) (z * (atPlace k G (.inr v) x)⁻¹)
  have hoff (u : Place k) (hu : u ≠ .inr v) : atPlace k G u Z = 1 :=
    atPlace_ofPlace_of_ne k G (.inr v) u hu _
  have hinf : infinite k G Z = 1 :=
    (RestrictedTensor.infinite_eq_one_iff _).mpr fun t => hoff (.inl t) (by simp)
  have hfin : finite k G Z ∈ J := by
    intro t
    rw [finiteTensorProjection_finite]
    by_cases ht : t = v
    · subst t
      unfold Z
      rw [atPlace_ofPlace_same]
      exact (U.level v).mul_mem hz ((U.level v).inv_mem hvx)
    · rw [hoff _ (by simpa using ht)]
      exact (U.level t).one_mem
  have hc := (similitudeRationalOrbitClosed k G i d τ hτ r).1
  have hloc := (adelicTwistedOrbitLocalGlobal k G τ (rational k G r) (rational k G r) ∅ hc
    (fun _ _ => IsTwistedConjugate.refl _ _ _)).1
  have hmem : patch (a, finite k G Z) ∈ TwistedOrbit (adelicAut k τ) (rational k G r) := by
    apply (hloc _).mpr
    intro u
    dsimp only [patch]
    rw [← hinf, pair_projections, map_mul, map_mul]
    by_cases hw : u = w
    · subst u
      rw [atPlace_ofPlace_same, hoff _ (Ne.symm hv), mul_one, inv_mul_cancel_right]
      exact hra
    rw [atPlace_ofPlace_of_ne k G w u hw, one_mul]
    by_cases hu : u = .inr v
    · subst u
      unfold Z
      rw [atPlace_ofPlace_same, inv_mul_cancel_right]
      exact hrz
    rw [hoff u hu, one_mul]
    exact hr _ hw hu
  obtain ⟨j, c, hc'⟩ := hb r ⟨_, ⟨(a, finite k G Z), ⟨ha, hfin⟩, rfl⟩, hmem⟩
  have hj (u : Place k) : IsTwistedConjugate ⊤ (G.affinePointsTarget τ.asIso.hom (placeCompletion k u)) (atPlace k G u (b j)) (atPlace k G u (rational k G r)) :=
    ⟨atPlace k G u c, trivial, (atPlace_adelicTwistedConj k G τ u c _).symm.trans (congrArg (atPlace k G u) hc')⟩
  exact (hj _).symm.trans (hall j fun u hw hu => (hj u).trans (hr u hw hu))

end Langlands.BaseChange.Unitary
