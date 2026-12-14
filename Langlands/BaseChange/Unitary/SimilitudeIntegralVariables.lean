import Langlands.BaseChange.Unitary.SimilitudeDefaultLevel
import Langlands.Shimura.Unitary.SimilitudeAffinePointTopology

/-! # Local levels detected by integral similitude coordinates -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Filter MvPolynomial
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.TraceFormula
open Langlands.Shimura Langlands.Shimura.AlgebraInvolution
open Langlands.Shimura.AlgebraInvolution.SchemeModel
open scoped CategoryTheory.MonObj NumberField

namespace Langlands.BaseChange.Unitary

variable {k : Type} [Field k] [NumberField k]
local notation "V" => Langlands.Global.FinitePlace k
local notation "K[" v "]" => FiniteCompletion k v

section General
variable {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom]
local notation "X[" v "]" => PlaceGroupPoints k G (Sum.inr v)

/-- The projections of a compact open finite level detect adelic families. -/
theorem isAdelicFamily_iff_similitudeDefaultLevel (x : ∀ i, PlaceGroupPoints k G i) :
    IsAdelicFamily k G x ↔ ∀ᶠ v : V in cofinite, x (.inr v) ∈ similitudeDefaultLevel (G := G) v := by
  constructor
  · intro hx
    have h := eventually_mem_similitudeProductLevel _ (isOpen_similitudeDefaultProduct (G := G))
      (isCompact_singleton (x := glue k G x hx))
    filter_upwards [h] with v hv
    simpa only [atPlace_glue] using hv _ rfl
  · intro hx
    let C := FiniteAdelicGroupPoints.compactOpenSubgroup k G
    let J : ∀ i : Place k, Subgroup (PlaceGroupPoints k G i) := fun i =>
      match i with
      | .inl _ => ⊥
      | .inr v => finiteLocalImage C.toSubgroup v
    have hi : IsUniformlyIntegral k G J :=
      isUniformlyIntegral_of_le_finiteLocalImage (C := C.toSubgroup)
        (FiniteAdelicGroupPoints.isCompact_compactOpenSubgroup k G) (fun _ => le_rfl)
    intro a
    filter_upwards [hx, hi a] with v hv ha using ha _ hv

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
private theorem eventually_subset_of_mem_imp (U W : ∀ v : V, Set X[v])
    (hu : ∀ᶠ v in cofinite, 1 ∈ U v)
    (h : ∀ x : ∀ i, PlaceGroupPoints k G i, (∀ᶠ v in cofinite, x (.inr v) ∈ U v) →
      ∀ᶠ v in cofinite, x (.inr v) ∈ W v) : ∀ᶠ v in cofinite, U v ⊆ W v := by
  classical
  have hex (v : V) : ∃ y : X[v], (U v ⊆ W v → y = 1) ∧
      (¬ U v ⊆ W v → y ∈ U v ∧ y ∉ W v) := by
    by_cases hv : U v ⊆ W v
    · exact ⟨1, fun _ => rfl, fun hn => absurd hv hn⟩
    · obtain ⟨y, hy⟩ := Set.not_subset.mp hv
      exact ⟨y, fun hh => absurd hh hv, fun _ => hy⟩
  choose y hy hy' using hex
  let x : ∀ i, PlaceGroupPoints k G i := fun i => match i with
    | .inl _ => 1
    | .inr v => y v
  have hx : ∀ᶠ v : V in cofinite, x (.inr v) ∈ U v := by
    filter_upwards [hu] with v hv
    change y v ∈ U v
    by_cases hw : U v ⊆ W v
    · rwa [hy v hw]
    · exact (hy' v hw).1
  filter_upwards [h x hx] with v hv
  exact of_not_not fun hn => (hy' v hn).2 hv

/-- Any family of conditions characterizing adelic points by eventual membership
coincides with the default levels outside a finite set. -/
theorem eventually_eq_similitudeDefaultLevel (U : ∀ v : V, Set X[v])
    (h : ∀ x : ∀ i, PlaceGroupPoints k G i, IsAdelicFamily k G x ↔
      ∀ᶠ v in cofinite, x (.inr v) ∈ U v) :
    ∀ᶠ v in cofinite, (similitudeDefaultLevel (G := G) v : Set X[v]) = U v := by
  let J := fun v => (similitudeDefaultLevel (G := G) v : Set X[v])
  have he (x : ∀ i, PlaceGroupPoints k G i) :
      (∀ᶠ v in cofinite, x (.inr v) ∈ J v) ↔ ∀ᶠ v in cofinite, x (.inr v) ∈ U v :=
    (isAdelicFamily_iff_similitudeDefaultLevel x).symm.trans (h x)
  have hj : ∀ᶠ v in cofinite, 1 ∈ J v := Eventually.of_forall fun v =>
    (similitudeDefaultLevel (G := G) v).one_mem
  filter_upwards [eventually_subset_of_mem_imp J U hj (fun x => (he x).mp),
    eventually_subset_of_mem_imp U J ((he (fun _ => 1)).mp hj) (fun x => (he x).mpr)]
    with v hv hv' using Set.Subset.antisymm hv hv'

end General

theorem eventually_integral_aeval {κ : Type} (p : MvPolynomial κ k)
    (z : ∀ v : V, κ → K[v]) (hz : ∀ i, ∀ᶠ v in cofinite, z v i ∈ v.adicCompletionIntegers k) :
    ∀ᶠ v in cofinite, aeval (z v) p ∈ v.adicCompletionIntegers k := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C]
    exact IsDedekindDomain.FiniteAdeleRing.cofinite_mem_adicCompletionIntegers
      (algebraMap k (IsDedekindDomain.FiniteAdeleRing (𝓞 k) k) a)
  | add p q hp hq =>
    filter_upwards [hp, hq] with v hv hw
    rw [map_add]
    exact add_mem hv hw
  | mul_X p i hp =>
    filter_upwards [hp, hz i] with v hv hw
    rw [_root_.map_mul, aeval_X]
    exact mul_mem hv hw

variable {B κ : Type} [Ring B] [Algebra k B] [Fintype κ]
  (b : Module.Basis κ k B) (σ : AlgebraInvolution k B)
local notation "G₀" => groupScheme b σ
local notation "X₀[" v "]" => PlaceGroupPoints k G₀ (Sum.inr v)

/-- Integrality of the unit and inverse in the given basis and of the multiplier
and its inverse. -/
def similitudeIntegralVariables (v : V) : Set X₀[v] :=
  {x | ∀ i, σ.similitudeValues b (affinePointsEquiv b σ (CommAlgCat.of k K[v]) x) i ∈
    v.adicCompletionIntegers k}

theorem isAdelicFamily_iff_similitudeIntegralVariables (x : ∀ i, PlaceGroupPoints k G₀ i) :
    IsAdelicFamily k G₀ x ↔ ∀ᶠ v in cofinite, x (.inr v) ∈ similitudeIntegralVariables b σ v := by
  let z (v : V) := σ.similitudeValues b (affinePointsEquiv b σ (CommAlgCat.of k K[v]) (x (.inr v)))
  constructor
  · intro hx
    apply eventually_all.mpr
    intro i
    filter_upwards [hx (variableFunction b σ i)] with v hv
    exact (affinePointEvaluation_variableFunction b σ K[v] _ i) ▸ hv
  · intro hx a
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective
      ((Scheme.ΓSpecIso (CommRingCat.of (σ.similitudeCoordinateRing b))).hom a)
    filter_upwards [eventually_integral_aeval p z (fun i => hx.mono fun _ h => h i)] with v hv
    let e := affinePointsEquiv b σ (CommAlgCat.of k K[v])
    have he : (G₀).affinePointEvaluation (CommAlgCat.of k K[v]) (x (.inr v)) a = aeval (z v) p := by
      refine (congrArg (fun y => (G₀).affinePointEvaluation (CommAlgCat.of k K[v]) y a)
        (e.symm_apply_apply (x (.inr v))).symm).trans ?_
      refine (affinePointEvaluation_symm b σ K[v] _ a).trans ?_
      rw [← hp]
      exact similitudeHom_quotient b σ (S := K[v]) _ p
    exact he.symm ▸ hv

theorem eventually_similitudeIntegralVariables [LocallyOfFiniteType (G₀).X.hom] :
    ∀ᶠ v : V in cofinite, (similitudeDefaultLevel (G := G₀) v : Set X₀[v]) =
      similitudeIntegralVariables b σ v :=
  eventually_eq_similitudeDefaultLevel _ (isAdelicFamily_iff_similitudeIntegralVariables b σ)

end Langlands.BaseChange.Unitary
