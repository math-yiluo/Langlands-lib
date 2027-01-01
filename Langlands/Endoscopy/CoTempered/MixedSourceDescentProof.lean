import Langlands.Endoscopy.CoTempered.MixedSourceDescent
import Langlands.Endoscopy.Classification.LocalPrincipalDescentProof
import Langlands.Endoscopy.Classification.LocalPrincipalIncidenceCover
import Langlands.Endoscopy.Classification.LocalPrincipalShiftsProof
import Langlands.Endoscopy.Classification.LocalPrincipalTransportValue
import Langlands.Endoscopy.Classification.PrincipalRowForms
import Langlands.Endoscopy.SimultaneousTransfer.OrbitRestriction
import Langlands.BaseChange.OpenSubgroupCliffordCharacter

/-! # The contribution of one incident chamber -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Classification.PrincipalCuts SimultaneousTransfer BaseChange
open HarmonicAnalysis MeasureTheory Hecke
open scoped Classical
universe u v g r b d
namespace MixedSourceDescent
variable {G : LocalGroup.{g}} {H : LocalGroup.{r}} {M : LocalGroup.{b}} {N : LocalGroup.{d}}
  {θ : MulAut G.X} {τ : MulAut M.X}

attribute [local instance high] TwistedSpace.quotientMeasurableSpace

private theorem form_apply {G : LocalGroup.{g}} {θ : MulAut G.X} (x : Orbit G θ)
    (f : SchwartzBruhat G.X) : Orbit.form x f = x.value f := rfl

private theorem value_miss {x : Orbit G θ} {f : SchwartzBruhat G.X}
    (h : ¬ x.Meets f) : x.value f = 0 := by
  let _ := x.second
  have hz : weightedOrbit (TwistedSpace.ofAut θ) x.point le_rfl 1 f = 0 := by
    funext q
    obtain ⟨t,rfl⟩ := Quotient.exists_rep q
    have ht : (TwistedSpace.ofAut θ).centralizer x.point ≤ (1 : G.X →* ℂˣ).ker :=
      fun _ _ => rfl
    rw [weightedOrbit, dite_eq_left ht]
    exact (one_mul _).trans (not_ne_iff.mp (fun he => h ⟨t, he⟩))
  simp only [Orbit.value, orbital, hz, Pi.zero_apply, integral_zero, mul_zero]

private theorem coset_ne_zero [NonarchimedeanGroup M.X]
    (V : OpenSubgroup M.X) (hc : IsCompact (V : Set M.X)) (h m : M.X) :
    Jacquet.DeepLevel.coset M.haar V hc h m ≠ 0 ↔ m * h⁻¹ ∈ V := by
  change haarScale h * HeckeAlgebra.normalizedIndicator M.haar V hc (m * h⁻¹) ≠ 0 ↔ _
  have hh := left_ne_zero_of_mul_eq_one (haarScale_mul_inverse h)
  have hv := HeckeAlgebra.compactOpen_complex_mass_ne_zero M.haar V hc
  by_cases hm : m * h⁻¹ ∈ V <;> simp [HeckeAlgebra.normalizedIndicator_apply, hm, hh, hv]

namespace Expansion
variable [NonarchimedeanGroup G.X] [NonarchimedeanGroup M.X]
  {P : Descent G θ M τ} {z : Subgroup.center M.X} {C : Set M.X}
  {φ : SchwartzBruhat M.X} {f : SchwartzBruhat G.X} (A : Expansion P z C φ f)

include A in
private theorem fixed {a : M.X} (ha : a ∈ P.level A.K) (m : M.X) : φ (a * m) = φ m := by
  obtain ⟨S,c,_,eq,_⟩ := A.pieces
  simp only [eq, Submodule.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun h _ => ?_
  let V := P.level A.K
  change c h * (haarScale h * HeckeAlgebra.normalizedIndicator M.haar V A.compactLevi (a * m * h⁻¹)) =
    c h * (haarScale h * HeckeAlgebra.normalizedIndicator M.haar V A.compactLevi (m * h⁻¹))
  rw [mul_assoc a]
  exact congrArg (fun q => c h * (haarScale h * q))
    ((HeckeAlgebra.normalizedIndicator_mem_biInvariant M.haar V A.compactLevi).1 ⟨a,ha⟩ (m * h⁻¹))

variable [G.haar.IsMulRightInvariant] [M.haar.IsMulRightInvariant]

include A in
private theorem miss (hs : Descent.StrictOrbitStatement.{g,b}) {x : Orbit G θ}
    (hx : ¬ x.Intersects (P.chart.i '' C)) : x.value f = 0 := by
  obtain ⟨S,c,hS,_,eq⟩ := A.pieces
  rw [← form_apply, eq, map_sum]
  refine Finset.sum_eq_zero fun h hh => ?_
  rw [map_smul, form_apply, smul_eq_mul, mul_eq_zero]
  right
  apply value_miss
  obtain ⟨strict,place⟩ := A.ray.2 h (hS h hh)
  intro hit
  obtain ⟨m,hm,t,ht⟩ := (hs P A.K A.compact A.compactLevi z.val h x z.property strict).1.mp hit
  exact hx ⟨t, z.val * m, (place m ((coset_ne_zero _ _ _ _).mp hm)).1, ht.symm⟩

include A in
private theorem incident (hs : Descent.StrictOrbitStatement.{g,b})
    (hc : Descent.ChamberStatement.{g,b}) {x : Orbit G θ} {y : Orbit M τ}
    (hy : P.InChamber C z x y) : x.value f = y.value φ := by
  obtain ⟨S,c,hS,eq,eq'⟩ := A.pieces
  rw [← form_apply, ← form_apply y]
  refine (congrArg (Orbit.form x) eq').trans (Eq.trans ?_ (congrArg (Orbit.form y) eq.symm))
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun h hh => ?_
  rw [map_smul (Orbit.form x), map_smul (Orbit.form y), form_apply, form_apply]
  apply congrArg (c h • ·)
  obtain ⟨strict,place⟩ := A.ray.2 h (hS h hh)
  obtain ⟨x',y',hx,hy',he,hm⟩ := hy
  have comp := (hc P).2 C (P.level A.K) z h x x' y y' A.ray.1 place hx hy' he hm
  have step := hs P A.K A.compact A.compactLevi z.val h x z.property strict
  let L := {m : M.X | m * h⁻¹ ∈ P.level A.K}
  have hit : y.Meets (Jacquet.DeepLevel.coset M.haar (P.level A.K) A.compactLevi h) ↔
      y.Intersects L := exists_congr fun _ => coset_ne_zero _ _ _ _
  by_cases hL : y.Intersects L
  · exact (step.2 y (comp.2 hL) (hit.mpr hL)).value_eq
  · refine (value_miss ?_).trans (value_miss (mt hit.mp hL)).symm
    intro hmeet
    obtain ⟨m,hmem,t,ht⟩ := step.1.mp hmeet
    have hm' := (coset_ne_zero _ _ _ _).mp hmem
    obtain ⟨u,_,hu⟩ := (comp.1 m hm').mp ⟨t,trivial,ht⟩
    exact hL ⟨u, hu.symm ▸ (show m ∈ L from hm')⟩

end Expansion

private theorem enlarged [NonarchimedeanGroup G.X] [NonarchimedeanGroup H.X]
    [NonarchimedeanGroup M.X] [NonarchimedeanGroup N.X]
    {P : Descent G θ M τ} {Q : Descent H 1 N 1}
    {z : Subgroup.center M.X} {w : Subgroup.center N.X} {C : Set M.X} {D : Set N.X}
    {φ : SchwartzBruhat M.X} {ψ : SchwartzBruhat N.X} {f : SchwartzBruhat G.X}
    {t : SchwartzBruhat H.X} (A : Expansion P z C φ f) (B : Expansion Q w D ψ t)
    {rows : Set (Row M N τ)} (hm : ∀ R ∈ rows, R.Matches φ ψ)
    {U : Row M N τ} (hu : U ∈ Row.enlarge rows) : U.Matches φ ψ := by
  obtain ⟨a,b,ha,hb,R,hR,e,e',hsrc,htgt⟩ := hu (P.level A.K) (Q.level B.K)
  have h := hm R hR
  unfold Row.Matches at h ⊢
  rw [← Finset.sum_coe_sort R.target, ← Finset.sum_coe_sort R.source,
    ← Equiv.sum_comp e', ← Equiv.sum_comp e] at h
  rw [← Finset.sum_coe_sort U.target, ← Finset.sum_coe_sort U.source]
  refine (Finset.sum_congr rfl fun i _ => (htgt i).value_eq ψ (B.fixed hb)).trans (h.trans ?_)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (hsrc i).2, ← (hsrc i).1.value_eq φ (A.fixed ha)]

end MixedSourceDescent
open MixedSourceDescent

set_option maxHeartbeats 1800000 in
theorem mixedSourceDescent : MixedSourceDescentStatement.{u,v,g,r,b,d} := by
  intro hb hf hcg hch hsg hsh F _ _ _ _ G H M θ τ I _ N _ _ _ _ _ _ _ _ _ _ P Q rows hr
  constructor
  · rintro f t hm i U ⟨R,hR,hU⟩
    exact (hU.lifts hb hR).matches hm
  intro φ ψ f t z w χ C D A B inc deform hm R hR
  obtain ⟨j,hx,hy⟩ := inc R hR
  have off (i : I) (hi : j ≠ some i) (y : Orbit H 1) (h : y ∈ R.target) : y.value (t i) = 0 :=
    (B i).miss hsh (fun hmeet => hi ((hy i y h).mp hmeet))
  unfold Row.Matches
  cases j with
  | none =>
    refine (Finset.sum_eq_zero fun y h => ?_).trans (Finset.sum_eq_zero fun x h => ?_).symm
    · rw [← form_apply, map_sum]
      exact Finset.sum_eq_zero fun i _ => by
        rw [map_smul, form_apply, off i (by simp) y h, smul_zero]
    · rw [A.miss hsg (fun hmeet => (hx x h).mp hmeet rfl), mul_zero]
  | some i =>
    obtain ⟨U,e,e',fac,src,tgt⟩ := (deform i).row hb hf hr hR
      (fun x hx' => (hx x hx').mpr (by simp)) (fun y hy' => (hy i y hy').mpr rfl)
    have hu := enlarged A (B i) (hm i) U.property
    have target (y : ↥U.val.target) : (e' y).val.value (∑ k, (χ k : ℂ) • t k) =
        (χ i : ℂ) * y.val.value (ψ i) := by
      rw [← form_apply, map_sum, Finset.sum_eq_single i]
      · rw [map_smul, form_apply, smul_eq_mul, (B i).incident hsh hch (tgt y)]
      · intro k _ hk
        rw [map_smul, form_apply, off k (fun h => hk (Option.some.inj h.symm)) _ (e' y).property,
          smul_zero]
      · exact fun h => (h (Finset.mem_univ _)).elim
    have source (x : ↥U.val.source) : (e x).val.value f = x.val.value φ :=
      A.incident hsg hcg (src x)
    unfold Row.Matches at hu
    rw [← Finset.sum_coe_sort U.val.target, ← Finset.sum_coe_sort U.val.source] at hu
    rw [← Finset.sum_coe_sort R.target, ← Finset.sum_coe_sort R.source,
      ← Equiv.sum_comp e', ← Equiv.sum_comp e]
    simp only [target, fac, Units.val_mul, source, mul_assoc]
    rw [← Finset.mul_sum, hu, Finset.mul_sum]

end Langlands.Endoscopy.CoTempered
