import Langlands.Endoscopy.Classification.LocalPrincipalCosets
import Langlands.Endoscopy.SimultaneousTransfer.OrbitRestriction
import Langlands.BaseChange.OpenSubgroupCliffordCharacter
import Langlands.Representation.Jacquet.DeepCosetsProof

/-! # From normalized coset volumes to matching lifted tests -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open HarmonicAnalysis TwistedAubert Aubert.ActualCutComplex BaseChange Filter
open SimultaneousTransfer
open scoped Classical
universe u v w i g r o a b d

namespace PrincipalCuts

attribute [local instance high] TwistedSpace.quotientMeasurableSpace

private def form {G : LocalGroup.{g}} {θ : MulAut G.X} (x : Orbit G θ) :
    SchwartzBruhat G.X →ₗ[ℂ] ℂ :=
  letI := x.second
  (x.discriminant : ℂ) • integrateForms x.measure.ν
    (weightedRestriction (TwistedSpace.ofAut θ) x.point le_rfl 1) x.integrable

private theorem form_apply {G : LocalGroup.{g}} {θ : MulAut G.X} (x : Orbit G θ)
    (f : SchwartzBruhat G.X) : form x f = x.value f := rfl

private theorem apply_cond {V : Type*} [AddCommGroup V] [Module ℂ V] (p : Prop)
    [Decidable p] (e : V →ₗ[ℂ] ℂ) (v : V) :
    (if p then e else 0) v = if p then e v else 0 := by
  split <;> rfl

private theorem expand {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {I : Type*} (f : V) (g : W)
    (base : I → V) (image : I → W) (p : I → Prop)
    (h : ∃ (S : Finset I) (c : I → ℂ), (∀ x ∈ S, p x) ∧
      f = ∑ x ∈ S, c x • base x ∧ g = ∑ x ∈ S, c x • image x)
    (e : V →ₗ[ℂ] ℂ) (e' : W →ₗ[ℂ] ℂ)
    (he : ∀ x, p x → e' (image x) = e (base x)) : e' g = e f := by
  obtain ⟨S, c, hp, rfl, rfl⟩ := h
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun x hx => by rw [map_smul, map_smul, he x (hp x hx)]

private theorem fibre_sum {T I : Type*} [Fintype T] [DecidableEq T] [Fintype I]
    {J : I → Type*} [∀ i, Fintype (J i)] {Y : ∀ i, J i → Type*}
    [∀ i j, Fintype (Y i j)] (ι : ∀ i j, Y i j → T) (d : T → ℂ)
    (v : ∀ i j, Y i j → ℂ) :
    (∑ t, d t * ∑ i, ∑ j, ∑ y, if ι i j y = t then v i j y else 0) =
      ∑ i, ∑ j, ∑ y, d (ι i j y) * v i j y := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [mul_ite]

private theorem Ordinary.Level.expansion (hcst : Jacquet.DeepLevel.DeepCosetsStatement.{g,g})
    {L : LocalGroup.{g}} {P : Ordinary.{g,r} L} {f : SchwartzBruhat P.levi.X}
    (C : P.Level f) (hc : IsCompact (C.preimage : Set P.levi.X)) (n : ℕ) :
    ∃ (S : Finset P.levi.X) (c : P.levi.X → ℂ), (∀ h ∈ S, f h ≠ 0) ∧
      f = ∑ h ∈ S, c h • C.base hc h ∧ C.lift n = ∑ h ∈ S, c h • C.image n h := by
  let := P.na
  let := P.haar
  let := P.closedM.locallyCompactSpace
  let : LocallyCompactSpace L.identity.toSubgroup := L.identity.isOpen.locallyCompactSpace
  let : NonarchimedeanGroup P.levi.X := inferInstanceAs (NonarchimedeanGroup P.M)
  let : MeasureTheory.Measure.IsHaarMeasure (connected L).haar :=
    isHaarMeasure_comap_subtypeVal L.identity.toSubgroup L.identity.isOpen L.haar
  obtain ⟨S, c, hS, hf, ht⟩ := hcst (connected L).haar P.levi.haar C.data hc
  exact ⟨S, c, hS, hf, ht n⟩

end PrincipalCuts

namespace PacketTable.GLComparison
open PrincipalCuts
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {z : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} {Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H}

private theorem CutLevi.Level.expansion (hcst : Jacquet.DeepLevel.DeepCosetsStatement.{b,b})
    {s : Cuts x.G.degree} {P : Y.CutLevi s} {φ : SchwartzBruhat P.M.X}
    (C : P.Level φ) (hc : IsCompact (C.preimage : Set P.M.X)) (n : ℕ) :
    ∃ (S : Finset P.M.X) (c : P.M.X → ℂ), (∀ h ∈ S, φ h ≠ 0) ∧
      φ = ∑ h ∈ S, c h • C.base hc h ∧ C.lift n = ∑ h ∈ S, c h • C.image n h := by
  let := H.topology
  let := H.generalLinearNonarchimedean x.G.degree
  let := H.generalLinearT2Space x.G.degree
  let := H.generalLinearLocallyCompactSpace x.G.degree
  let := borel (Langlands.GeneralLinear x.G.degree E.Carrier)
  let : BorelSpace (Langlands.GeneralLinear x.G.degree E.Carrier) := ⟨rfl⟩
  let := Y.target.symm.isHaarMeasure_map (D.gl x).glGroup.haar
  let := C.na
  obtain ⟨S, c, hS, hf, ht⟩ := hcst ((D.gl x).glGroup.haar.map Y.target.symm) P.M.haar C.data hc
  refine ⟨S, c, hS, hf, ?_⟩
  unfold CutLevi.Level.lift
  rw [ht, map_sum]
  exact Finset.sum_congr rfl fun h _ => map_smul _ _ _

set_option maxHeartbeats 900000 in
theorem principalCosets_of_expansion (ho : Jacquet.DeepLevel.DeepCosetsStatement.{g,g})
    (ht : Jacquet.DeepLevel.DeepCosetsStatement.{b,b}) :
    PrincipalCosetsStatement.{u,v,w,i,g,r,o,a,b,d} := by
  intro W _ _ K B D x z p _ E H Y A hd s hs φ ψ hm
  obtain ⟨C, C', χ, hc, hc', he⟩ := hd s hs φ ψ
  refine ⟨C, C', χ, ?_⟩
  filter_upwards [he] with n hn
  intro R hR
  obtain ⟨k, L, ι, hf, ht', ho'⟩ := hn R hR
  have hsource (t : ↥R.source) : t.val.value (C.lift n) =
      ∑ b, ∑ j, ∑ y : ↥(L b j).val.source, if ι b j y = t then y.val.value φ else 0 := by
    let e := ∑ b, ∑ j, ∑ y : ↥(L b j).val.source,
      if ι b j y = t then form y.val else 0
    have hl := expand φ (C.lift n) (C.base hc) (C.image n) (fun h => φ h ≠ 0)
      (C.expansion ht hc n) e (form t.val) (by
        intro h hh
        simpa only [e, LinearMap.sum_apply, apply_cond, form_apply]
          using ht' h hh t)
    simpa only [e, LinearMap.sum_apply, apply_cond, form_apply] using hl
  have htarget (b : ↥(weyl x.G s)) :
      (∑ t ∈ R.target, t.value ((C' b).lift n)) =
        ∑ j, ∑ y ∈ (L b j).val.target, y.value (ψ b.val) := by
    let e := ∑ j, ∑ y ∈ (L b j).val.target, form y
    let e' := ∑ t ∈ R.target, form t
    have hl := expand (ψ b.val) ((C' b).lift n) ((C' b).base (hc' b)) ((C' b).image n)
      (fun h => ψ b.val h ≠ 0) ((C' b).expansion ho (hc' b) n) e e' (by
        intro h hh
        simpa only [e, e', LinearMap.sum_apply, form_apply] using ho' b h hh)
    simpa only [e, e', LinearMap.sum_apply, form_apply] using hl
  unfold Row.Matches
  rw [← Finset.sum_attach R.source, Finset.attach_eq_univ]
  simp only [hsource]
  refine Eq.trans ?_ (fibre_sum ι (fun t => (R.factor t.val : ℂ))
    (fun _ _ y => y.val.value φ)).symm
  let e := ∑ t ∈ R.target, form t
  have he' (f : SchwartzBruhat (connected (B.group x)).X) :
      (∑ t ∈ R.target, t.value f) = e f := by simp only [e, LinearMap.sum_apply, form_apply]
  rw [he', map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, smul_eq_mul, ← he', htarget, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj := hm b.val b.property (L b j).val (L b j).property
  unfold Row.Matches at hj
  rw [hj, ← Finset.sum_attach (L b j).val.source, Finset.attach_eq_univ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hf b j y, Units.val_mul, Units.val_pow_eq_pow_val, mul_assoc]

theorem principalCosets : PrincipalCosetsStatement.{u,v,w,i,g,r,o,a,b,d} :=
  principalCosets_of_expansion Jacquet.DeepLevel.deepCosets Jacquet.DeepLevel.deepCosets

end PacketTable.GLComparison
end Langlands.Endoscopy.Classification
