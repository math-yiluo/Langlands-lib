import Langlands.Endoscopy.Classification.LocalAubertDerivative
import Langlands.Endoscopy.CoTempered.FirstWitnessSpectrum
import Langlands.Endoscopy.CoTempered.JacquetCriterionProof
import Langlands.Representation.Aubert.General.SupportCategory

/-! # Reduced generators and cuspidality via the first Jacquet modules -/

noncomputable section
namespace Langlands.Endoscopy
open Packet Packet.JordanOrder CoTempered Aubert.General
open scoped Classical
universe u v w i g r o l t m a ti tocc tr b c

namespace CoTempered.JacquetSpectrum
variable {R : Type t} {X : JacquetSpectrum.{t,m,a} R} {σ : X.Rep}

/-- The generator conditions on a multiplicity-free parameter, expressed
in the coordinates of the Jacquet operators. -/
structure Alternates (X : JacquetSpectrum R) (σ : X.Rep) : Prop where
  simple : (X.param σ).Nodup
  initial : ∀ ρ, (ρ,2) ∈ X.param σ → X.gen σ ρ 2 = -1
  predecessor : ∀ ρ d, 2 < d → (ρ,d) ∈ X.param σ →
    (ρ,d-2) ∈ X.param σ ∧ X.gen σ ρ d ≠ X.gen σ ρ (d-2)

theorem Alternates.first_zero [DecidableEq R] (H : X.Alternates σ) {ρ : R} {d : ℕ}
    (hd : 2 ≤ d) (hm : (ρ,d) ∈ X.param σ) (D : X.Top.{t,m,a,ti,tocc,tr} σ ρ d) :
    X.jac ρ d (Finsupp.single (X.code σ) 1) = 0 := by
  have hone := Multiset.count_eq_one_of_mem H.simple hm
  have hzero : X.system.deriv ρ d σ = none := by
    apply (D.vanishing_iff hm).mpr
    rcases hd.eq_or_lt with h | h
    · subst d
      exact .inr ⟨rfl,H.initial ρ hm⟩
    · exact .inl ⟨h,H.predecessor ρ d h hm⟩
  simpa only [power, hone, pow_one] using D.none_iff.mp hzero

variable {E : Type b} [Field E] [TopologicalSpace E]
    {G : Type g} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    {C : ClassicalParabolics E G} {T : LocalFieldData E}
    {attached : R → ∀ k, SmoothRep.{0,b,r} ℂ (GeneralLinear k E) → Prop}
    {π : SmoothRep.{0,g,r} ℂ G}

/-- The inputs on proper maximal parabolics of the discrete tempered
member. Positivity is the strict exponent bound. -/
structure Tests [DecidableEq R] (X : JacquetSpectrum.{t,m,a} R) (σ : X.Rep)
    (C : ClassicalParabolics E G) (T : LocalFieldData E)
    (attached : R → ∀ k, SmoothRep.{0,b,r} ℂ (GeneralLinear k E) → Prop)
    (π : SmoothRep.{0,g,r} ℂ G) where
  top : ∀ ρ d, 2 ≤ d → (ρ,d) ∈ X.param σ → (X.param σ).count (ρ,d) = 1 →
    Nonempty (X.Top.{t,m,a,ti,tocc,tr} σ ρ d)
  detects : X.DetectsFirst σ C T attached π
  strict : ∀ x, C.OccursTwist T π (fun _ _ => True) x → 0 < x
  parity : ∀ x, C.OccursTwist T π (fun _ _ => True) x →
    ∃ ρ, C.OccursTwist T π (attached ρ) x ∧ ∃ z : ℤ, 2*x = z
  support : ∀ ρ (d : ℕ), 2 ≤ d →
    C.OccursTwist T π (attached ρ) (((d : ℝ)-1)/2) → (ρ,d) ∈ X.param σ

variable [DecidableEq R] (H : X.Tests σ C T attached π)

include H in
theorem Alternates.no_twist (h : X.Alternates σ) (x : ℝ) :
    ¬ C.OccursTwist T π (fun _ _ => True) x := by
  intro hx
  obtain ⟨ρ,hρ,z,hz⟩ := H.parity x hx
  have hpos : (0 : ℝ) < z := by rw [← hz]; linarith [H.strict x hx]
  have hz' : 0 < z := by exact_mod_cast hpos
  let d := z.toNat + 1
  have hd : 2 ≤ d := by unfold d; omega
  have he : ((d : ℝ)-1)/2 = x := by
    have hn : (z.toNat : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hz'.le
    unfold d
    push_cast
    rw [hn, ← hz]
    ring
  have ho : C.OccursTwist T π (attached ρ) (((d : ℝ)-1)/2) := he ▸ hρ
  have hm := H.support ρ d hd ho
  obtain ⟨D⟩ := H.top ρ d hd hm (Multiset.count_eq_one_of_mem h.simple hm)
  exact (H.detects ρ d hd hm).mpr ho (h.first_zero hd hm D)

include H in
/-- Vanishing on every parabolic of the supplied family, assuming that
a nonzero Jacquet module yields a maximal cuspidal GL occurrence. -/
theorem Alternates.cuspidal (h : X.Alternates σ)
    {κ : Type c} (P M N : κ → Subgroup G)
    (dec : ∀ k, IsSemidirectDecomposition (P k) (M k) (N k))
    (closed : ∀ k, IsClosed (N k : Set G))
    (first : ∀ k, ¬ Subsingleton ((jacquetFunctor (dec k) (closed k)).obj π) →
      ∃ x, C.OccursTwist T π (fun _ _ => True) x) :
    IsCuspidalFor P M N dec closed π := by
  intro k
  by_contra hk
  obtain ⟨x,hx⟩ := first k hk
  exact h.no_twist H x hx

end CoTempered.JacquetSpectrum

namespace Classification.PacketTable.AubertFamily.Entry
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
  {B : PacketTable.{u,v,w,i,g,r,o} K} {n : ℕ}
  {U : B.AubertFamily.{u,v,w,i,g,r,o,l} n} {A : U.Bases} {e : U.Entry}
  {R : Type t} {X : JacquetSpectrum.{t,m,a} R} {σ : X.Rep}

/-- Identify a discrete reduced entry in the ambient Jacquet spectrum.
Only the coordinates of its good blocks and their generators are needed. -/
theorem alternates (hd : e.Discrete A) (hr : Reduced e.length (e.base A) e.value)
    (f : U.R.Class ↪ R)
    (hp : X.param σ = Finset.univ.val.map fun j => (f (e.base A j), e.length j))
    (hg : ∀ j, X.gen σ (f (e.base A j)) (e.length j) = e.value j) :
    X.Alternates σ := by
  constructor
  · rw [hp]
    apply Multiset.Nodup.map _ Finset.univ.nodup
    intro j k h
    exact hd.2 j k (f.injective (congrArg Prod.fst h)) (congrArg Prod.snd h)
  · intro ρ h
    rw [hp] at h
    obtain ⟨j,_,hj⟩ := Multiset.mem_map.mp h
    obtain ⟨rfl,hl⟩ := Prod.mk.inj hj
    rw [← hl, hg]
    exact hr.2 j hl
  · intro ρ d h hm
    rw [hp] at hm
    obtain ⟨j,_,hj⟩ := Multiset.mem_map.mp hm
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hj
    obtain ⟨k,hb,hl,hv⟩ := hr.1 j h
    have hk : e.length j - 2 = e.length k := by omega
    constructor
    · rw [hp, hk]
      exact Multiset.mem_map.mpr ⟨k, Finset.mem_univ _, Prod.ext (congrArg f hb) rfl⟩
    · rw [hg j,hk,← hb,hg k]
      intro he
      have hz : e.value j = 0 := by linear_combination (hv + he) / 2
      have hs : e.value j ^ 2 = 1 := (B.P e.key).generatorValue_sq _ j
      simp [hz] at hs

end Classification.PacketTable.AubertFamily.Entry
end Langlands.Endoscopy
