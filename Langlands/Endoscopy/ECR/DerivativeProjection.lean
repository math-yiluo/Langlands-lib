import Langlands.Endoscopy.ECR.JordanRestriction
import Langlands.Endoscopy.Packet.JordanDerivative
import Langlands.Endoscopy.Packet.DerivativeFourier

/-! # The component-group map for a single derivative of a discrete packet -/

noncomputable section
namespace Langlands.Endoscopy.ECR
open Langlands.Endoscopy.Parameter Packet Packet.BlockProjection Packet.JordanOrder
open Langlands.LocalFactor CommonClosure
open scoped Classical
universe u v w i l g r o
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{l} p} {E : Extension F}
    {C : Catalog.{u,v,w}} {s : QuadraticWeilLift F E}
    {R : WeilCatalog C s} {S : Spectrum.{u,v,w,g,r} C}

theorem WeilDecomposition.base_eq_of_block_eq {P : Parameter C} (D : WeilDecomposition R P)
    {j k : P.I} (h : P.block j = P.block k) : (D.good j).base = (D.good k).base := by
  apply Multiset.singleton_inj.mp
  rw [← (D.good j).baseSupport_eq, ← (D.good k).baseSupport_eq, ← D.realizes, ← D.realizes]
  exact congrArg (fun b => baseSupport (R.realize b)) h

namespace SignOccurrence
variable {X : SignOccurrence.{u,v,w,i,l,g,r,o} R S}

theorem Discrete.eq_of_iso (hd : X.Discrete) (j k : X.param.I) (h : X.param.family.iso.r j k) :
    j = k := hd.2 j k (X.blocks.base_eq_of_block_eq h) (congrArg C.arthurDim h)

/-- A new parameter obtained by retaining the specified indices and prescribing
new lengths. In the new parameter the base and length distinguish block classes. -/
structure BlockChange (X : SignOccurrence.{u,v,w,i,l,g,r,o} R S)
    (keep : Finset X.param.I) (a : X.param.I → ℕ) where
  param : Parameter.{u,v,w,i} C
  blocks : WeilDecomposition R param
  good : param.bad = 0
  f : param.I ↪ X.param.I
  covers : Finset.univ.map f = keep
  base : ∀ j, (blocks.good j).base = X.base (f j)
  length : ∀ j, C.arthurDim (param.block j) = a (f j)
  separates : ∀ j k, (blocks.good j).base = (blocks.good k).base →
    C.arthurDim (param.block j) = C.arthurDim (param.block k) → param.block j = param.block k

namespace BlockChange
variable {keep : Finset X.param.I} {a : X.param.I → ℕ} (A : X.BlockChange keep a)

theorem respects (hd : X.Discrete) : Respects A.f X.param.family A.param.family :=
  respects_of_discrete _ _ _ hd.eq_of_iso

theorem range_iff (j : X.param.I) : j ∈ Set.range A.f ↔ j ∈ keep := by
  conv_rhs => rw [← A.covers]
  simp [Set.mem_range]

theorem iso_iff (j k : A.param.I) : A.param.family.iso.r j k ↔
    X.base (A.f j) = X.base (A.f k) ∧ a (A.f j) = a (A.f k) := by
  rw [← A.base, ← A.base, ← A.length, ← A.length]
  exact ⟨fun h => ⟨A.blocks.base_eq_of_block_eq h, congrArg C.arthurDim h⟩,
    fun h => A.separates j k h.1 h.2⟩

theorem descendable_iff : Descendable (X.old.pairing X.index) A.f A.param.family ↔
    (∀ j, j ∉ keep → X.value j = 1) ∧
    ∀ j ∈ keep, ∀ k ∈ keep, X.base j = X.base k → a j = a k → X.value j = X.value k := by
  constructor
  · rintro ⟨hm,he⟩
    refine ⟨fun j hj => hm j (mt (A.range_iff j).mp hj), ?_⟩
    intro j hj k hk hb ha
    obtain ⟨j,rfl⟩ := (A.range_iff j).mpr hj
    obtain ⟨k,rfl⟩ := (A.range_iff k).mpr hk
    exact he j k ((A.iso_iff j k).mpr ⟨hb,ha⟩)
  · rintro ⟨hm,he⟩
    refine ⟨fun j hj => hm j (mt (A.range_iff j).mpr hj), ?_⟩
    intro j k h
    obtain ⟨hb,ha⟩ := (A.iso_iff j k).mp h
    exact he _ ((A.range_iff _).mp ⟨j,rfl⟩) _ ((A.range_iff _).mp ⟨k,rfl⟩) hb ha

theorem descends_iff (hd : X.Discrete) :
    CharacterDescends (A.respects hd).quotient.toAddMonoidHom (X.old.pairing X.index) ↔
      Descendable (X.old.pairing X.index) A.f A.param.family := by
  rw [← (A.respects hd).factor_iff]
  refine ⟨?_, fun h => h.exists⟩
  rintro ⟨ψ,hψ⟩
  refine ⟨ψ,hψ,fun φ hφ => ?_⟩
  ext x
  obtain ⟨y,rfl⟩ := (A.respects hd).surjective x
  exact (hφ y).symm.trans (hψ y)

theorem remove_iff {j : X.param.I} (B : X.BlockChange (Finset.univ.erase j) X.length)
    (hd : X.Discrete) : Descendable (X.old.pairing X.index) B.f B.param.family ↔
      X.value j = 1 := by
  rw [B.descendable_iff]
  refine ⟨fun h => h.1 j (Finset.notMem_erase _ _), fun h => ⟨?_,?_⟩⟩
  · intro k hk
    have he : k = j := by simpa using hk
    exact he.symm ▸ h
  · intro k _ m _ hb hl
    exact congrArg X.value (hd.2 k m hb hl)

private theorem predecessor {j k : X.param.I} (hc : CanLower X.length X.base X.value j)
    (hb : X.base k = X.base j) (ha : X.lower j k = X.lower j j) : X.value k = X.value j := by
  by_cases e : k = j
  · exact congrArg X.value e
  simp only [lower, Function.update_self, Function.update_of_ne e] at ha
  exact hc.2 k hb (by have := hc.1; omega)

theorem lower_iff {j : X.param.I} (B : X.BlockChange Finset.univ (X.lower j))
    (hd : X.Discrete) (hj : 2 < X.length j) :
    Descendable (X.old.pairing X.index) B.f B.param.family ↔ CanLower X.length X.base X.value j := by
  rw [B.descendable_iff]
  constructor
  · intro h
    refine ⟨hj,fun k hb hl => h.2 k (Finset.mem_univ _) j (Finset.mem_univ _) hb ?_⟩
    have hne : k ≠ j := by rintro rfl; omega
    simp only [lower, Function.update_self, Function.update_of_ne hne]
    omega
  · intro hc
    refine ⟨fun k hk => (hk (Finset.mem_univ k)).elim, ?_⟩
    intro k _ m _ hb ha
    by_cases ek : k = j
    · subst k
      exact (predecessor hc hb.symm ha.symm).symm
    by_cases em : m = j
    · subst m
      exact predecessor hc hb ha
    simp only [lower, Function.update_of_ne ek, Function.update_of_ne em] at ha
    exact congrArg X.value (hd.2 k m hb ha)

end BlockChange
end SignOccurrence
end Langlands.Endoscopy.ECR
