import Langlands.Endoscopy.GlobalPacket.Localization
import Langlands.Endoscopy.Packet.Pairing
import Mathlib.Algebra.BigOperators.Finprod

/-! # Global occurrences and the finite product of local pairings -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.GlobalPacket
open Packet Langlands.Global

universe u v w t r

variable {V : Type w} {B : V → Type v} [∀ v, AddCommGroup (B v)]
  {Irr : V → Type t} {P : ∀ v, PairedPacket.{t,v,r} (Irr v) (B v)}

/-- Keep the occurrence index even when the corresponding local labels agree. -/
structure Restricted (P : ∀ v, PairedPacket.{t,v,r} (Irr v) (B v)) where
  occ : ∀ v, (P v).Occ
  finite : {v | (P v).pairing (occ v) ≠ 1}.Finite

namespace Restricted
variable (π : Restricted P) {G : Type u} [AddCommGroup G] (loc : ∀ v, G →+ B v)

def label (v : V) := (P v).label (π.occ v)

def localChar (v : V) := (P v).pairing (π.occ v)

def factor (v : V) : AddChar G ℂ := (π.localChar v).compAddMonoidHom (loc v)

theorem factor_support : Function.HasFiniteMulSupport (π.factor loc) := by
  apply π.finite.subset
  intro v hv
  change π.localChar v ≠ 1
  intro h
  apply hv
  unfold factor
  rw [h]
  rfl

/-- Product of local characters pulled back along the component maps. -/
def pairing : AddChar G ℂ := ∏ᶠ v, π.factor loc v

theorem pairing_eq_prod (S : Finset V) (h : ∀ v, v ∉ S → π.localChar v = 1) :
    π.pairing loc = ∏ v ∈ S, π.factor loc v := by
  apply finprod_eq_prod_of_mulSupport_subset
  intro v hv
  by_contra hn
  exact hv (by unfold factor; rw [h v hn]; rfl)

theorem finite_values (x : G) : Function.HasFiniteMulSupport (fun v => π.localChar v (loc v x)) := by
  apply π.finite.subset
  intro v hv
  change π.localChar v ≠ 1
  exact fun h => hv (congrArg (fun χ : AddChar (B v) ℂ => χ (loc v x)) h)

theorem pairing_apply (x : G) : π.pairing loc x = ∏ᶠ v, π.localChar v (loc v x) := by
  rw [π.pairing_eq_prod loc π.finite.toFinset (by
    intro v hv
    by_contra h
    exact hv (π.finite.mem_toFinset.mpr h)), AddChar.prod_apply]
  symm
  refine finprod_eq_prod_of_mulSupport_subset (fun v => π.localChar v (loc v x)) ?_
  intro v hv
  exact π.finite.mem_toFinset.mpr (fun h => hv (congrArg (fun χ : AddChar (B v) ℂ => χ (loc v x)) h))

/-- Reindex places by any equivalence, allowing different local presentations
and packet types whenever their values correspond. -/
theorem transport {U : Type*} {C : U → Type*} [∀ u, AddCommGroup (C u)] {J : U → Type*}
    {Q : ∀ u, PairedPacket (J u) (C u)} (ρ : Restricted Q)
    {H : Type*} [AddCommGroup H] (other : ∀ u, H →+ C u) (e : V ≃ U) (x : G) (y : H)
    (h : ∀ v, π.localChar v (loc v x) = ρ.localChar (e v) (other (e v) y)) :
    π.pairing loc x = ρ.pairing other y := by
  rw [pairing_apply, pairing_apply, ← finprod_comp_equiv e]
  exact finprod_congr h

/-- A change of local pairings by scalars with global product one. -/
theorem change_datum {C : V → Type*} [∀ v, AddCommGroup (C v)] {J : V → Type*}
    {Q : ∀ v, PairedPacket (J v) (C v)} (ρ : Restricted Q)
    {H : Type*} [AddCommGroup H] (other : ∀ v, H →+ C v) (x : G) (y : H)
    (a : V → ℂ) (ha : Function.HasFiniteMulSupport a) (hp : ∏ᶠ v, a v = 1)
    (h : ∀ v, π.localChar v (loc v x) = a v * ρ.localChar v (other v y)) :
    π.pairing loc x = ρ.pairing other y := by
  rw [pairing_apply, pairing_apply, finprod_congr h,
    finprod_mul_distrib ha (ρ.finite_values other y), hp, one_mul]

end Restricted

namespace Localization
variable {E : Type u} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
  {c : E ≃+* E} {s : Blocks c} {K : V → Type v} [∀ v, Fintype (K v)]
  (D : ∀ v, Localization s (K v))
  {P : ∀ v, PairedPacket.{t,v,r} (Irr v) (D v).family.Full} (π : Restricted P)

def pairing : AddChar s.family.Full ℂ := π.pairing fun v => (D v).full.toAddMonoidHom

theorem pairing_apply (x : s.family.Full) :
    pairing D π x = ∏ᶠ v, π.localChar v (diagonal D x v) :=
  π.pairing_apply (fun v => (D v).full.toAddMonoidHom) x

theorem pairing_sp (h : ∀ v, (D v).PairedRemainder) (x : s.family.Sp) :
    pairing D π (s.family.spMap x) =
      ∏ᶠ v, π.localChar v ((D v).family.spMap (diagonalSp D h x v)) := by
  rw [pairing_apply]
  exact finprod_congr fun v => congrArg (π.localChar v) ((D v).sp_square (h v) x).symm

theorem pairing_even (h : ∀ v, (D v).PairedRemainder) (hz : s.family.det (z s.Index) = 0)
    (x : s.family.SOEven hz) :
    pairing D π (s.family.evenMap hz x) =
      ∏ᶠ v, π.localChar v ((D v).family.evenMap ((D v).even_z (h v) hz)
        (diagonalEven D h hz x v)) := by
  rw [pairing_apply]
  exact finprod_congr fun v => congrArg (π.localChar v) ((D v).even_square (h v) hz x).symm

end Localization
end Langlands.Endoscopy.GlobalPacket
