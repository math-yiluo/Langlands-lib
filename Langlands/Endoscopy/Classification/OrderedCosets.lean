import Langlands.Endoscopy.Classification.OrderedDeep
import Langlands.Representation.Jacquet.DeepCosets

/-! # Single cosets for the ordered Jacquet lifts -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet HarmonicAnalysis Filter
open scoped Classical
universe u v w i g r o a

namespace LocalGroup.Cut
variable {L : LocalGroup.{g}} {H : OpenSubgroup L.X} (C : Cut L H)
    {b : Subgroup.center C.M} {f : SchwartzBruhat C.M} (T : C.Level b f)

/-- A normalized right coset of the Levi level. -/
def baseCoset (hc : IsCompact {m : C.M | m.val ∈ T.K}) (m : C.M) : SchwartzBruhat C.M :=
  letI := C.na
  letI := C.lc
  letI := C.lcM
  Jacquet.DeepLevel.coset C.dm T.preimage hc m

/-- The weighted right coset of the acting level, extended by zero. -/
def liftedCoset (n : ℕ) (m : C.M) : SchwartzBruhat L.X :=
  letI := C.na
  letI := C.lc
  letI := C.lcM
  SchwartzBruhat.extendZero H.isOpen (T.imageCoset (measure L H) n m)

end LocalGroup.Cut

namespace PacketTable.Transfers
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : A (B.P x).I}

namespace OrderedCuts
variable (Y : OrderedCuts D x s)

/-- A fixed family of coefficients and central characters compares the normalized
coset volumes. Levels may depend on a test or pair of tests. -/
def CosetDescent (p : Y.P) : Prop :=
  let C := Y.ambient.cut p
  let P := fun z => Y.pos.cut (Y.rows.target p z).1
  let N := fun z => Y.neg.cut (Y.rows.target p z).2
  ∃ (b : Subgroup.center C.M) (d : ∀ z, Subgroup.center (P z).M)
    (e : ∀ z, Subgroup.center (N z).M) (χ : Y.rows.Weyl p → ℂˣ)
    (c : ∀ z, ℕ → Y.groupOrbits.Regular → (Y.leviOrbits p z).Regular →₀ ℂ),
    b.val ∈ C.leviGroup.identity ∧
    (∀ f, Y.Supported p f → ∃ (T : C.Level b f) (hc : IsCompact {m : C.M | m.val ∈ T.K}),
      (∀ u ∈ T.K, u.val ∈ (B.group x).identity) ∧
      ∀ m, f m ≠ 0 → ∀ᶠ n in atTop, ∀ δ,
        (B.group x).orbital (Y.groupOrbits.source δ) (C.liftedCoset T n m) =
          ∑ z, (χ z : ℂ) ^ n * (c z n δ).sum fun γ w =>
            w * C.leviGroup.orbital ((Y.leviOrbits p z).source γ) (C.baseCoset T hc m)) ∧
    (∀ z (f : SchwartzBruhat (P z).M) (h : SchwartzBruhat (N z).M),
      ∃ (T : (P z).Level (d z) f) (U : (N z).Level (e z) h)
        (hc : IsCompact {m : (P z).M | m.val ∈ T.K}) (hc' : IsCompact {m : (N z).M | m.val ∈ U.K}),
        ∀ m l, f m ≠ 0 → h l ≠ 0 → ∀ᶠ n in atTop, ∀ δ,
          Y.groupOrbits.target δ (SchwartzBruhat.tensor ((P z).liftedCoset T n m)
            ((N z).liftedCoset U n l)) = (c z n δ).sum fun γ w =>
              w * (Y.leviOrbits p z).target γ
                (SchwartzBruhat.tensor ((P z).baseCoset T hc m) ((N z).baseCoset U hc' l)))

end OrderedCuts

/-- The same simultaneous expansion works for the source and for both factors. -/
def OrderedCosetsStatement : Prop :=
  Jacquet.DeepLevel.DeepCosetsStatement.{g,g} →
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : A (B.P x).I} (Y : OrderedCuts D x s) (p : Y.P),
    Y.CosetDescent p → ∃ L : Y.TestLifts p, L.Orbital ∧ L.CompactAverages

end PacketTable.Transfers
end Langlands.Endoscopy.Classification
