import Langlands.Endoscopy.Classification.OrderedWeights
import Langlands.Endoscopy.SimultaneousTransfer.LeviBifactor

/-! # Partitions of rational classes at a central translate -/

noncomputable section
namespace Langlands.Endoscopy.Classification.LocalGroup
open PrincipalCuts SimultaneousTransfer
open scoped Classical TensorProduct
universe g b d
attribute [local instance high] LocalGroup.conjugation

/-- A coefficient list with the sublist of terms meeting a prescribed set. -/
structure ClassList where
  Index : Type
  [finite : Fintype Index]
  meets : Index → Prop
  coeff : Index → ℂ

attribute [instance] ClassList.finite

def Measured.classList {L G : LocalGroup.{g}} {ι : G.X → L.X} {R : L.ConjugacyRow}
    (A : Measured G ι R) (S : Set G.X) : ClassList where
  Index := Fin R.count
  meets i := (A.orbit i).Intersects S
  coeff i := (R.term i).weight / ((A.orbit i).discriminant : ℂ)

abbrev ClassList.Active (X : ClassList) := {i // X.meets i}

def ClassList.prod (X Y : ClassList) : ClassList where
  Index := X.Index × Y.Index
  meets i := X.meets i.1 ∧ Y.meets i.2
  coeff i := X.coeff i.1 * Y.coeff i.2

/-- Compare the factors at the translated Levi classes with those at the
corresponding ambient classes. Fix the scale once per nonempty piece. -/
def ClassList.Factors (F : Type b) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (X : ClassList) {T : Type d} (Y : T → ClassList)
    (e : (Σ t, (Y t).Active) ≃ X.Active) (c : T → ℂ) : Prop :=
  ∃ (B : Bifactor F X.Active) (Δ : X.Active → ℂˣ),
    B.IsFactor Δ ∧ (∀ i, X.coeff i.val = Δ i) ∧
    ∀ t, ∃ (b : Bifactor F (Y t).Active) (δ : (Y t).Active → ℂˣ),
      b.IsFactor δ ∧ (∀ j, (Y t).coeff j.val = δ j) ∧
      (∀ j, Bifactor.RootRestriction (b.roots j) (B.roots (e ⟨t,j⟩))) ∧
      (∀ i j, Bifactor.PairingRestriction (b.cycles i j) (B.cycles (e ⟨t,i⟩) (e ⟨t,j⟩))) ∧
      (Nonempty (Y t).Active → ∃ j, (Δ (e ⟨t,j⟩) : ℂ) = c t * δ j)

namespace Cut
variable {L : LocalGroup.{g}} {H : OpenSubgroup L.X} {C : Cut L H}

/-- Level, central translate and Levi point for one comparison. -/
structure Slice (C : Cut L H) where
  K : OpenSubgroup H.toSubgroup
  z : C.M
  h : C.M

namespace Slice
variable (q : C.Slice)

def group {R : L.ConjugacyRow} (A : Ambient H R) : ClassList :=
  A.classList ((fun m => C.chart.i (q.z * m)) ''
    {m : C.M | m * q.h⁻¹ ∈ C.descent.level q.K})

def levi {R : C.leviGroup.ConjugacyRow} (A : OnLevi C R) : ClassList :=
  A.classList {m : C.M | m * q.h⁻¹ ∈ C.descent.level q.K}

def related {R : L.ConjugacyRow} (A : Ambient H R)
    {S : C.leviGroup.ConjugacyRow} (U : OnLevi C S)
    (i : (q.group A).Index) (j : (q.levi U).Index) : Prop :=
  C.descent.Corresponds q.z q.h (A.orbit i) (U.orbit j)

end Slice
end Cut

namespace Cut.Slice
variable {L : LocalGroup.{g}} {H : OpenSubgroup L.X} {C : Cut L H}
    (q : C.Slice) {T : Type d} (c : T → ℂ)
    {R : L.ConjugacyRow} (A : Ambient H R) {S : T → C.leviGroup.ConjugacyRow}
    (U : ∀ t, OnLevi C (S t))

/-- Contributing classes in the ambient source row split over the given
Levi rows. Source factors are compared separately on each piece. -/
def SourcePartition (F : Type b) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : Prop :=
  ∃ e : (Σ t, (q.levi (U t)).Active) ≃ (q.group A).Active,
    (∀ t j, q.related A (U t) (e ⟨t,j⟩).val j.val) ∧
    (q.group A).Factors F (fun t => q.levi (U t)) e c

/-- The classes contributing to both factors are partitioned jointly. -/
def TargetPartition {M : LocalGroup.{g}} {J : OpenSubgroup M.X} {P : Cut M J} (r : P.Slice)
    {R' : M.ConjugacyRow} (B : Ambient J R') {S' : T → P.leviGroup.ConjugacyRow}
    (V : ∀ t, OnLevi P (S' t)) : Prop :=
  let X := (q.group A).prod (r.group B)
  let Y := fun t => (q.levi (U t)).prod (r.levi (V t))
  ∃ e : (Σ t, (Y t).Active) ≃ X.Active,
    ∀ t j, q.related A (U t) (e ⟨t,j⟩).val.1 j.val.1 ∧
      r.related B (V t) (e ⟨t,j⟩).val.2 j.val.2 ∧ X.coeff (e ⟨t,j⟩).val = c t * (Y t).coeff j.val

end Cut.Slice
end Langlands.Endoscopy.Classification.LocalGroup

namespace Langlands.Endoscopy.Classification.PacketTable.Transfers
open LocalGroup Packet SimultaneousTransfer Filter HarmonicAnalysis
open scoped Classical
universe u v w i g r o a b

/-- Class partitions at the powers used for Jacquet descent. The source
pieces range over all Weyl indices and the target pieces keep one fixed. -/
def OrderedCuts.ClassDescent {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : A (B.P x).I} (Y : OrderedCuts D x s) (p : Y.P)
    (F : Type b) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] : Prop :=
  let C := Y.ambient.cut p
  let P := fun z => Y.pos.cut (Y.rows.target p z).1
  let N := fun z => Y.neg.cut (Y.rows.target p z).2
  ∃ (A : Y.Presentations p)
    (b : Subgroup.center C.M) (d : ∀ z, Subgroup.center (P z).M)
    (e : ∀ z, Subgroup.center (N z).M) (χ : Y.rows.Weyl p → ℂˣ)
    (c : ∀ z, ℕ → Y.groupOrbits.Regular → (Y.leviOrbits p z).Regular →₀ ℂ),
    b.val ∈ C.leviGroup.identity ∧
    (∀ f, Y.Supported p f → ∃ T : C.Level b f,
      IsCompact {m : C.M | m.val ∈ T.K} ∧ (∀ u ∈ T.K, u.val ∈ (B.group x).identity) ∧
      ∀ m, f m ≠ 0 → ∀ᶠ n in atTop, C.StrictCoset T.K (b.val ^ n) m ∧
        ∀ δ, let q : C.Slice := ⟨T.K,b.val ^ n,m⟩
          q.SourcePartition (T := Σ z, ↥(c z n δ).support)
            (fun t => (χ t.1 : ℂ) ^ n * c t.1 n δ t.2.val) (A.source δ)
            (fun t => A.levi t.1 t.2.val) F) ∧
    (∀ z (f : SchwartzBruhat (P z).M) (h : SchwartzBruhat (N z).M),
      ∃ (T : (P z).Level (d z) f) (U : (N z).Level (e z) h),
        IsCompact {m : (P z).M | m.val ∈ T.K} ∧ IsCompact {m : (N z).M | m.val ∈ U.K} ∧
        ∀ m l, f m ≠ 0 → h l ≠ 0 → ∀ᶠ n in atTop,
          (P z).StrictCoset T.K ((d z).val ^ n) m ∧ (N z).StrictCoset U.K ((e z).val ^ n) l ∧
          ∀ δ, let q : (P z).Slice := ⟨T.K,(d z).val ^ n,m⟩
            let r : (N z).Slice := ⟨U.K,(e z).val ^ n,l⟩
            q.TargetPartition (T := ↥(c z n δ).support) (fun t => c z n δ t.val)
              (A.pos δ) (fun t => A.positive z t.val) r (A.neg δ) (fun t => A.negative z t.val))

/-- Compute the coefficient vectors from the contributing class partitions. -/
def OrderedPartitionStatement : Prop :=
  Bifactor.LeviBifactorStatement.{b,0,0} →
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : A (B.P x).I} (Y : OrderedCuts D x s) (p : Y.P)
    (F : Type b) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F],
    Y.ClassDescent p F → Y.WeightDescent p

end Langlands.Endoscopy.Classification.PacketTable.Transfers
