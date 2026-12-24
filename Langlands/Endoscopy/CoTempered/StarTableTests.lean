import Langlands.Endoscopy.CoTempered.StarOrdinaryTransfer
import Langlands.Endoscopy.CoTempered.MixedStable
import Langlands.Endoscopy.Classification.LocalIndependence
import Langlands.Endoscopy.Classification.LocalAubertTransfer

/-! # Ordinary endoscopic tests on the disjoint union of the local spectra -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification ECR ECR.DerivativeRank Packet StarOrdinaryTransfer
open scoped Classical
universe t v k i g r o a
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K}

namespace StarTableTests

abbrev Full (B : PacketTable.{t,v,k,i,g,r,o} K) := Σ H : B.C.G, B.S.Test H
abbrev eval (j : Full B) := test B.S (tableFiber B j.1) j.2
abbrev vec (B : PacketTable.{t,v,k,i,g,r,o} K) (x : Key K) :=
  packet (tableFiber B (B.P x).group) (B.packet x)

def AtGroup (H : B.C.G) (u : TableIrr B →₀ ℂ) : Prop := ∀ p, p.1 ≠ H → u p = 0

variable {X Y : Submodule ℂ (TableIrr B →₀ ℂ)}
    {F : Module.End ℂ X} {G : Module.End ℂ Y} {J : Module.End ℕ (TableIrr B →₀ ℕ)}

/-- Ordinary pairing on all full tests. Jacquet descent on the classical side
is checked on finite families of irreducibles. -/
structure Data {X Y : Submodule ℂ (TableIrr B →₀ ℂ)}
    (F : Module.End ℂ X) (G : Module.End ℂ Y) (J : Module.End ℕ (TableIrr B →₀ ℕ)) where
  pair : Full B → X →ₗ[ℂ] Y →ₗ[ℂ] ℂ
  interpolate : ∀ x y, ∃ U : Submodule ℂ (TableIrr B →₀ ℂ), FiniteDimensional ℂ U ∧
    ∀ s : Finset (Full B), ∃ u ∈ U, ∀ j ∈ s, eval j u = pair j x y
  descent : ∀ j (s : Finset (TableIrr B)) (t : Finset (X × Y)),
    ∃ (n : ℕ) (q : Fin n → Full B) (c : Fin n → ℂ),
      (∀ p ∈ s, eval j (complexEnd J (Finsupp.single p 1)) =
        ∑ l, c l * eval (q l) (Finsupp.single p 1)) ∧
      ∀ p ∈ t, pair j (F p.1) p.2 + pair j p.1 (G p.2) = ∑ l, c l * pair (q l) p.1 p.2

variable (A₀ : Data F G J) (D : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B)
    (x : Key K) (s : A (B.P x).I)

abbrev choice := D.choice x (s + (B.P x).sArthur)
abbrev side := D.E x (s + (B.P x).sArthur)

/-- Conditions only on the input degrees of the indicated ordered split.
The negative factor occupies the first variable of the pairing. -/
def Concentrated : Prop :=
  ∀ (u : X) (v : Y), AtGroup (B := B) (side D x s).split.neg.param.group u.val →
    AtGroup (B := B) (side D x s).split.pos.param.group v.val →
    (∀ j : Full B, j.1 ≠ (B.P x).group → A₀.pair j u v = 0) ∧
    (B.C.kind (B.P x).group = .evenO → ∀ f, B.S.OnComponent ((B.P x).family.det s + 1) f →
      A₀.pair ⟨(B.P x).group,f⟩ u v = 0)

/-- Finite tensor expansions for the prescribed embedding. The identity is
required on homogeneous stable inputs and uses normalized connected tests. -/
def Tensors : Prop :=
  ∀ f, B.S.Support (B.P x) (s + (B.P x).sArthur) f →
    ∃ (n : ℕ) (c : Fin n → ℂ) (k : Fin n → B.S.Test (B.P x).group) (h : Fin n → (side D x s).Tests),
      (∀ π, B.S.theta (B.P x).group π f = ∑ j, c j * B.S.theta (B.P x).group π (k j)) ∧
      ∀ j, B.S.Support (B.P x) (s + (B.P x).sArthur) (k j) ∧ (side D x s).Matches (k j) (h j) ∧
        ∀ (u : X) (v : Y), AtGroup (B := B) (side D x s).split.neg.param.group u.val →
          AtGroup (B := B) (side D x s).split.pos.param.group v.val →
          A₀.pair ⟨(B.P x).group,k j⟩ u v = (↑(B.C.kind (B.P x).group).index : ℂ) *
            (MixedStable.ordinary B _ (h j).1 v.val * MixedStable.ordinary B _ (h j).2 u.val)

/-- Identification of the homogeneous inputs by actual table packets. -/
def Endpoints (u : X) (v : Y) : Prop :=
  let n := (choice D x s).neg.key
  let p := (choice D x s).pos.key
  u.val = vec B n ∧ v.val = vec B p ∧ (B.P n).sArthur = 0 ∧ (B.P p).sArthur = 0

end StarTableTests

open StarTableTests

/-- Construct simultaneous transfer tests. The same tests give the source
conditions and the two endpoint evaluations at any compatible choices. -/
def StarTableTestsStatement : Prop :=
  LocalIndependenceStatement.{t,v,k,i,g,r,o} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {X Y : Submodule ℂ (TableIrr B →₀ ℂ)}
    {F : Module.End ℂ X} {G : Module.End ℂ Y} {J : Module.End ℕ (TableIrr B →₀ ℕ)}
    (A₀ : Data F G J),
    ∃ T : StarTransferTests.{max (r+1) g v,max (r+1) g v,max (r+1) g v,max g v} F G (complexEnd J),
      ∀ (D : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B) (x : Key K) (s : A (B.P x).I)
        (u : X) (v : Y), Endpoints D x s u v →
        (Concentrated A₀ D x s → Graded T (S := B.S) (tableFiber B (B.P x).group) u v ∧
          Other T (S := B.S) (P := B.P x) s (tableFiber B (B.P x).group) u v) ∧
        (Tensors A₀ D x s → Matched T s (side D x s) (tableFiber B (B.P x).group) u v)

end Langlands.Endoscopy.CoTempered
