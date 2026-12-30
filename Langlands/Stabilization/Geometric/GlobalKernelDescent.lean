import Langlands.Stabilization.Geometric.GlobalExtensionOrbits
import Langlands.Stabilization.Coefficient.Levi
import Langlands.Stabilization.Coefficient.KerOneProof
import Langlands.Stabilization.Descent.CentreLocalizationProof

/-! # Localization kernels at the positions of the global transfer lists -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Langlands.Stabilization.Geometric

open Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter Coefficient

variable {F : Type} [Field F] [NumberField F]

/-- Character module of a dual centre with smooth Galois action. -/
structure CentreCharacters (F : Type) [Field F] where
  M : Type
  [add : AddCommGroup M]
  [fg : Module.Finite ℤ M]
  ρ : Representation ℤ Gal(AlgebraicClosure F/F) M
  smooth : IsOpen (ρ.ker : Set Gal(AlgebraicClosure F/F))

attribute [instance] CentreCharacters.add CentreCharacters.fg

namespace CentreCharacters

variable (C D : CentreCharacters F)

def order : ℕ := Nat.card (kerOne C.ρ C.smooth)

theorem pos : 0 < C.order := by
  have := (kerOneFacts C.ρ C.smooth).1
  exact Nat.card_pos

theorem order_eq (h : LeviCentreRestriction D.ρ C.ρ) : C.order = D.order := by
  obtain ⟨f,hf,hs,I,fin,b,hb⟩ := h
  obtain ⟨e,_⟩ := Langlands.Stabilization.Descent.centreLocalization D.ρ C.ρ D.smooth C.smooth
    f hf hs b hb
  exact Nat.card_congr e.toEquiv

/-- Character restrictions on both sides of a pair, from Levi to ambient. -/
def Restricts (ambient levi : CentreCharacters F × CentreCharacters F) : Prop :=
  LeviCentreRestriction levi.1.ρ ambient.1.ρ ∧ LeviCentreRestriction levi.2.ρ ambient.2.ρ

def ratio (p : CentreCharacters F × CentreCharacters F) : ℚ := (p.2.order : ℚ) / p.1.order

theorem ratio_eq {ambient levi : CentreCharacters F × CentreCharacters F}
    (h : Restricts ambient levi) : ratio ambient = ratio levi := by
  rw [ratio,ratio,order_eq _ _ h.1,order_eq _ _ h.2]

end CentreCharacters

namespace ProperTransfers

attribute [local instance] EllipticRepresentatives.group EllipticRepresentatives.topology
  EllipticRepresentatives.localGroup EllipticRepresentatives.localTopology

variable {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {ζ : Z.Character}
    {V : Finset (Place F)} {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}
    (P : ProperTransfers.{0,0,0,0} D)

/-- The distinguished term has trivial outer group. -/
def outerAt : Option P.reps.Index → Type
  | none => Unit
  | some i => (P.reps.datum i).datum.Out

namespace GlobalWeights

variable {P} (U : P.GlobalWeights)

/-- At a principal term the same module occurs twice. At a proper term
use the two actual global centre models of the chosen datum. -/
def centres (principal : CentreCharacters F) :
    Option P.reps.Index → CentreCharacters F × CentreCharacters F
  | none => (principal,principal)
  | some i =>
    (⟨(U.data i).G.M,(U.data i).G.ρ,(U.data i).G.smooth⟩,
     ⟨(U.data i).H.M,(U.data i).H.ρ,(U.data i).H.smooth⟩)

theorem kernel_eq (principal : CentreCharacters F) (i : Option P.reps.Index) :
    (U.orders i).kernel = CentreCharacters.ratio (U.centres principal i) := by
  cases i with
  | none =>
    change 1 = (principal.order : ℚ) / principal.order
    exact (div_self (Nat.cast_ne_zero.mpr principal.pos.ne')).symm
  | some i => rfl

theorem outer_eq (i : Option P.reps.Index) : (U.orders i).outer = Nat.card (P.outerAt i) := by
  cases i with
  | none => exact (Nat.card_unique (α := Unit)).symm
  | some i => rfl

variable {W : Type} [Group W] {L : MatrixLGroup W} {H : Subgroup (ComplexGL L.n × W)}
    {O : Type} {r : ℚ}

theorem orders_eq (i : Option P.reps.Index) (hc : P.IdentifiesCentre L H i)
    (ho : Nonempty (P.outerAt i ≃ O)) (hk : (U.orders i).kernel = r) :
    U.orders i = ⟨r, ExtensionMark.order L H, Nat.card O⟩ := by
  rw [← hk,U.order_eq _ hc,← Nat.card_congr ho.some,← U.outer_eq]

variable {G' : GlobalKGroup F} {Z' : GlobalCentralTorus G'} {ζ' : Z'.Character}
    {S : Finset (Place F)} {T' : GeometricTests ζ' S} {D' : DistributionBasis ζ' S T'}
    {P' : ProperTransfers.{0,0,0,0} D'} (B : P'.GlobalWeights)

/-- The two representative lists may use different Weil groups. -/
theorem kernel_descent (i : Option P.reps.Index) (j : Option P'.reps.Index)
    (h : ∃ c d, CentreCharacters.Restricts (U.centres c i) (B.centres d j)) :
    (U.orders i).kernel = (B.orders j).kernel := by
  obtain ⟨c,d,h⟩ := h
  rw [U.kernel_eq c,B.kernel_eq d]
  exact CentreCharacters.ratio_eq h

end GlobalWeights
end ProperTransfers
end Langlands.Stabilization.Geometric
