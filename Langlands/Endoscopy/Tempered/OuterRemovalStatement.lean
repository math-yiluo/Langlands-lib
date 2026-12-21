import Langlands.Endoscopy.Tempered.PacketReturnStatement
import Langlands.Endoscopy.Tempered.TableWeakStatement
import Langlands.Endoscopy.Tempered.OuterPairingStatement
import Langlands.Endoscopy.Outer.WhittakerTraceStatement

/-! # Normalization on the other component of the even orthogonal group -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet Whittaker

universe u v w i g r o a

namespace TablePlace
variable (P : TablePlace.{u,v,w,i,g,r,o,a})

/-- The packet occurrences identify the irreducible summands, without assigning
eigenvalues to them. The normalization is on the whole Whittaker space of
each induction. Its dimension is counted once per inducing occurrence. -/
def OuterData : Prop :=
  let s := P.p.component P.z + (P.B.P P.x).sArthur
  P.B.C.kind (P.B.P P.x).group = .evenO ∧ s ∉ (P.B.P P.x).family.plus ∧
  (∃ N, Nonempty (P.R.Splitting P.p N)) ∧
  ∃ (ε : (P.B.group P.x).X) (U : Subgroup (P.B.group P.x).X) (χ : U →* ℂˣ),
    ε ∉ (P.B.group P.x).identity ∧ ε ^ 2 = 1 ∧
    DetectsOuterGeneric P.B P.x P.D s ε U χ ∧
    (∀ j, Outer.AtMostOne U χ (packetRep P.B P.x j)) ∧
    (∀ (c : P.p.Class) (ℓ : functionals U χ (P.R.ind P.p c)) y,
      ℓ.val (P.R.selfMap P.p P.z c (P.R.ind P.p c ε y)) = ℓ.val y) ∧
    (∑ j : (P.B.packet P.p.residual).Occ,
      Module.finrank ℂ (functionals U χ
        (P.R.ind P.p ((P.B.packet P.p.residual).toSupport j)))) = 2

end TablePlace

/-- Nonvanishing on a supported match and removal of any common scalar
on the indicated component, conditional on the outer local data. -/
def OuterRemovalStatement : Prop :=
  ∀ (P : TablePlace.{u,v,w,i,g,r,o,a}), P.OuterData →
    let s := P.p.component P.z + (P.B.P P.x).sArthur
    (∃ f, P.B.S.Support (P.B.P P.x) s f ∧
      (∃ h, (P.D.E P.x s).Matches f h) ∧ P.R.value P.p P.z f ≠ 0) ∧
    ∀ e : ℂ, (∀ f, P.B.S.Support (P.B.P P.x) s f →
      ∀ h, (P.D.E P.x s).Matches f h →
        (P.D.E P.x s).value h = e * P.R.value P.p P.z f) →
      e = 1 ∧ InducedLabels.Supported P.R P.p P.z

end Langlands.Endoscopy.Tempered
