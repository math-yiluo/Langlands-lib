import Langlands.Endoscopy.CoTempered.StarSegmentLines

/-! # Heads and endpoint models for the square of segment deletions -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open GeneralLinear PadicField.TopologicalData AubertLevi
universe u r

namespace StarLinearSegment
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {T : F.TopologicalData}

/-- The exponent of the upper endpoint of a centered segment. At index zero
this gives the negative half twist used for a length-two segment. -/
def exponent (d : ℕ) : ℝ := ((d : ℝ) - 1) / 2

def centered (b : CuspidalDatum.{r,u} T) (d : ℕ) (hd : 0 < d) : Segment.{r,u} T :=
  ⟨b.twist (-exponent d), d, hd⟩

/-- The actual full GL action and both actions extracted by the endpoint
orbits, before any multiplicities are taken. -/
def Sides (Δ : Segment.{r,u} T) {m n : ℕ} :
    letI := T.topology
    SmoothRep.{0,u,max u r} ℂ (GeneralLinear m F.Carrier) →
    SmoothRep.{0,u,max u r} ℂ (GeneralLinear n F.Carrier) →
    SmoothRep.{0,u,max u r} ℂ (GeneralLinear n F.Carrier) → Prop :=
  letI := T.topology
  fun S P Q => Realizes T Δ S ∧ Realizes T (T.singletonSegment Δ.last) P ∧
    Realizes T (T.singletonSegment Δ.base) Q

/-- `X` drops the last member, `Y` drops the first. The two further cuts
give the very same segment, with model `J` if nonempty. -/
def Cuts (b : CuspidalDatum.{r,u} T) (d : ℕ) (hd : 2 ≤ d) {n : ℕ} :
    letI := T.topology
    (GeneralLinear n F.Carrier ≃ₜ* GeneralLinear n F.Carrier) →
    SmoothRep.{0,u,max u r} ℂ (GeneralLinear n F.Carrier) →
    SmoothRep.{0,u,max u r} ℂ (GeneralLinear n F.Carrier) →
    SmoothRep.{0,u,max u r} ℂ (GeneralLinear (n*d) F.Carrier) →
    SmoothRep.{0,u,max u r} ℂ (GeneralLinear (n*(d-1)) F.Carrier) →
    SmoothRep.{0,u,max u r} ℂ (GeneralLinear (n*(d-1)) F.Carrier) →
    Option (SmoothRep.{0,u,max u r} ℂ (GeneralLinear (n*(d-2)) F.Carrier)) → Prop :=
  letI := T.topology
  fun a P Q S X Y J =>
    let Δ := centered b d (by omega)
    let U := Δ.initial (d-1) (by omega)
    let V := Δ.terminal 1 (show 1 < d by omega)
    Sides Δ S P (SmoothRep.pullback a P) ∧
    Sides U X Q (SmoothRep.pullback a P) ∧
    Sides V Y P (SmoothRep.pullback a Q) ∧
    J.elim (d = 2) (fun R => ∃ h : 2 < d,
      let I := centered b (d-2) (by omega)
      U.terminal 1 (show 1 < d-1 by omega) = I ∧
      V.initial (d-2) (by omega) = I ∧
      Sides I R Q (SmoothRep.pullback a Q))

end StarLinearSegment
open StarLinearSegment

/-- Simultaneous choice of all nonempty heads on a fixed cuspidal line,
using the given actions at the two adjacent exponents. -/
def StarSegmentCutsStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} (T : F.TopologicalData),
    letI := T.topology
    ∀ {n : ℕ} (hn : 0 < n) (A : SupercuspidalRep.{u,max u r} (F := F.Carrier) (n := n))
      (c : F.Carrier ≃+* F.Carrier) (hc : Continuous c) (hc' : Continuous c.symm),
    let a := dualAction n c hc hc'
    Nonempty (A.obj.representation.Equiv (SmoothRep.pullback a A.obj).representation) →
    ∀ (d : ℕ) (hd : 2 ≤ d) (P Q : SmoothRep.{0,u,max u r} ℂ (GeneralLinear n F.Carrier)),
    IsDetTwist T.toLocalFieldData P.representation A.obj.representation (exponent d) →
    IsDetTwist T.toLocalFieldData Q.representation A.obj.representation (exponent (d-2)) →
    ∃ S X Y J, Cuts (line T hn A) d hd a P Q S X Y J

end Langlands.Endoscopy.CoTempered
