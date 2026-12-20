import Langlands.Endoscopy.CoTempered.RationalTransportProof
import Langlands.Endoscopy.CoTempered.StarRealization
import Langlands.LocalField.PadicBridge

/-! # The inducing action in the scalar equation -/

noncomputable section
set_option maxHeartbeats 1600000
open scoped Classical Langlands.PadicField.CanonicalLocalField
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet
open Langlands.LocalFactor.CommonClosure

universe u v i o w t k r

/-- In the packet coordinates for the scalar equation the inducing action is
the actual model of the occurrence at the residual key. -/
theorem StarKeyData.inducing_rep {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,u,r,o} K}
    {x : Key K} {p : B.Presentation x} {D : StarData.{u,u,r,i,o}}
    (T : StarKeyData D B p) :
    HEq D.π₀ ((B.group p.residual).model ((B.packet p.residual).label T.inducingOcc)) := by
  have h : ∀ a b : StarMember.{u,r,i,o}, a = b → HEq a.rep b.rep := by
    rintro a _ rfl
    rfl
  exact h _ _ T.inducing

/-- Both occurrence comparisons apply directly to the inducing action, using
the field and extension in the scalar factors with their canonical topologies. -/
theorem StarData.inducing_occurs (D : StarData.{u,u,r,i,o}) :
    letI : TopologicalSpace D.factors.E.field := (fieldData D.factors.F D.factors.E).topology
    ∀ (C : ClassicalParabolics D.factors.E.field D.G₀)
      (A : C.RationalRealization D.factors.F.Carrier)
      (P : Subgroup D.G₀) (h : Maximal (fun Q => Q ∈ C.parabolic ∧ Q ≠ ⊤) P),
      let L := C.levi P h
      let R := A.data P h
      ∀ (ρ : SmoothRep.{0,u,r} ℂ (GeneralLinear L.k D.factors.E.field))
        (σ : SmoothRep.{0,u,r} ℂ L.H),
        (L.Occurs D.π₀ ρ σ ↔ R.PointOccurs D.π₀ ρ σ) ∧
        (L.Occurs D.π₀ ρ σ ↔ R.StandardOccurs D.π₀ ρ σ) := by
  let : TopologicalSpace D.factors.E.field := (fieldData D.factors.F D.factors.E).topology
  intro C A P h L R ρ σ
  exact ⟨R.occurs_point_iff D.π₀ ρ σ, R.occurs_standard_iff D.π₀ ρ σ⟩

/-- At the carrier universe of the rational alternating operator the residual
packet model admits a standard cuspidal series in every rational chart. -/
theorem StarData.inducing_inSeries (D : StarData.{u,u,max (u+1) r,i,o})
    (A : RationalRealization D.factors.F.Carrier D.G₀) : ∃ I, A.InSeries I D.π₀ :=
  A.exists_inSeries D.π₀ (D.inducing.packet.label D.inducing.occ).val.exists_eq.choose_spec.choose

end Langlands.Endoscopy.CoTempered
