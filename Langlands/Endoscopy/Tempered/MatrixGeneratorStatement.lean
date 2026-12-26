import Langlands.Endoscopy.Tempered.OrderedGeneratorTrace
import Langlands.Endoscopy.Tempered.ReflectionLiftStatement
import Langlands.Endoscopy.Tempered.EvenParabolicSignStatement

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet CoTempered PacketTable.Transfers
open Langlands.Weil.Local Langlands.LocalFactor CommonClosure NonabelianSystem.DeligneHenniart
open ClassicalTits EvenOrthogonal.MatrixModel InducedLabels
open scoped Classical Langlands.PadicField.CanonicalLocalField ClassicalTits.Even.PadicFull
set_option autoImplicit false
universe u t v k i g r o a l f b d m n

namespace InducedLabels
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {D : B.Transfers.{t,v,k,i,g,r,o,a}}
    (R : D.Operators) {x : Key K} (q : B.Presentation x)
    {p : ℕ} [Fact p.Prime] (F : PadicField.{m} p) {M : ℕ} {δ : F.Carrierˣ}

/-- Identify the Levi section with a full matrix product and place the
kernel of the projection in the unipotent radical of the same flag. -/
def MatrixParabolic (Y : R.linear.Twists q) (e : (B.group x).X ≃* Even.fullPoints M δ)
    (s : EvenOrthogonal.StandardFlag M δ) : Prop :=
  (∀ z : (R.model q).P, (R.model q).project z = 1 → e z.val ∈ Even.fullN s) ∧
  (((s.wing = none ∨ s.cuts.last = M) ∧
    ∃ (ι : (B.group q.residual).X ≃* Even.fullPoints (M - s.cuts.last) δ)
      (α : (s.cuts.Blocks F.Carrier × Even.fullPoints (M - s.cuts.last) δ) →* Even.fullM s),
      (∀ h, h ∈ (B.group q.residual).identity ↔ ι h ∈ Even.special (M - s.cuts.last) δ) ∧
      IsFullBlockLeviProduct F s α ∧
      ReflectionCoordinates R q Y F s.cuts fun z a => ∀ h,
        e ((R.model q).lift (z,h)).val = (α (a,ι h)).val) ∨
   (s.cuts.last ≠ M ∧ Subsingleton (B.group q.residual).X ∧
    ∃ (w : {w : F.Carrier // w ^ 2 = δ.val})
      (α : s.cuts.finish.Blocks F.Carrier →*
        Even.fullM (⟨s.cuts, some w⟩ : EvenOrthogonal.StandardFlag M δ)),
      s.wing = some w ∧ IsFullWingLeviProduct F s.cuts w α ∧
      ReflectionCoordinates R q Y F s.cuts.finish fun z a =>
        e ((R.model q).lift (z,1)).val = (α a).val))

/-- One analytic family per good position, common to all residual classes.
Its integration subgroup lies in a rational unipotent radical. -/
def MatrixIntegrals (e : (B.group x).X ≃* Even.fullPoints M δ) : Prop :=
  ∀ j, B.C.goodType (B.P x).group (q.gl j) →
    let w := (q.reflGen j).2
    ∃ A : WeylKernel (R.lift q w).rep,
      (∃ s : EvenOrthogonal.StandardFlag M δ, ∀ z ∈ A.N', e z ∈ Even.fullN s) ∧
      ∀ c : q.Class, A.Realizes (R.model q).half
        ((R.linear.inducing q c).comp (R.model q).project)
        (fun f => (R.normalized q w c f).val.val)

end InducedLabels

set_option maxHeartbeats 2800000 in
/-- Supply the generator data for the ordered trace comparison from full
Levi coordinates, the radical and the unpaired integral formulas. -/
def MatrixGeneratorStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {D : B.Transfers.{t,v,k,i,g,max g r,o,a}}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} B S}
    {I : OrderedSwap.Reflections B} {R : D.Operators} {x : Key K} {q : B.Presentation x}
    (C : OrderedSwap.Parabolic.{u,t,v,k,i,g,r,o,a,l,f,b,d} I A R q)
    (Y : R.linear.Twists q), Y.θ = C.θ →
    ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{m} p) {M : ℕ} {δ : F.Carrierˣ}
      (L : Type n) [Field L] [CharZero L] [Algebra F.Carrier L],
      (∃ z : L, z ^ 2 = algebraMap F.Carrier L δ) →
      ∀ (e : (B.group x).X ≃* Even.fullPoints M δ),
        (∀ z, z ∈ (B.group x).identity ↔ e z ∈ Even.special M δ) →
        ∀ s, MatrixParabolic R q F Y e s → MatrixIntegrals R q F e →
          OrderedGeneratorData.{u,t,v,k,i,g,r,o,a,l,f,b,d,m,n} R q

end Langlands.Endoscopy.Tempered
