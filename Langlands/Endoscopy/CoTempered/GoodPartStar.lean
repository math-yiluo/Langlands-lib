import Langlands.Endoscopy.CoTempered.GoodPartCoordinates
import Langlands.Endoscopy.CoTempered.HighlyNonTemperedStar
import Langlands.Endoscopy.CoTempered.OneBlock
import Langlands.Endoscopy.CoTempered.PairedExtension

/-! # Realizing the smaller scalar equation on the two actual inductions -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne Filter _root_.Topology
open scoped Classical

universe u g r i o t v k a l

/-- Use the new inducing dimension and parameters with the original GL factor,
additive character and measure. -/
def GoodPartCoordinates.factors {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,r,o} K} {y z : Key K}
    {F : StarFactors.{u}} {base : V ≃ₜ* localWeilGroup F.F} {q : B.Presentation y}
    (C : GoodPartCoordinates F base q z)
    (φ : LRep nonarchimedean (weilSubgroup F.F F.E) q.residual.G.degree) : StarFactors.{u} :=
  { F with n := q.residual.G.degree, ψ₀ := C.ψ₀, φπ₀ := φ }

/-- Equality of section models after the packet occurrence has been chosen. -/
structure StarInductionModels {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,r,o} K} {y z : Key K}
    {q : B.Presentation y} {X : StarData.{u,g,r,i,o}} (U : StarKeyData X B q)
    {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B} (R : J.Operators)
    (c : (B.packet z).Occ) {Λ : Type l} (S : StandardModules.{g,r,l} Λ)
    (m : HalfMultisegment Λ) : Prop where
  binary : ∃ h, HEq X.I (PairedExtension.ind (R.blockModel q U.one U.j)
    (R.blockRep q U.j ((B.packet q.residual).toSupport U.inducingOcc)) h)
  standard : ∃ L : S.Induced (B.group y) (B.group z) m,
    Antitone (fun j => (L.seg j).mid) ∧ ∃ h,
      HEq X.std (PairedExtension.ind L.model (S.inducing L.seg ((B.packet z).label c)) h)
  hnt : ∀ (ρ : Λ) (m₀ : HalfMultisegment Λ) {K₀ : LocalGroup.{g}} (τ₀ : K₀.Irr.{g,r}),
    m = m₀.hnt ρ X.factors.a X.factors.b →
    S.IsStandardModule ((B.packet q.residual).label U.inducingOcc) m₀ τ₀ →
    S.HNTTempered ρ X.factors.a X.factors.b τ₀ ((B.packet z).label c) →
    ∃ H : HNTRealization X S ρ, H.m₀ = m₀ ∧ H.K₀ = K₀ ∧ HEq H.τ₀ τ₀

/-- Construct the new `StarData` and its packet realization, retaining both
inducing models. Equality of the factor germs transfers the equation. -/
def GoodPartStarStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x y : Key K} {p : B.Presentation x}
    {q : B.Presentation y} {D : StarData.{u,g,r,i,o}} (T : StarKeyData D B p),
    BlockTraceCatalog B → GoodPart p q → ∀ z : Key K, y.G.SameFamily z.G → z.G.Tempered z.ψ →
    ∀ (C : GoodPartCoordinates D.factors T.base q z)
      (φ : LRep nonarchimedean (weilSubgroup D.factors.F D.factors.E) q.residual.G.degree)
      {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B} (R : J.Operators) {M : q.Counts},
    R.Splitting q M → ∀ (s : M.Occ) (c : (B.packet z).Occ),
    SamePairing B x y T.ambientOcc (M.matchOcc s) →
    (Odd D.b → SamePairing B T.τ z T.residualOcc c) →
    ∀ {Λ : Type l} (S : StandardModules.{g,r,l} Λ) (m : HalfMultisegment Λ),
    S.IsStandardModule (M.label _ s.2) m ((B.packet z).label c) →
    ∃ (X : StarData.{u,g,r,i,o}) (U : StarKeyData X B q),
      X.factors = C.factors φ ∧ U.ambientOcc = M.matchOcc s ∧ U.inducingOcc = s.1 ∧
      U.τ = z ∧ HEq U.residualOcc c ∧ U.j = C.j ∧ HEq X.eτ C.eτ ∧ HEq U.base T.base ∧
      StarInductionModels U R c S m ∧
      D.ambientValue = X.ambientValue ∧ (Odd D.b → D.residualValue = X.residualValue) ∧
      (D.factors.ratio =ᶠ[𝓝[≠] 0] (C.factors φ).ratio → (D.Equation ↔ X.Equation))

end Langlands.Endoscopy.CoTempered
