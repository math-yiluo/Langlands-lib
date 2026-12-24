import Langlands.Endoscopy.CoTempered.StarFactorDiagrams
import Langlands.Endoscopy.CoTempered.StarDistributionDescent

/-! # Recursive Jacquet diagrams from distributional transfer -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Packet ECR ECR.DerivativeRank ECR.Spectrum
open scoped Classical
universe u v w i g r o t z
variable {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C}

namespace StarDistributionFactors

/-- Ordinary transfer in the space of functions on tests. Only the starting
pair must be realized in the ambient spectrum. The final test formula may be
checked on any spectral vector representing the final pair. -/
structure Transfer {P Q : ECR.Parameter.{u,v,w,i} C}
    (L : PacketAt.{u,v,w,i,g,r,o} S P) (M : PacketAt.{u,v,w,i,g,r,o} S Q) {U : Type t}
    (F : Module.End ℕ (U →₀ ℕ)) (s : S.Irr P.group ↪ U) (a : S.Irr Q.group ↪ U)
    (copies : Finset P.I) (x : A P.I) (y : A Q.I)
    (left right : StarJacquetFactor.{u,v,w,i,g,r,o,t,z} S) where
  negative : left.copies.card = (copies.filter fun j => x j ≠ 0).card
  positive : right.copies.card = (copies.filter fun j => x j = 0).card
  R : Type t
  eval : R → (U →₀ ℂ) →ₗ[ℂ] ℂ
  separates : Function.Injective (LinearMap.pi eval)
  pair : R → left.A.stable →ₗ[ℂ] right.A.stable →ₗ[ℂ] ℂ
  descent : StarDistributionDescent.Descent (X := ↥left.A.stable) (Y := ↥right.A.stable)
    ((complexEnd left.F).restrict left.A.invariant)
    ((complexEnd right.F).restrict right.A.invariant) (complexEnd F) eval pair
  source : ∀ j, pair j ⟨packet left.src left.L, left.start⟩ ⟨packet right.src right.L, right.start⟩ =
    eval j (∑ i, L.pairing i (P.family.centralRelations.mkQ x) • Finsupp.single (s (L.label i)) 1)
  target : ∀ v, (∀ j, pair j ⟨packet left.tgt left.M, left.finish⟩
    ⟨packet right.tgt right.M, right.finish⟩ = eval j v) →
    ∀ f, S.Support Q (y + Q.sArthur) f →
      S.realize Q.group (Finsupp.lcomapDomain (R := ℂ) a a.injective v) f =
        (↑(C.kind Q.group).index : ℂ) * S.distribution Q M (y + Q.sArthur) f

variable (B : StarJacquetFactor.{u,v,w,i,g,r,o,t,z} S)
/-- These hypotheses are used only for factors of order greater than one. -/
structure Step (Z : Set (StarJacquetFactor.{u,v,w,i,g,r,o,t,z} S)) : Prop where
  induce : ∃ G, CuspidalDerivative B.F G
  sourceSimple : B.L.MultiplicityFree
  distinct : Function.Injective B.L.pairing
  independent : LinearIndependent ℂ (S.theta B.Q.group)
  twist : C.kind B.Q.group = .evenO → Nonempty (S.TwistComparison B.L B.M B.D)
  split : ∀ x : Packet.A B.P.I, (B.copies.filter fun j => x j ≠ 0).card = 1 →
    ∃ y, B.Q.family.det y = B.P.family.det x ∧ ∃ n ∈ Z, ∃ m ∈ Z,
      Nonempty (Transfer B.L B.M B.F B.src B.tgt B.copies x y n m)

end StarDistributionFactors

open StarDistributionFactors

/-- Simultaneous finite descent and the two endpoint calculations suffice for
normalization of the twisted scalars and the ordinary recursive diagrams. -/
def StarDistributionFactorsStatement : Prop :=
  StarDistributionDescentStatement.{t,t,t,t} →
  StarDerivativeBoundStatement.{t,r,i,o} → StarSplitDerivativeStatement.{t,r,r,i,i,o,o} →
  ∀ {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C}
    (Z : Set (StarJacquetFactor.{u,v,w,i,g,r,o,t,z} S)),
    (∀ B ∈ Z, 1 < B.copies.card → StarDistributionFactors.Step B Z) →
    (∀ B ∈ Z, B.Valid) ∧
    ∃ T : Set (ScalarDatum.{u,v,w,i,g,r,o} S), ScalarDatum.Recursion T ∧
    ∀ {P Q : ECR.Parameter.{u,v,w,i} C} (L : PacketAt.{u,v,w,i,g,r,o} S P)
      (M : PacketAt.{u,v,w,i,g,r,o} S Q) {U : Type t} (F : Module.End ℕ (U →₀ ℕ))
      (s : S.Irr P.group ↪ U) (a : S.Irr Q.group ↪ U) (copies : Finset P.I)
      (x : A P.I) (y : A Q.I),
      (∃ n ∈ Z, ∃ m ∈ Z, Nonempty (Transfer L M F s a copies x y n m)) →
      ∃ n ∈ T, ∃ m ∈ T, Nonempty (S.JacquetDiagram.{u,v,w,i,g,r,o,t,i} L M
        (coeff F copies.card s a) copies x y n m)

end Langlands.Endoscopy.CoTempered
