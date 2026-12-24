import Langlands.Endoscopy.CoTempered.StarFactorDiagrams
import Langlands.Endoscopy.CoTempered.StarTransferTests
import Langlands.Endoscopy.ECR.Relations

/-! # Obtaining the ordinary Jacquet transfer from matching tensor tests -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Packet ECR ECR.DerivativeRank ECR.Spectrum
open scoped Classical
universe u v w i g r o t z b a
variable {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C}

namespace StarOrdinaryTransfer
variable {U : Type t} {P : ECR.Parameter.{u,v,w,i} C}

/-- Full test evaluation in one rank of the ambient spectrum. -/
def test (S : Spectrum.{u,v,w,g,r} C) {H : C.G} (s : S.Irr H ↪ U) (f : S.Test H) :
    (U →₀ ℂ) →ₗ[ℂ] ℂ :=
  (LinearMap.proj f).comp ((S.realize H).comp (Finsupp.lcomapDomain s s.injective))

/-- Include a formal character from one rank in the common space. -/
def includeRank {I : Type*} (s : I ↪ U) : (I →₀ ℂ) →ₗ[ℂ] (U →₀ ℂ) :=
  Finsupp.linearCombination ℂ (fun p => Finsupp.single (s p) 1)

variable {X Y : Type t} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    {F : Module.End ℂ X} {G : Module.End ℂ Y} {J : Module.End ℂ (U →₀ ℂ)}
    (A₀ : StarTransferTests.{t,t,t,b} F G J)

/-- A finite expansion into tests matching individual tensors for the given
embedding. The factor value is the normalized product of connected evaluations. -/
def Matched (x : A P.I) (D : Endoscopic.{u,v,w,i,g,r,a,o,o} S P (x + P.sArthur))
    (s : S.Irr P.group ↪ U) (l : X) (m : Y) : Prop :=
  ∀ f, S.Support P (x + P.sArthur) f →
    ∃ (n : ℕ) (c : Fin n → ℂ) (q : Fin n → A₀.R) (k : Fin n → S.Test P.group)
      (h : Fin n → D.Tests),
      (∀ π, S.theta P.group π f = ∑ j, c j * S.theta P.group π (k j)) ∧
      ∀ j, S.Support P (x + P.sArthur) (k j) ∧ D.Matches (k j) (h j) ∧
        A₀.eval (q j) = test S s (k j) ∧
        A₀.pair (q j) l m = (↑(C.kind P.group).index : ℂ) * D.value (h j)

/-- A test either factors through the source rank or kills that rank and
has zero product evaluation on the chosen input. -/
def Graded {H : C.G} (s : S.Irr H ↪ U) (l : X) (m : Y) : Prop :=
  ∀ j, (∃ f, A₀.eval j = test S s f) ∨
    ((∀ v, A₀.eval j (includeRank s v) = 0) ∧ A₀.pair j l m = 0)

/-- Matching with zero on the complementary component of a full even
orthogonal source. Finite linear combinations of such tests are allowed. -/
def Other (x : A P.I) (s : S.Irr P.group ↪ U) (l : X) (m : Y) : Prop :=
  C.kind P.group = .evenO → ∀ f, S.OnComponent (P.family.det x + 1) f →
    ∃ (n : ℕ) (c : Fin n → ℂ) (q : Fin n → A₀.R),
      (∀ v, test S s f v = ∑ j, c j * A₀.eval (q j) v) ∧ ∀ j, A₀.pair (q j) l m = 0

end StarOrdinaryTransfer

open StarOrdinaryTransfer

/-- Reduction of the ordinary transfer input to matching tests at both ends,
interpolation and descent. -/
def StarOrdinaryTransferStatement : Prop :=
  StarTransferTestsStatement.{t,t,t,b} →
  ∀ {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C} {P Q : ECR.Parameter.{u,v,w,i} C}
    {L : PacketAt.{u,v,w,i,g,r,o} S P} {M : PacketAt.{u,v,w,i,g,r,o} S Q} {U : Type t}
    (F : Module.End ℕ (U →₀ ℕ)) (s : S.Irr P.group ↪ U) (d : S.Irr Q.group ↪ U)
    (copies : Finset P.I) (x : A P.I) (y : A Q.I)
    (n m : StarJacquetFactor.{u,v,w,i,g,r,o,t,z} S)
    (A₀ : StarTransferTests.{t,t,t,b} (X := ↥n.A.stable) (Y := ↥m.A.stable)
      ((complexEnd n.F).restrict n.A.invariant) ((complexEnd m.F).restrict m.A.invariant)
      (complexEnd F))
    (D : Endoscopic.{u,v,w,i,g,r,a,o,o} S P (x + P.sArthur))
    (E : Endoscopic.{u,v,w,i,g,r,a,o,o} S Q (y + Q.sArthur)),
    n.copies.card = (copies.filter fun j => x j ≠ 0).card →
    m.copies.card = (copies.filter fun j => x j = 0).card →
    ECR2Statement L D → ECR2Statement M E →
    let l₀ : n.A.stable := ⟨packet n.src n.L, n.start⟩
    let r₀ : m.A.stable := ⟨packet m.src m.L, m.start⟩
    let l₁ : n.A.stable := ⟨packet n.tgt n.M, n.finish⟩
    let r₁ : m.A.stable := ⟨packet m.tgt m.M, m.finish⟩
    Graded A₀ (S := S) s l₀ r₀ → Other A₀ (S := S) (P := P) x s l₀ r₀ →
    Matched A₀ x D s l₀ r₀ → Matched A₀ y E d l₁ r₁ →
    Nonempty (StarJacquetTransfer L M F s d copies x y n m)

end Langlands.Endoscopy.CoTempered
