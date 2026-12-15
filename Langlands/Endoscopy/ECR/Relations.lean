import Langlands.Endoscopy.ECR.Distribution

/-! # Distributional character relations of AGIKMS §1.6 -/

noncomputable section
namespace Langlands.Endoscopy.ECR
open Packet

universe u v w i g r t a p n o

variable {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C}
    {P : Parameter.{u,v,w,i} C}

/-- Twisted GL test space, extended character and matching with the connected group.
The embedding is the fixed principal datum for this comparison. -/
structure Principal (S : Spectrum.{u,v,w,g,r} C) (P : Parameter.{u,v,w,i} C) where
  Coset : Type t
  test : (Coset → ℂ) → Prop
  extendedTheta : {f : Coset → ℂ // test f} → ℂ
  Embedding : Type a
  principal : Embedding
  matching : Embedding → {f : Coset → ℂ // test f} → S.ConnectedTest P.group → Prop

/-- ECR1 for the supplied packet and principal data. -/
def ECR1Statement (packet : S.PacketAt P) (L : Principal S P) : Prop :=
  ∀ f h, L.matching L.principal f h → L.extendedTheta f = S.connectedValue P packet h

/-- Embeddings for the ordered pair of admissible characters and the corresponding
Whittaker-normalized orbital integral matching relation. -/
structure Transfer (S : Spectrum.{u,v,w,g,r} C) where
  Embedding : C.G → C.G → C.G → Type a
  induced : ∀ G H K, (C.U →* ℂˣ) → (C.U →* ℂˣ) → Embedding G H K → Prop
  matching : ∀ G H K, Embedding G H K → S.Test G → (S.Point H × S.Point K → ℂ) → Prop

/-- Fixed ECR2 choices including the packets for the two twisted parameters. -/
structure Endoscopic (S : Spectrum.{u,v,w,g,r} C) (P : Parameter.{u,v,w,i} C) (s : A P.I) where
  split : P.Split s
  posPacket : Spectrum.PacketAt.{u,v,w,i,g,r,p} S split.pos.param
  negPacket : Spectrum.PacketAt.{u,v,w,i,g,r,n} S split.neg.param
  transfer : Transfer.{u,v,w,g,r,a} S
  xi : transfer.Embedding P.group split.pos.param.group split.neg.param.group
  induced : transfer.induced _ _ _ split.pos.eta split.neg.eta xi

namespace Endoscopic
variable {s : A P.I} (D : Endoscopic S P s)

/-- Ordered connected tests on the two factors. -/
abbrev Tests :=
  S.ConnectedTest D.split.pos.param.group × S.ConnectedTest D.split.neg.param.group

/-- The value of the proposed endoscopic distribution for this pair of tests. -/
def value (h : D.Tests) : ℂ :=
  S.connectedValue D.split.pos.param D.posPacket h.1 *
  S.connectedValue D.split.neg.param D.negPacket h.2

/-- Matching with the tensor for the chosen embedding. -/
def Matches (f : S.Test P.group) (h : D.Tests) : Prop :=
  D.transfer.matching _ _ _ D.xi f (S.tensor h.1 h.2)

end Endoscopic

/-- ECR2 at fixed admissible data, for every allowed full test and every matching pair. -/
def ECR2Statement {s : A P.I} (packet : S.PacketAt P) (D : Endoscopic S P s) : Prop :=
  ∀ f, S.Support P s f → ∀ h, D.Matches f h → D.value h = S.distribution P packet s f

/-- The product is independent of the chosen matching pair for the same full test. -/
def IndependenceStatement {s : A P.I} (D : Endoscopic S P s) : Prop :=
  ∀ f, S.Support P s f → ∀ h k, D.Matches f h → D.Matches f k → D.value h = D.value k

/-- Formal consequence of ECR2 alone, uniform in all inputs. -/
def IndependenceOfECR2Statement : Prop :=
  ∀ {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C} {P : Parameter.{u,v,w,i} C}
    {s : A P.I} (packet : Spectrum.PacketAt.{u,v,w,i,g,r,o} S P)
    (D : Endoscopic.{u,v,w,i,g,r,a,p,n} S P s),
    ECR2Statement packet D → IndependenceStatement D

end Langlands.Endoscopy.ECR
