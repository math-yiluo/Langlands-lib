import Langlands.Endoscopy.ECR.SupportedBranching
import Langlands.Endoscopy.ECR.LeviPacket
import Langlands.Endoscopy.ECR.PacketDerivative

/-! # Packet operations from supported distribution identities -/

noncomputable section
namespace Langlands.Endoscopy.ECR.SignOccurrence
open Langlands.Endoscopy.Parameter Packet Packet.BlockProjection
open Langlands.LocalFactor CommonClosure
open scoped Classical
universe u v w i l g r o
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{l} p} {E : Extension F}
    {C : Catalog.{u,v,w}} {s : QuadraticWeilLift F E}
    {R : WeilCatalog C s} {S : Spectrum.{u,v,w,g,r} C}
    {X : SignOccurrence.{u,v,w,i,l,g,r,o} R S} {keep : Finset X.param.I} {a : X.param.I → ℕ}

/-- One positive-exponent derivative at the selected block. -/
def SingleChange (X : SignOccurrence R S) (j : X.param.I) (keep : Finset X.param.I)
    (a : X.param.I → ℕ) : Prop :=
  (2 < X.length j ∧ keep = Finset.univ ∧ a = X.lower j) ∨
  (X.length j = 2 ∧ keep = Finset.univ.erase j ∧ a = X.length)

namespace SingleChange
variable {j : X.param.I}

theorem parity (h : X.SingleChange j keep a) (k : X.param.I) :
    (a k : ZMod 2) = X.length k := by
  rcases h with ⟨hj,_,rfl⟩ | ⟨_,_,rfl⟩
  · by_cases hk : k = j
    · subst k
      simp [lower, Nat.cast_sub hj.le, show (2 : ZMod 2) = 0 by decide]
    · simp [lower, hk]
  · rfl

theorem missing (h : X.SingleChange j keep a) {k : X.param.I} (hk : k ∉ keep) :
    X.length k = 2 := by
  rcases h with ⟨_,rfl,_⟩ | ⟨hj,rfl,_⟩
  · exact (hk (Finset.mem_univ _)).elim
  · have : k = j := by simpa using hk
    exact this.symm ▸ hj

end SingleChange

namespace BlockChange
variable (B : X.BlockChange keep a)

theorem lDim (j : B.param.I) : C.lDim (B.param.block j) = C.lDim (X.param.block (B.f j)) := by
  obtain ⟨e⟩ := (B.blocks.good j).equiv_of_base_eq (X.blocks.good (B.f j)) (B.base j)
  let f : (Fin (C.lDim (B.param.block j)) → ℂ) ≃ₗ[ℂ]
      (Fin (C.lDim (X.param.block (B.f j))) → ℂ) := e.toLinearEquiv
  simpa using f.finrank_eq

/-- Shortening by two leaves dimension parity unchanged. A deleted block
of length two has even dimension. -/
theorem det {j : X.param.I} (h : X.SingleChange j keep a) (x : A X.param.I) :
    B.param.family.det (project B.f x) = X.param.family.det x := by
  have gen {I : Type i} [Fintype I] (H : GoodFamily I) (k : I) :
      H.det (e k) = (H.dim k : ZMod 2) := by simp [GoodFamily.det, dimParity, e]
  have he (k : X.param.I) : B.param.family.det (project B.f (e k)) = X.param.family.det (e k) := by
    by_cases hk : k ∈ Set.range B.f
    · obtain ⟨i,rfl⟩ := hk
      rw [project_e, gen, gen]
      change (↑(C.lDim (B.param.block i) * C.arthurDim (B.param.block i)) : ZMod 2) =
        ↑(C.lDim (X.param.block (B.f i)) * X.length (B.f i))
      rw [B.lDim, B.length, Nat.cast_mul, Nat.cast_mul, h.parity]
    · rw [project_missing B.f hk, map_zero, gen]
      have hl := h.missing (mt (B.range_iff k).mpr hk)
      change 0 = (↑(C.lDim (X.param.block k) * X.length k) : ZMod 2)
      rw [hl, Nat.cast_mul, Nat.cast_ofNat, show (2 : ZMod 2) = 0 by decide, mul_zero]
  have hx : x = ∑ k, x k • e k := by funext k; simp [Finset.sum_apply, e]
  rw [hx]
  simp only [map_sum, map_smul, he]

end BlockChange

/-- A supported character comparison suffices to instantiate the packet
identity for a single derivative of a discrete member. -/
def PacketDerivative.ofSupported (hd : X.Discrete) (B : X.BlockChange keep a)
    {j : X.param.I} (h : X.SingleChange j keep a)
    (M : Spectrum.PacketAt.{u,v,w,i,g,r,o} S B.param)
    (sign : S.Irr B.param.group → ℂ) (D : S.Irr X.param.group → S.Irr B.param.group →₀ ℂ)
    (hs : Function.Injective X.old.pairing) (hm : Function.Bijective M.pairing)
    (hi : LinearIndependent ℂ (S.theta B.param.group))
    (ht : C.kind B.param.group = .evenO → S.TwistComparison X.old M D)
    (hc : S.SupportedIdentity X.old M (project B.f) D) : X.PacketDerivative keep a where
  discrete := hd
  change := B
  packet := M
  sign := sign
  D := D
  source := hs
  target := hm
  identity := hc.branching ht (B.det h) hi _ (B.respects hd).quotient_mkQ

/-- Pair deletion uses the component inclusion in the opposite direction. -/
def LeviPacket.ofSupported (B : X.LeviDeletion keep)
    (L : Spectrum.PacketAt.{u,v,w,i,g,r,o} S B.param)
    (sign : S.Irr B.param.group → ℂ) (I : S.Irr B.param.group → S.Irr X.param.group →₀ ℂ)
    (hs : Function.Injective L.pairing) (hm : X.old.MultiplicityFree)
    (hi : LinearIndependent ℂ (S.theta X.param.group))
    (ht : C.kind X.param.group = .evenO → S.TwistComparison L X.old I)
    (hc : S.SupportedIdentity L X.old (pad B.f) I) : X.LeviPacket keep where
  deletion := B
  packet := L
  sign := sign
  induce := I
  separated := hs
  ambient := hm
  identity := hc.branching ht B.det hi _ B.induces.inclusion_mkQ

end Langlands.Endoscopy.ECR.SignOccurrence
