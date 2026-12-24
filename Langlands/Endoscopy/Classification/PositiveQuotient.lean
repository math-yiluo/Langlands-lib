import Langlands.Endoscopy.Classification.PositiveInduction
import Langlands.Representation.LanglandsClassification.LanglandsClassificationProof
import Langlands.Representation.Classification.CanonicalConstituents
import Langlands.Representation.Classification.Segments
import Langlands.Representation.CuspidalSupport.AssociationReduction
import Langlands.Representation.CuspidalSupport.GroupTransport
import Langlands.Representation.Smooth.Admissibility.EquivalenceProof

/-! # Ordinary Langlands quotients in positive coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
universe u v w i g r o b
open scoped Classical

section Standard
open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped _root_.CategoryTheory.MonObj
open GroupScheme Aubert.General Aubert.General.RepresentedParabolic
open Langlands.Classification

variable {X Y : Type g} [Group X] [Group Y]
    {V U : Type r} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]

/-- The common kernel property survives a change of group coordinates. -/
theorem head_pullback {ρ : Representation ℂ X V} {π : Representation ℂ X U}
    (h : IsIrreducibleHead ρ π) (e : Y ≃* X) :
    IsIrreducibleHead (ρ.comp e.toMonoidHom) (π.comp e.toMonoidHom) := by
  obtain ⟨hi,q,hq,hu⟩ := h
  refine ⟨(CuspidalSupport.isIrreducible_comp_mulEquiv_iff π e).mpr hi,
    ⟨q.toLinearMap, fun y => q.isIntertwining' (e y)⟩, hq, ?_⟩
  intro Z _ _ τ hτ f hf
  let f' : ρ.IntertwiningMap (τ.comp e.symm.toMonoidHom) :=
    ⟨f.toLinearMap, fun x => by
      simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        MulEquiv.apply_symm_apply] using f.isIntertwining' (e.symm x)⟩
  exact hu Z _ ((CuspidalSupport.isIrreducible_comp_mulEquiv_iff τ e.symm).mpr hτ) f' hf

variable [TopologicalSpace X]

/-- A smooth model given in rational coordinates by standard induction from
a tempered representation and an unramified twist in the open chamber. -/
def RationalStandard (τ : SmoothRep.{0,g,max g r} ℂ X) : Prop :=
  ∃ (k : Type g) (_ : Field k) (_ : ValuativeRel k) (_ : TopologicalSpace k)
      (_ : IsNonarchimedeanLocalField k) (_ : T2Space k)
      (G : GroupScheme (Spec (CommRingCat.of k))) (hG : IsConnectedReductive G),
      haveI := hG.isAffineHom
      letI : TopologicalSpace (rationalPoints G) := RationalPointFamily.pointTopology
      ∃ (_ : LocallyCompactSpace (rationalPoints G)) (_ : NonarchimedeanGroup (rationalPoints G))
        (c : rationalPoints G ≃ₜ* X)
        (T : CommGroupScheme (Spec (CommRingCat.of k))) (i : T.toGrp ⟶ G)
        (_ : Mono i.hom.hom.left) (ν : cocharacterLattice T) (D : RelativeRootReflectionData i)
        (P M U : GroupScheme (Spec (CommRingCat.of k)))
        (A : CommGroupScheme (Spec (CommRingCat.of k)))
        (p : P ⟶ G) (l : M ⟶ P) (s : U ⟶ P) (a : A.toGrp ⟶ M)
        (hp : IsParabolicSubgroup p) (hl : IsRationalLeviSubgroup l)
        (hs : LeviSubgroup.IsGeometricUnipotentRadical s)
        (hm : IsIso (subgroupMultiplication l s)) (ha : IsSplitComponent a)
        (J : Set (characterLattice T)) (f : A ⟶ T)
        (σ : letI := leviPointTopology l hl; SmoothRep.{0,g,max g r} ℂ (rationalPoints M))
        (ψ : leviUnramifiedCharacters l hl),
        IsLanglandsTriplet i ν D p l a hp hl ha J f σ ψ ∧
        letI : TopologicalSpace (rationalPoints M) := leviPointTopology l hl
        haveI : NonarchimedeanGroup (rationalPoints M) := leviPoints_nonarchimedeanGroup p l hp hl
        let I := (leviInductionFunctor p l s hp hs hl hm).obj
          (σ.twist ψ.val.toMonoidHom (Plancherel.unramifiedCharacter_isOpen_ker _ ψ))
        Nonempty (Representation.Equiv (I.representation.comp c.symm.toMonoidHom) τ.representation)

theorem RationalStandard.quotient {τ : SmoothRep.{0,g,max g r} ℂ X}
    (h : RationalStandard τ) :
    IsIrreducibleHead τ.representation τ.headQuotient.representation ∧
      τ.headQuotient.IsAdmissible := by
  obtain ⟨k, _, _, _, _, _, G, hG, hd⟩ := h
  · have := hG.isAffineHom
    let _ : TopologicalSpace (rationalPoints G) := RationalPointFamily.pointTopology
    obtain ⟨_, _, c, T, i, _, ν, D, P, M, U, A, p, l, s, a, hp, hl, hs, hm, ha,
      J, f, σ, ψ, hσ, ⟨e⟩⟩ := hd
    obtain ⟨π,hπ⟩ := langlandsClassification.{g,max g r}.1 k G hG T i ν D P M U A
      p l s a hp hl hs hm ha J f σ ψ hσ
    have hq := IsIrreducibleHead.of_equiv e (head_pullback hπ c.symm.toMulEquiv)
    refine ⟨hq.isIrreducibleHead_head, ?_⟩
    obtain ⟨u⟩ := hq.nonempty_headEquiv
    exact isAdmissible_of_equiv u.symm
      (isAdmissible_comp_continuousMulEquiv π.representation c.symm
        (CuspidalSupport.rationalPointsIrreducibleAdmissible k G hG π hπ.1))

/-- In particular, a known outer transport of standard modules induces the
same transport of their irreducible heads. -/
theorem RationalStandard.compare [TopologicalSpace Y]
    {τ : SmoothRep.{0,g,max g r} ℂ X} {σ : SmoothRep.{0,g,max g r} ℂ Y}
    (h : RationalStandard τ) (e : Y ≃ₜ* X)
    (u : Representation.Equiv (τ.representation.comp e.toMonoidHom) σ.representation) :
    Nonempty (Representation.Equiv σ.headQuotient.representation
      (τ.headQuotient.representation.comp e.toMonoidHom)) :=
  (IsIrreducibleHead.of_equiv u (head_pullback h.quotient.1 e.toMulEquiv)).nonempty_headEquiv

end Standard

namespace PositivePresentation
open Parameter PrincipalCuts

variable {W : Type u} [Group W] [TopologicalSpace W]
    {ℓ : ℕ} [Fact ℓ.Prime] {F : PadicField.{g} ℓ}
    {G : Index (Quadratic W)} [IsTopologicalGroup G.Weil] {ν : WeilNorm G.Weil}
    {B : PacketTable.{u,v,w,i,g,r,o} G.extension} {T : B.GeneralLinear}
    {φ : G.LanglandsParam} {p : PositivePresentation B ν (G.langlandsInclusion φ)}
    {H : Type b} [AddCommGroup H] {q : H →+ (B.P p.residual).family.Full}
    (R : B.InducingRow p.residual q) (E : T.FieldCharts F) (P : p.PositiveParabolic T)

/-- A rational standard module presentation at each residual occurrence. -/
def StandardCharts : Prop := ∀ j : R.I, RationalStandard (full R E P j)

variable (h : StandardCharts R E P)

/-- Standard representations for ordinary parameters, without a GL unitarity test. -/
def standardPacket (_ : StandardCharts R E P) : Packet.PairedPacket.{max g r + 1,b,o}
    (SmoothRep.{0,g,max g r} ℂ (connected (B.Y.group P.target)).X) H where
  Occ := R.I
  label := full R E P
  pairing := R.pairing

/-- The irreducible quotient at each occurrence, with the same character. -/
def quotientPacket (_ : StandardCharts R E P) : Packet.PairedPacket.{max g r + 1,b,o}
    (SmoothRep.{0,g,max g r} ℂ (connected (B.Y.group P.target)).X) H where
  Occ := R.I
  label j := (full R E P j).headQuotient
  pairing := R.pairing

theorem quotient_head (j : R.I) :
    Langlands.Classification.IsIrreducibleHead
      ((standardPacket R E P h).label j).representation
      ((quotientPacket R E P h).label j).representation :=
  (h j).quotient.1

theorem quotient_admissible (j : R.I) :
    ((quotientPacket R E P h).label j).IsAdmissible :=
  (h j).quotient.2

theorem quotient_pairing (j : R.I) :
    (quotientPacket R E P h).pairing j = (standardPacket R E P h).pairing j := rfl

theorem quotient_shifted (j : (B.packet p.residual).Occ)
    (s : Packet.A (B.P p.residual).I) (y : H)
    (hy : q y = (B.P p.residual).family.centralRelations.mkQ s) :
    (quotientPacket R E P h).pairing (R.res j) (y + R.arthur) =
      B.sign p.residual j (s + (B.P p.residual).sArthur) :=
  R.shifted j s y hy

theorem standard_eq_packet (h' : p.ExtensionRange E) :
    standardPacket R E P h = packet R E P h' := rfl

end PositivePresentation
end Langlands.Endoscopy.Classification.PacketTable
