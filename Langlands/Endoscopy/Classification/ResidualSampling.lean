import Langlands.Endoscopy.Classification.ResidualInterpolation
import Langlands.Endoscopy.Classification.ResidualConnected
import Langlands.Endoscopy.Classification.ResidualPrincipalDescent

/-! # Sampling both positive constant terms by common distributions -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.ProperInduction.MatrixChart
open HarmonicAnalysis Packet Packet.BlockProjection Transfers ECR.Parabolic CoTempered.OrderedResidual
open scoped Classical
universe u v w i g r o a l
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    {p : B.ProperInduction x} {T : B.GeneralLinear}
    {P : ParabolicModel (B.group x).X (p.Levi T)}
    [NonarchimedeanGroup (B.group x).X]
    [∀ j, SecondCountableTopology (T.group (B.C.dim (p.gl j))).X]
    {C : p.MatrixChart.{u,v,w,i,g,r,o,l} T P}
    {D : B.Transfers.{u,v,w,i,g,max g r,o,a}} {s : A (B.P p.residual).I}
    [NonarchimedeanGroup (upperGroup D s).X] [SecondCountableTopology (upperGroup D s).X]
    (A : C.PositiveParabolic D s)

/-- Partial evaluation of a connected constant term by any GL distribution. -/
def PositiveParabolic.slice (θ : Distribution (p.GLProduct T))
    (h : B.S.ConnectedTest (upperSide D s).factor.param.group) :
    B.S.ConnectedTest (lowerSide D s).factor.param.group :=
  ⟨A.coords.descend θ h.val,fun z hz => A.coords.descend_zero A.components θ h.val z
    (fun y e => h.property y (fun hy => hz (e.mp hy)))⟩

variable [∀ z, SecondCountableTopology (D.gl z).glGroup.X]

/-- Matching of the two constant terms after each GL orbital evaluation. -/
structure PrincipalSampling where
  cycle : (D.gl (upperSide D s).key).Cycle (D.gl (lowerSide D s).key) C.outside
    (C.positiveRep D s)
  I : Type g
  O : I → Distribution (p.GLProduct T)
  detects : Detected O (C.positiveChar D s)
  matchRows : ∀ h, (upperSide D s).PrincipalImage D h →
    let L := upperSide D s
    let Q := lowerSide D s
    ∃ (b : SchwartzBruhat (D.gl L.key).glGroup.X)
      (E : PrincipalData.Cycle.Expansion C.outside (D.gl Q.key).glGroup),
      (D.L L.key).matching (D.L L.key).principal b (L.atKey rfl h) ∧
      positiveSheets D s • cycle.constant b = E.test ∧
      ∀ i, (D.L Q.key).matching (D.L Q.key).principal
        (show SchwartzBruhat (D.gl Q.key).glGroup.X from Distribution.partialApplyFst (O i) E.contract)
        (Q.atKey rfl (A.slice (O i) h))

namespace PrincipalSampling
variable {A} (S : PrincipalSampling A)

private theorem exists_product (h : B.S.ConnectedTest (upperSide D s).factor.param.group) :
    let L := upperSide D s
    let Q := lowerSide D s
    ∃ g : SchwartzBruhat (p.GLProduct T × (D.gl Q.key).glGroup.X),
      L.PrincipalImage D h →
      ∃ (b : SchwartzBruhat (D.gl L.key).glGroup.X)
        (E : PrincipalData.Cycle.Expansion C.outside (D.gl Q.key).glGroup),
        (D.L L.key).matching (D.L L.key).principal b (L.atKey rfl h) ∧
        positiveSheets D s • S.cycle.constant b = E.test ∧ E.contract = g ∧
        ∀ i, (D.L Q.key).matching (D.L Q.key).principal
          (show SchwartzBruhat (D.gl Q.key).glGroup.X from Distribution.partialApplyFst (S.O i) g)
          (Q.atKey rfl (A.slice (S.O i) h)) := by
  by_cases hp : (upperSide D s).PrincipalImage D h
  · obtain ⟨b,E,hb,he,hm⟩ := S.matchRows h hp
    exact ⟨E.contract,fun _ => ⟨b,E,hb,he,rfl,hm⟩⟩
  · exact ⟨0,fun h' => (hp h').elim⟩

private def product (h : B.S.ConnectedTest (upperSide D s).factor.param.group) :=
  (S.exists_product h).choose

private def joint (h : B.S.ConnectedTest (upperSide D s).factor.param.group) :=
  (JointSlices.nonempty S.O (A.coords.constant h.val) (S.product h)).some

/-- Expansion on the GL orbital image, retaining connected residual tests. -/
def expansion (h : B.S.ConnectedTest (upperSide D s).factor.param.group) :
    Expansion C.data (B.S.ConnectedTest (lowerSide D s).factor.param.group) where
  n := (S.joint h).n
  gl j := (C.gl.tests C.theta).symm ((S.joint h).gl j)
  rest j := A.slice (S.O ((S.joint h).sample j)) h

theorem ordinary (h : B.S.ConnectedTest (upperSide D s).factor.param.group)
    {θ : Distribution (p.GLProduct T)} (hθ : Detected S.O θ) :
    Distribution.partialApplyFst θ (A.coords.constant h.val) =
      ∑ j, θ (C.gl.tests C.theta ((S.expansion h).gl j)) •
        (show SchwartzBruhat (lowerGroup D s).X from ((S.expansion h).rest j).val) := by
  simp only [expansion, Equiv.apply_symm_apply]
  exact (S.joint h).left θ hθ

private def tests (h : B.S.ConnectedTest (upperSide D s).factor.param.group)
    (j : Fin (S.expansion h).n) :=
  Distribution.partialApplyFst (S.O ((S.joint h).sample j)) (S.product h)

private theorem twisted (h : B.S.ConnectedTest (upperSide D s).factor.param.group)
    (i : S.I) :
    let φ := (D.gl (lowerSide D s).key).character
    Distribution.tensor (S.O i) φ (S.product h) = Distribution.tensor (S.O i) φ
      (∑ j, SchwartzBruhat.tensor (C.gl.tests C.theta ((S.expansion h).gl j)) (S.tests h j)) := by
  intro φ
  rw [Distribution.tensor_fubini, (S.joint h).right (S.O i) (fun _ e => e i)]
  simp only [map_sum, map_smul, smul_eq_mul, Distribution.tensor_apply_tensor,
    expansion, Equiv.apply_symm_apply]
  rfl

variable (F : D.PrincipalFactors C.data x p.residual (pad p.keep s) s)

/-- Keep the keys, twists and first relations, changing the expansion. -/
def factors : D.PrincipalFactors C.data x p.residual (pad p.keep s) s :=
  { F with ct := S.expansion }

private theorem pairValue_eq (hc : F.ct = A.expansion)
    (Z : D.OrderedCuts p.residual s) (h : (D.E x (pad p.keep s)).Tests)
    (δ : Z.groupOrbits.Regular) (Ω : Distribution (p.GLProduct T))
    (ho : Detected S.O (Ω.comp (C.weightTest D s))) :
    pairValue F Z h δ Ω = pairValue (S.factors F) Z h δ Ω := by
  rw [A.pair F hc Z h δ Ω]
  let R : Distribution (lowerGroup D s).X :=
    (target Z δ).comp (SchwartzBruhat.tensorBilinear.flip (F.send h).2.val)
  have e := congrArg R (S.ordinary h.1 ho)
  rw [map_sum] at e
  simp only [map_smul, smul_eq_mul] at e
  apply congrArg ((positiveSheets D s)⁻¹ * ·)
  exact (Distribution.tensor_fubini _ R _).trans e

variable [SecondCountableTopology (B.group x).X]
    {Y : D.OrderedCuts x (pad p.keep s)} {Z : D.OrderedCuts p.residual s}

/-- Transport the original Levi comparison through interpolation. -/
def levi (hc : F.ct = A.expansion) (M : LeviRows F Y Z)
    (ho : ∀ δ j, Detected S.O ((M.gl δ j).comp (C.weightTest D s))) :
    LeviRows (S.factors F) Y Z where
  cut := M.cut
  weyl := M.weyl
  I := M.I
  gl := M.gl
  detects := M.detects
  regular := M.regular
  ambient := M.ambient
  pair δ j h := (M.pair δ j h).trans (S.pairValue_eq F hc Z h δ _ (ho δ j))

set_option maxHeartbeats 1200000 in
def descent (hc : F.ct = A.expansion) (M : LeviRows F Y Z)
    (ho : ∀ δ j, Detected S.O ((M.gl δ j).comp (C.weightTest D s)))
    (hy : Geometry Y) (hz : Geometry Z) (hd : Y.Descent)
    (hg : Result Y → ∀ f, B.S.Support (B.P x) (pad p.keep s) f → Y.PrincipalSum f) :
    C.PrincipalDescent D s where
  F := S.factors F
  large := Y
  small := Z
  upper := hy
  lower := hz
  descent := hd
  levi := S.levi F hc M ho
  generate := hg
  cycle := S.cycle
  I := S.I
  row i := Distribution.tensor (S.O i) (D.gl (lowerSide D s).key).character
  detects f hf := S.detects (Distribution.partialApplySnd (D.gl (lowerSide D s).key).character f) hf
  compare h hp := by
    obtain ⟨b,E,hb,he,hg,hm⟩ := (S.exists_product h).choose_spec hp
    refine ⟨b,S.tests h,E,hb,fun j => hm ((S.joint h).sample j),he,fun i => ?_⟩
    change E.contract = S.product h at hg
    rw [hg]
    exact S.twisted h i

end PrincipalSampling
end Langlands.Endoscopy.Classification.PacketTable.ProperInduction.MatrixChart
