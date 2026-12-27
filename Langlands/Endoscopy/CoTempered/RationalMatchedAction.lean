import Langlands.Endoscopy.CoTempered.RationalAssembledCenter
import Langlands.Representation.Aubert.Twisted.RationalRigidFace

/-! # The component action determined by matched rational charts -/

noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
universe u

namespace Langlands.Endoscopy.CoTempered.RationalRealization
open GroupScheme Group.RelativeWeylIndexing Aubert.General Aubert.General.RationalPointFamily
  Aubert.Twisted Aubert.Twisted.IndexTwo Langlands.AlgebraicGeometry.PointTopology

section
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : Type u} [Group G] [TopologicalSpace G]
    {H : Subgroup G} [LocallyCompactSpace H] [NonarchimedeanGroup H]
    {E : RationalRealization F H} {D : IndexTwo H} {C : D.TerminalData E.chart.Roots}
    (m : E.Matches C.family)

/-- Pull the component action back to rational points using the subgroup tests. -/
def Matches.chartAction : FamilyTwist E.chart.removed.P E.chart.removed.M E.chart.removed.U where
  θ := E.equiv.trans (C.action.θ.trans E.equiv.symm)
  a := C.action.a
  parabolic s x := by
    rw [m.parabolic, m.parabolic, C.action.parabolic s]
    simp only [ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.apply_symm_apply]
  levi s x := by
    rw [m.levi, m.levi, C.action.levi s]
    simp only [ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.apply_symm_apply]
  radical s x := by
    rw [m.radical, m.radical, C.action.radical s]
    simp only [ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.apply_symm_apply]

theorem Matches.chartAction_apply (x : E.chart.X) :
    E.equiv (m.chartAction.θ x) = D.conjugation (E.equiv x) :=
  (E.equiv.apply_symm_apply _).trans (C.conj _)

end

namespace OppositeChart

section
variable {G : Type u} [Group G] [TopologicalSpace G] {K : OpenSubgroup G} {M : Subgroup G}
    {D : IndexTwo K.toSubgroup} (hε : D.ε ∈ M) (R : IndexTwo.Parabolic K M)
    {X B : Type u} [Group X] [TopologicalSpace X] [Group B] [TopologicalSpace B]
    (e : X ≃ₜ* K.toSubgroup) {P J U : Subgroup X} (b : B ≃ₜ* J)
    (hp : ∀ x, x ∈ P ↔ (e x).val ∈ R.P) (hm : ∀ x, x ∈ J ↔ (e x).val ∈ M)
    (hu : ∀ x, x ∈ U ↔ (e x).val ∈ R.U)
    {θ : X ≃ₜ* X} {σ : B ≃ₜ* B}
    (hθ : ∀ x, e (θ x) = D.conjugation (e x))
    (hσ : ∀ y, Parabolic.chartLevi e b hm (σ y) =
      (D.levi M hε).conjugation (Parabolic.chartLevi e b hm y))

include hp hu hθ hσ in
private theorem compatible : LeviCompatibility P U b θ σ where
  parabolic x := by
    rw [hp, hp, hθ, D.conjugation_apply]
    have hn := R.dec.levi_le hε
    have hl (y : G) (hy : y ∈ R.P) := R.P.mul_mem (R.P.mul_mem hn hy) hn
    exact ⟨hl _, fun h => by simpa only [← mul_assoc, D.mul_self, one_mul, D.mul_mul_self] using hl _ h⟩
  radical x := by
    rw [hu, hu, hθ, D.conjugation_apply]
    have h := (Subgroup.mem_normalizer_iff.mp (R.dec.levi_le_normalizer hε)) (e x).val
    rwa [inv_eq_of_mul_eq_one_right D.mul_self] at h
  chart y := by
    apply e.injective
    rw [hθ]
    apply Subtype.ext
    exact (congrArg (fun z : K.toSubgroup.subgroupOf M => z.val.val) (hσ y)).symm

end

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : Type u} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G] {K : OpenSubgroup G} {M : Subgroup G}
    [LocallyCompactSpace K.toSubgroup] [NonarchimedeanGroup K.toSubgroup]
    [LocallyCompactSpace (K.toSubgroup.subgroupOf M)] [NonarchimedeanGroup (K.toSubgroup.subgroupOf M)]
    {E : RationalRealization F K.toSubgroup} {R Q : IndexTwo.Parabolic K M}
    (P : E.OppositeChart R Q) {D : IndexTwo K.toSubgroup} (hε : D.ε ∈ M)
    {C : D.TerminalData E.chart.Roots} (m : E.Matches C.family)
    {W : (D.levi M hε).TerminalData P.pairLevi.chart.Roots} (l : P.pairLevi.Matches W.family)

local notation "i₀" => E.chart.i
local notation "ν₀" => E.chart.ν
local notation "hG" => E.chart.reductive
local notation "hi" => E.chart.maximal
local notation "hν" => E.chart.generic
local notation "L" => Standard.leviScheme i₀ ν₀ (rootSet i₀ ν₀ P.s)
local notation "iL" => Standard.leviTorusHom i₀ ν₀ (rootSet i₀ ν₀ P.s)
local notation "bK" => leviRationalPointHomeomorph i₀ ν₀ P.s
attribute [local instance] rationalFaceLeviAffine rationalFaceLeviTopology


omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
/-- Compatibility at the standard parabolic, including its radical and Levi chart. -/
theorem matchedStandard :
    letI : IsAffineHom (L).X.hom := P.pairLevi.chart.affineHom
    LeviCompatibility (parabolic i₀ ν₀ P.s) (unipotent i₀ ν₀ P.s) bK
      m.chartAction.θ l.chartAction.θ := by
  let _ : IsAffineHom (L).X.hom := P.pairLevi.chart.affineHom
  exact compatible hε R E.equiv bK P.pointP P.pointM P.pointU m.chartAction_apply l.chartAction_apply

/-- The component action on the rational comparison for any lift of the longest representative. -/
def matchedAction :
    letI : IsAffineHom (L).X.hom := P.pairLevi.chart.affineHom
    letI : LinearOrder (SimpleRoot (iL) ν₀) := P.pairLevi.chart.rootOrder
    letI : LocallyCompactSpace (RationalPoint F (L).X) := P.pairLevi.chart.lc
    letI : NonarchimedeanGroup (RationalPoint F (L).X) := P.pairLevi.chart.nonarchimedean
    letI := canonicalWeylFintype hG i₀ hi ν₀ hν
    letI : Mono (iL).hom.hom.left := P.pairLevi.chart.mono
    letI : Fintype (SimpleRoot (iL) ν₀) := P.pairLevi.chart.rootFintype
    ∀ (n : Group.RelativeWeyl.normalizer (torusPoints i₀))
      (hn : QuotientGroup.mk n = longestRep (canonicalCoxeterSystem hG i₀ hi ν₀ hν) P.s),
    rationalFaceAction hG i₀ ν₀ hi hν P.s n hn P.ζ P.standard := by
  letI : IsAffineHom (L).X.hom := P.pairLevi.chart.affineHom
  letI : LinearOrder (SimpleRoot (iL) ν₀) := P.pairLevi.chart.rootOrder
  letI : LocallyCompactSpace (RationalPoint F (L).X) := P.pairLevi.chart.lc
  letI : NonarchimedeanGroup (RationalPoint F (L).X) := P.pairLevi.chart.nonarchimedean
  letI := canonicalWeylFintype hG i₀ hi ν₀ hν
  letI : Mono (iL).hom.hom.left := P.pairLevi.chart.mono
  letI : Fintype (SimpleRoot (iL) ν₀) := P.pairLevi.chart.rootFintype
  intro n hn
  exact rationalFaceActionOfLevi hG i₀ ν₀ hi hν P.s n hn P.ζ P.standard
    l.chartAction m.chartAction
    (compatible hε Q E.equiv bK P.pointQ P.pointM P.pointV m.chartAction_apply l.chartAction_apply)

end OppositeChart
end Langlands.Endoscopy.CoTempered.RationalRealization
