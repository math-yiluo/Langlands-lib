import Langlands.Stabilization.Geometric.AdmissibleTraceConstruction
import Langlands.Stabilization.Geometric.GeometricGlobalTheoremOneProof
import Langlands.Stabilization.Geometric.UnipotentCoefficientExtractionReduction
import Langlands.Stabilization.Geometric.UnipotentSystemLevels

/-! # Realizing the simultaneous solution on Hecke tests -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false

universe u v w r s z

namespace Langlands.Stabilization.Geometric

open GeometricTests

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T}

open scoped CategoryTheory.MonObj in
theorem GlobalCentralTorus.Character.IsUnipotentPart.globalPart {p : ζ.Part S}
    (hp : ζ.IsUnipotentPart S p) : ζ.GlobalPart S p := by
  obtain ⟨c,hc,j,hj⟩ := hp
  obtain ⟨i,hi⟩ := G.onto S j
  change G.indices S i = j at hi
  subst j
  refine Or.inl ⟨i,1,c,hc,c.val,?_,?_⟩
  · obtain ⟨k,t,he,ht,_⟩ := c.property
    refine ⟨k,t,t,he,he,fun v => ⟨ht v,1,?_,Commute.one_right _,(mul_one _).symm⟩⟩
    intro n ρ
    rw [map_one, Units.val_one, sub_self]
    exact ⟨1,pow_one _⟩
  · rw [map_one,hj]
    exact Z.mem_orbit _ _ 1

namespace DistributionBasis.CentralJordan

variable {Q : GlobalCentre G} {hT : Q.TranslationInvariant Z S T.space}
    (J : D.CentralJordan Q hT) (ht : T.IsHecke) (q : FinitePlace F) (hq : Sum.inr q ∈ S)

include ht hq in
theorem admissible_translate (a : D.Γ) (ha : a ∈ D.Γunip) (x : Q.BoundedQuotient Z S) :
    D.admissibleΓ (J.translate x a) := by
  have hp := (D.mem_Γunip_iff_part a).1 ha
  have hl := ((localization D).2.2 (ζ.weylConstant S)).1
  obtain ⟨f,hf,hn⟩ := D.detect_global ht q hq hp.globalPart
    ((hl a).1 (D.admissibleΓ_of_identity a hp)) (D.A a.1 a.2) ((D.A a.1).ne_zero _)
  let g := Q.translateTest T hT (Quotient.out x)⁻¹ f
  have hg : g ∈ T.adm := GlobalCentre.translateTest_mem_adm hT _ hf
  refine (hl _).2 (D.allowed_of_eval (D.A _ (J.translate x a).2) hg ?_)
  change D.invariant (J.translate x a) g ≠ 0
  rw [J.invariant_translate x a g ha, show Q.classTranslate T hT x g = f from
    GlobalCentre.classTranslate_translateTest_inv hT x f]
  exact hn

include ht hq in
theorem admissible_translateE (d : D.ΔE) (hd : d ∈ D.ΔEunip) (x : Q.BoundedQuotient Z S) :
    D.admissibleΔE (J.translateE x d) := by
  have hp : ζ.IsUnipotentPart S d.1 := hd
  have hl := ((localization D).2.2 (ζ.weylConstant S)).2.1
  obtain ⟨f,hf,hn⟩ := D.detect_global ht q hq hp.globalPart
    ((hl d).1 (D.admissibleΔE_of_identity d hp)) (D.B d.1 d.2) ((D.B d.1).ne_zero _)
  let g := Q.translateTest T hT (Quotient.out x)⁻¹ f
  have hg : g ∈ T.adm := GlobalCentre.translateTest_mem_adm hT _ hf
  refine (hl _).2 (D.allowed_of_eval (D.B _ (J.translateE x d).2) hg ?_)
  change D.endoscopic (J.translateE x d) g ≠ 0
  rw [J.endoscopic_translateE x d g hd, show Q.classTranslate T hT x g = f from
    GlobalCentre.classTranslate_translateTest_inv hT x f]
  exact hn

end DistributionBasis.CentralJordan

theorem GeometricTests.IsHecke.translation (ht : T.IsHecke) (Q : GlobalCentre G) :
    Q.TranslationInvariant Z S T.space := by
  obtain ⟨K,hK⟩ := ht
  rw [hK]
  exact hecke_translationInvariant _ _ _ _ _ _

variable [DecidableEq (Place F)] {A : CoefficientCase.{u,v,w,r} F}
    {C : CoefficientSystem.{u,v,w,r} F}

/-- Data at every level, including those with no finite place. -/
structure CoefficientCase.HeckeInputs (A : CoefficientCase.{u,v,w,r} F) where
  hecke : A.T.IsHecke
  Q : GlobalCentre A.G
  unramified : A.ζ.TrivialOnBoundedOutside A.V
  J : A.D.CentralJordan Q (hecke.translation Q)
  normalization : A.G.toMultipleGroup.IsQuasiSplit → A.D.RegularNormalization
  basis : A.G.toMultipleGroup.IsQuasiSplit → A.D.RegularStableBasis
  invariant : A.C.InvariantDescent J
  stable : ∀ h, A.C.StableDescent J h

namespace CoefficientSystem.Resolved

variable (X : C.Resolved)

/-- Inputs used only at levels containing a finite place. -/
structure FiniteTraceInputs (A : CoefficientCase.{u,v,w,r} F) (H : A.HeckeInputs) where
  L : OrbitalLevis A
  W : L.WeylOrders
  formula : ∀ a, A.D.admissibleΓ a → L.equalLevel.FormulaAt W a
  transfer : A.C.proper.Matches
  globalImage : ∀ p (x : A.C.proper.Fibre p), A.C.lower .orbital x.val.1 ≠ 0 →
    A.ζ.GlobalPart A.V p
  target : ∀ p (x : A.C.proper.Fibre p), A.C.lower .elliptic x.val.1 ≠ 0 →
    A.D.admissibleΔE ⟨p,x.val.2⟩
  translate : ∀ x, ∀ a ∈ A.C.ΓEunip, H.J.translate x a ∈ A.C.ΓEell
  translateE : A.G.toMultipleGroup.IsQuasiSplit → ∀ x, ∀ d ∈ A.C.ΔEunip,
    H.J.translateE x d ∈ A.C.ΔEell
  T : GeometricTrace A
  levi : GeometricLeviExpansion.{u,v,w,r,s} L
  P : levi.ParabolicData
  expansions : P.ExpansionInputs T X
  weighted : P.LocalInputs
  discrete : GeometricTrace.DiscreteData.{u,v,w,r,z} T

namespace FiniteTraceInputs

variable {X} {H : A.HeckeInputs} (R : X.FiniteTraceInputs A H)

include R in
theorem rangeInputs : A.RangeInputs :=
  ⟨H.hecke,R.transfer,R.globalImage,R.L,R.W,R.formula⟩

include R in
theorem descent (ha : A ∈ X.cases) (q : FinitePlace F) (hq : Sum.inr q ∈ A.V) :
    A.C.EqualLevelDescent H.J where
  elliptic := X.elliptic ha
  parts := X.admissibleParts ha R.target
  invariant := H.invariant
  stable := H.stable
  translate x a h := ⟨R.translate x a h,H.J.admissible_translate H.hecke q hq a h.2 x⟩
  translateE h x d hd := ⟨R.translateE h x d hd,H.J.admissible_translateE H.hecke q hq d hd.2 x⟩

end FiniteTraceInputs

end CoefficientSystem.Resolved

namespace CoefficientCase.HeckeInputs

variable (H : A.HeckeInputs)

/-- Realize the test space by its archimedean compact group, transporting the
whole case and both descent laws together. -/
theorem exists_system
    (h : ∀ q : FinitePlace F, Sum.inr q ∈ A.V → Nonempty (A.C.AdmissibleTraceData H.J)) :
    ∃ M : HeckeSystem.{u,v,w,r} F A.V, M.toCase = A ∧ M.C.InvariantDescent M.J ∧
      (∀ h, M.C.StableDescent M.J h) ∧
      ∀ q : FinitePlace F, Sum.inr q ∈ A.V → Nonempty (M.C.AdmissibleTraceData M.J) := by
  rcases A with ⟨G,Z,ζ,V,T,D,B⟩
  have ht : ∃ arch center K, T = GeometricTests.hecke ζ V arch center K :=
    ⟨T.arch,T.center_mem,H.hecke⟩
  obtain ⟨arch,center,K,rfl⟩ := ht
  exact ⟨⟨G,Z,ζ,arch,center,K,H.Q,H.unramified,D,B,H.J,H.normalization,H.basis⟩,
    rfl,H.invariant,H.stable,h⟩

end CoefficientCase.HeckeInputs

namespace CoefficientSystem.Resolved

variable (X : C.Resolved) (H : ∀ {A}, A ∈ X.cases → A.HeckeInputs)
    (R : ∀ {A} (ha : A ∈ X.cases), (∃ q : FinitePlace F, Sum.inr q ∈ A.V) →
      FiniteTraceInputs.{u,v,w,r,s,z} X A (H ha))

include R in
theorem hasAdmissibleTrace (ha : A ∈ X.cases) (q : FinitePlace F) (hq : Sum.inr q ∈ A.V) :
    Nonempty (A.C.AdmissibleTraceData (H ha).J) := by
  let U := R ha ⟨q,hq⟩
  exact ⟨U.expansions.traceData ha q hq (fun _ hb h => (R hb ⟨q,h⟩).rangeInputs)
    (U.descent ha q hq) U.weighted U.discrete⟩

/-- A single choice for the system and all the levels used in the return. -/
def heckeRealization : X.HeckeRealization where
  H ha := ((H ha).exists_system (X.hasAdmissibleTrace H R ha)).choose
  eq ha := ((H ha).exists_system (X.hasAdmissibleTrace H R ha)).choose_spec.1
  trace ha := ((H ha).exists_system (X.hasAdmissibleTrace H R ha)).choose_spec.2.2.2

theorem heckeRealization_descent (ha : A ∈ X.cases) :
    let M := (X.heckeRealization H R).H ha
    M.C.InvariantDescent M.J ∧ ∀ h, M.C.StableDescent M.J h := by
  have h := ((H ha).exists_system (X.hasAdmissibleTrace H R ha)).choose_spec.2
  exact ⟨h.1,h.2.1⟩

include R in
theorem comparison_at_finite_place (ha : A ∈ X.cases)
    (q : FinitePlace F) (hq : Sum.inr q ∈ A.V) :
    A.C.UnipotentComparison ∧ A.C.EllipticComparison := by
  let M := X.heckeRealization H R
  have h : (M.H ha).toCase.C.UnipotentComparison ∧ (M.H ha).toCase.C.EllipticComparison :=
    (M.H ha).comparison coefficientRecursion coefficientRange unipotentVanishing
      heckeCoefficientComparison q hq (M.trace ha q hq).some
  rwa [M.eq ha] at h

end CoefficientSystem.Resolved
end Langlands.Stabilization.Geometric
