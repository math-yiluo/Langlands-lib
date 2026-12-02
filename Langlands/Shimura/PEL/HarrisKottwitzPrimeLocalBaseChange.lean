import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalTuple
import Langlands.Shimura.PEL.LieDeterminantBaseChange
import Langlands.Shimura.PEL.ReflexSectionPullback
import Langlands.AbelianScheme.LieRationalBaseChange
import Langlands.AbelianScheme.LieBaseChangeNaturalityProof
import Langlands.AbelianScheme.PolarizedFiniteLevel.PullbackCoherence
import Langlands.AbelianScheme.PolarizedFiniteLevel.PolarizationFibreAffine
import Langlands.AlgebraicGeometry.Picard.ProperAffineFibrewiseAmpleProof
import Langlands.AlgebraicGeometry.Picard.ProperAmpleClosedImmersionBySectionsProof

/-! # Pullback of the prime-local Harris tuples -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
open Langlands.Scheme.Modules

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.AbelianScheme

variable {S T U : Scheme.{0}} {A B : AbelianScheme S} (p : ℕ) [Fact p.Prime]

/-- The canonical identity comparison intertwines the localized maps. -/
theorem baseChangeHomP_id (f : HomP p A B) :
    compP p _ _ _ (baseChangeHomP p (𝟙 S) f) (homToHomP p (baseChangeIdIso B).hom) =
      compP p _ _ _ (homToHomP p (baseChangeIdIso A).hom) f := by
  induction f using TensorProduct.inductionOn with
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, hf, hg]
  | tmul r f =>
    simp only [baseChangeHomP_tmul, homToHomP_apply, compP_tmul, mul_one, one_mul]
    exact congrArg (fun g => r ⊗ₜ[ℤ] g) (baseChangeIdNatIso.hom.naturality f)

/-- The comparison from direct to successive pullback intertwines the localized maps. -/
theorem baseChangeHomP_base_comp (b : T ⟶ S) (c : U ⟶ T) (f : HomP p A B) :
    compP p _ _ _ (baseChangeHomP p (c ≫ b) f) (homToHomP p (baseChangeCompIso b c B).hom) =
      compP p _ _ _ (homToHomP p (baseChangeCompIso b c A).hom)
        (baseChangeHomP p c (baseChangeHomP p b f)) := by
  induction f using TensorProduct.inductionOn with
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, hf, hg]
  | tmul r f =>
    simp only [baseChangeHomP_tmul, homToHomP_apply, compP_tmul, mul_one, one_mul]
    exact congrArg (fun g => r ⊗ₜ[ℤ] g) ((baseChangeCompNatIso b c).hom.naturality f)

end Langlands.AbelianScheme

namespace Langlands.AbelianScheme.PolarizedFiniteLevel

open Langlands.AlgebraicGeometry.Picard

variable (P : Prerequisites.{0}) {S T U : Scheme.{0}} {A B : AbelianScheme S}
  (p : ℕ) [Fact p.Prime]

/-- Pull a localized homomorphism back to the canonically identified dual. -/
def DualWitness.pullbackPMap (W : DualWitness A) (b : T ⟶ S)
    (W' : DualWitness ((baseChange b).obj A)) :
    HomP p A (W.dual P) →ₗ[PrimeLocalIntegers p] HomP p ((baseChange b).obj A) (W'.dual P) :=
  ((compP p _ _ _).flip (homToHomP p (W.baseChangeIso P b W').hom)).comp (baseChangeHomP p b)

@[simp] theorem DualWitness.pullbackPMap_tmul (W : DualWitness A) (b : T ⟶ S)
    (W' : DualWitness ((baseChange b).obj A)) (r : PrimeLocalIntegers p) (lam : A ⟶ W.dual P) :
    W.pullbackPMap P p b W' (r ⊗ₜ[ℤ] lam) = r ⊗ₜ[ℤ] W.pullbackMap P b W' lam := by
  change compP p _ _ _ (baseChangeHomP p b (r ⊗ₜ[ℤ] lam))
    (homToHomP p (W.baseChangeIso P b W').hom) = _
  simp [DualWitness.pullbackMap]

/-- The canonical dual comparison intertwines localized dualization. -/
theorem DualWitness.dualP_baseChange (WA : DualWitness A) (WB : DualWitness B) (b : T ⟶ S)
    (WA' : DualWitness ((baseChange b).obj A)) (WB' : DualWitness ((baseChange b).obj B))
    (f : HomP p A B) :
    compP p _ _ _ (baseChangeHomP p b (WA.dualP P p WB f))
        (homToHomP p (WA.baseChangeIso P b WA').hom) =
      compP p _ _ _ (homToHomP p (WB.baseChangeIso P b WB').hom)
        (WA'.dualP P p WB' (baseChangeHomP p b f)) := by
  induction f using TensorProduct.inductionOn with
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, hf, hg]
  | tmul r f =>
    simp only [DualWitness.dualP_tmul, baseChangeHomP_tmul, homToHomP_apply,
      compP_tmul, mul_one, one_mul]
    exact congrArg (fun g => r ⊗ₜ[ℤ] g) (WA.baseChangeIso_naturality P WB b WA' WB' f)

/-- Base change commutes with pulling back a polarization by a localized homomorphism. -/
theorem DualWitness.pullbackPMap_pullbackP (WA : DualWitness A) (WB : DualWitness B) (b : T ⟶ S)
    (WA' : DualWitness ((baseChange b).obj A)) (WB' : DualWitness ((baseChange b).obj B))
    (f : HomP p A B) (lam : HomP p B (WB.dual P)) :
    WA.pullbackPMap P p b WA' (WA.pullbackP P p WB f lam) =
      WA'.pullbackP P p WB' (baseChangeHomP p b f) (WB.pullbackPMap P p b WB' lam) := by
  simp only [DualWitness.pullbackP, DualWitness.pullbackPMap, LinearMap.comp_apply,
    LinearMap.flip_apply, baseChangeHomP_compP, compP_assoc]
  rw [DualWitness.dualP_baseChange P p WA WB b WA' WB' f]

/-- Identity pullback of a localized dual-valued homomorphism. -/
theorem DualWitness.pullbackPMap_id (W : DualWitness A)
    (Wi : DualWitness ((baseChange (𝟙 S)).obj A)) (lam : HomP p A (W.dual P)) :
    W.pullbackPMap P p (𝟙 S) Wi lam =
      Wi.pullbackP P p W (homToHomP p (baseChangeIdIso A).hom) lam := by
  induction lam using TensorProduct.inductionOn with
  | add f g hf hg =>
    simp only [map_add, DualWitness.pullbackP, LinearMap.add_apply] at hf hg ⊢
    rw [hf, hg]
  | tmul r f =>
    simp only [DualWitness.pullbackPMap_tmul, DualWitness.pullbackP, homToHomP_apply,
      DualWitness.dualP_tmul, compP_tmul, one_mul, mul_one, Category.assoc]
    rw [DualWitness.pullbackMap_id]

/-- Direct and successive pullback of a localized dual-valued homomorphism. -/
theorem DualWitness.pullbackPMap_comp (W : DualWitness A) (b : T ⟶ S) (c : U ⟶ T)
    (Wb : DualWitness ((baseChange b).obj A)) (Wd : DualWitness ((baseChange (c ≫ b)).obj A))
    (Wc : DualWitness ((baseChange c).obj ((baseChange b).obj A))) (lam : HomP p A (W.dual P)) :
    W.pullbackPMap P p (c ≫ b) Wd lam =
      Wd.pullbackP P p Wc (homToHomP p (baseChangeCompIso b c A).hom)
        (Wb.pullbackPMap P p c Wc (W.pullbackPMap P p b Wb lam)) := by
  induction lam using TensorProduct.inductionOn with
  | add f g hf hg =>
    simp only [map_add, DualWitness.pullbackP, LinearMap.add_apply] at hf hg ⊢
    rw [hf, hg]
  | tmul r f =>
    simp only [DualWitness.pullbackPMap_tmul, DualWitness.pullbackP, homToHomP_apply,
      DualWitness.dualP_tmul, compP_tmul, one_mul, mul_one, Category.assoc]
    rw [DualWitness.pullbackMap_comp]

/-- The prime-to-`p` degree and polarization property survive actual base change. -/
theorem DualWitness.isPrimeToPPolarization_pullback (W : DualWitness A) (b : T ⟶ S)
    (W' : DualWitness ((baseChange b).obj A)) (lam : HomP p A (W.dual P))
    (hlam : W.IsPrimeToPPolarization P p lam) :
    W'.IsPrimeToPPolarization P p (W.pullbackPMap P p b W' lam) := by
  rcases hlam with ⟨hiso, N, μ, hN, hμ, hdeg, hmul⟩
  have hpol : W'.IsPolarization P (W.pullbackMap P b W' μ) :=
    P.polarizationBaseChange P.preservation P.square P.universality P.stability P.composition
      P.unitCoherence P.associativity P.comparison P.symmetry P.compatibility
      S T b A W.hasDual W.geometry W.inverseBundle W.evaluation
      W'.hasDual W'.geometry W'.inverseBundle W'.evaluation μ hμ
  refine ⟨?_, N, W.pullbackMap P b W' μ, hN, hpol, ⟨hpol.1, ?_⟩, ?_⟩
  · let e := (CoefficientExtension.inclusion (PrimeLocalIntegers p)).mapIso
      (W.baseChangeIso P b W')
    change IsIso ((primeToPBaseChange p b).map
      (X := CoefficientExtension.of A) (Y := CoefficientExtension.of (W.dual P)) lam ≫ e.hom)
    let := hiso
    infer_instance
  · let : IsFinite (hom μ) := hdeg.1.1
    let : Flat (hom μ) := hdeg.1.2.1
    have hb := hdeg.1.baseChange b
    let : IsFinite (hom ((baseChange b).map μ)) := hb.1
    let : Flat (hom ((baseChange b).map μ)) := hb.2.1
    let e := underlyingSchemeIso (W.baseChangeIso P b W')
    intro y
    rw [DualWitness.pullbackMap, hom_comp]
    change ((hom ((baseChange b).map μ) ≫ e.hom).finrank y).Coprime p
    rw [finrank_comp_iso _ e, Scheme.Hom.finrank_of_isPullback _ _ _ _
      (hom_baseChange_isPullback b μ)]
    exact hdeg.2 _
  · rw [← map_smul, hmul, homToHomP_apply, DualWitness.pullbackPMap_tmul,
      homToHomP_apply]

/-- The fixed diagonal bundle of an actual polarization gives H-projectivity over each affine
open of a locally noetherian base. -/
theorem DualWitness.isLocallyHProjective [IsLocallyNoetherian S] (W : DualWitness A)
    (lam : A ⟶ W.dual P) (hlam : W.IsPolarization P lam) : A.IsLocallyHProjective := by
  intro V
  let : IsAffine V.1.toScheme := V.2
  let : IsNoetherianRing Γ(S, V.1) := IsLocallyNoetherian.component_noetherian V
  let hR : IsNoetherianRing Γ(V.1.toScheme, ⊤) := isNoetherianRing_of_ringEquiv _
    (Scheme.restrictFunctorΓ.app (Opposite.op V.1)).symm.commRingCatIsoToRingEquiv
  let b := V.1.ι
  let B' := (baseChange b).obj A
  let W' := W.pullback P b
  let μ := W.pullbackMap P b W' lam
  have hμ : W'.IsPolarization P μ :=
    P.polarizationBaseChange P.preservation P.square P.universality P.stability P.composition
      P.unitCoherence P.associativity P.comparison P.symmetry P.compatibility S V.1.toScheme b A
      W.hasDual W.geometry W.inverseBundle W.evaluation
      W'.hasDual W'.geometry W'.inverseBundle W'.evaluation lam hlam
  let L' := poincareDiagonalBundle B' W'.hasDual (W'.parameterMap P μ)
  have hL : L'.IsAmple := properAffineFibrewiseAmple B'.X.left V.1.toScheme B'.X.hom L'
    (W'.diagonalBundle_isAmple_onFibre P μ hμ)
  let f := B'.X.hom ≫ V.1.toScheme.isoSpec.hom
  have hf : IsProper f := inferInstanceAs (IsProper (B'.X.hom ≫ V.1.toScheme.isoSpec.hom))
  exact (exists_closedImmersionBySections_iff_isHProjective f).mp
    (@properAmpleClosedImmersionBySections Γ(V.1.toScheme, ⊤) inferInstance hR B'.X.left f hf
      ⟨L', hL⟩)

end Langlands.AbelianScheme.PolarizedFiniteLevel

namespace Langlands.Shimura.CentralSimpleUnitaryData

open NumberField Langlands.AbelianScheme Langlands.PrimeLocalIntegers
open Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.SmoothProperConnectedGlobalFunctionsProof

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L]
    [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p} {P : Prerequisites.{0}}
    {S T U : Scheme.{0}} {s : S ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p))}

namespace HarrisKottwitzPrimeLocalDatum

omit [NumberField K] [IsTotallyComplex K] in
/-- Localized Lie homomorphisms are natural under the actual Lie base-change comparison. -/
theorem lieMapP_baseChange (b : T ⟶ S) {B B' : AbelianScheme S} (f : HomP p B B') :
    (Scheme.Modules.pullback b).map (lieMapP p (baseScalars s) f) ≫ (lieBaseChangeIso b B').hom =
      (lieBaseChangeIso b B).hom ≫ lieMapP p (baseScalars (b ≫ s)) (baseChangeHomP p b f) := by
  have hsc : b.appTop.hom.comp (baseScalars s) = baseScalars (b ≫ s) :=
    PrimeLocalIntegers.ringHom_ext _ _
  induction f using TensorProduct.inductionOn with
  | add f g hf hg =>
    simp only [map_add, lieMapP_add, Functor.map_add, Preadditive.add_comp,
      Preadditive.comp_add, hf, hg]
  | tmul r f =>
    rw [lieMapP_tmul, pullback_map_smul, baseChangeHomP_tmul, lieMapP_tmul,
      Linear.smul_comp, Linear.comp_smul, lieMap_baseChange_of_naturality b
        (lieBaseChangeNaturalityStatements S).1 f]
    exact congrArg (fun a : Γ(T, ⊤) => a • _) (DFunLike.congr_fun hsc r)

/-- The full determinant condition survives arbitrary base change. -/
theorem determinantCondition_baseChange (b : T ⟶ S) (B : AbelianScheme S)
    (i : Dat.order →ₐ[PrimeLocalIntegers p] EndP p B) (h : Dat.DeterminantCondition s B i) :
    Dat.DeterminantCondition (b ≫ s) ((baseChange b).obj B) ((baseChangeEndP p b B).comp i) := by
  intro W I _ e V
  let i' := (baseChangeEndP p b B).comp i
  let B' := (baseChange b).obj B
  let a := fun k => Dat.basis k
  let q := lieFiniteLocalBasisData B
  let Wk := fun k => V.left ⊓ b ⁻¹ᵁ q.X k
  have hcover : V.left ≤ ⨆ k, Wk k := by
    have hq : (⨆ k, q.X k) = ⊤ := by
      have := q.coversTop
      rwa [_root_.Opens.coversTop_iff, TopologicalSpace.IsOpenCover] at this
    intro x hx
    have hxq : b.base x ∈ ⨆ k, q.X k := by rw [hq]; trivial
    obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp hxq
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨k, hx, hk⟩
  let j := fun k => (homOfLE inf_le_left : Wk k ⟶ V.left)
  apply MvPolynomial.ext
  intro d
  apply T.sheaf.eq_of_locally_eq' Wk V.left j hcover
  intro k
  let e₀ := lieFiniteLocalBasisTrivialization B k
  let e' := lieBaseChangeChart b B e₀
  have hn := localSectionDeterminant_pullback_transport b e₀
    ((SheafOfModules.overFunctor T.ringCatSheaf (b ⁻¹ᵁ q.X k)).mapIso (lieBaseChangeIso b B))
    (fun l => liePLocalOrderAction p (baseScalars s) B i.toRingHom (q.X k) (a l))
    (fun l => liePLocalOrderAction p (baseScalars (b ≫ s)) B' i'.toRingHom (b ⁻¹ᵁ q.X k) (a l))
    (fun l => localHomPullback_over_intertwine b (lieBaseChangeIso b B)
      (liePOrderAction p (baseScalars s) B i.toRingHom (a l))
      (liePOrderAction p (baseScalars (b ≫ s)) B' i'.toRingHom (a l))
      (lieMapP_baseChange b (i (a l)).asHom) (q.X k)) (Over.mk (𝟙 (q.X k)))
  have hk : liePSectionDeterminant p (baseScalars (b ≫ s)) B' i'.toRingHom e' a
        (Over.mk (𝟙 (b ⁻¹ᵁ q.X k))) = Dat.sectionDeterminant (b ≫ s) (b ⁻¹ᵁ q.X k) := by
    change MvPolynomial.map (b.app (q.X k)).hom
      (liePSectionDeterminant p (baseScalars s) B i.toRingHom e₀ a (Over.mk (𝟙 (q.X k)))) =
        _ at hn
    rw [← show _ = liePSectionDeterminant p (baseScalars (b ≫ s)) B' i'.toRingHom e' a
        (Over.mk (𝟙 (b ⁻¹ᵁ q.X k))) from hn, h _ _ e₀ (Over.mk (𝟙 (q.X k)))]
    change MvPolynomial.map (b.app (q.X k)).hom
        (MvPolynomial.map (secHom s (q.X k)).hom Dat.determinant) =
      MvPolynomial.map (secHom (b ≫ s) (b ⁻¹ᵁ q.X k)).hom Dat.determinant
    rw [MvPolynomial.map_map, ← CommRingCat.hom_comp, secHom_comp_app]
  let l := (homOfLE inf_le_right : Wk k ⟶ b ⁻¹ᵁ q.X k)
  let v : Over.mk (l ≫ 𝟙 _) ⟶ Over.mk (𝟙 (b ⁻¹ᵁ q.X k)) := Over.homMk l
  let w : Over.mk (j k ≫ V.hom) ⟶ V := Over.homMk (j k)
  have hchart : liePSectionDeterminant p (baseScalars (b ≫ s)) B' i'.toRingHom e a (Over.mk (j k ≫ V.hom)) =
      liePSectionDeterminant p (baseScalars (b ≫ s)) B' i'.toRingHom e' a (Over.mk (l ≫ 𝟙 _)) := by
    let : DecidableEq I := Classical.decEq I
    let : DecidableEq (q.generators k).I := Classical.decEq _
    exact HodgeDeterminant.polynomial_basis_independent_commRing
      (localSectionBasis e (Over.mk (j k ≫ V.hom))) (localSectionBasis e' (Over.mk (l ≫ 𝟙 _)))
      (fun l => (lieMapP p (baseScalars (b ≫ s)) (i' (a l)).asHom).val.app
        (Opposite.op (Wk k)) |>.hom)
  have hres (J J' : T.Opens) (l : J ⟶ J') :
      MvPolynomial.map (T.presheaf.map l.op).hom (Dat.sectionDeterminant (b ≫ s) J') =
        Dat.sectionDeterminant (b ≫ s) J := by
    unfold sectionDeterminant
    rw [MvPolynomial.map_map]
    have hsec : (T.presheaf.map l.op).hom.comp (secHom (b ≫ s) J').hom =
        (secHom (b ≫ s) J).hom := by
      change (secHom (b ≫ s) J' ≫ T.presheaf.map l.op).hom = _
      have hl : l = homOfLE (leOfHom l) := Subsingleton.elim _ _
      rw [hl, secHom_map]
    rw [hsec]
  have heq : MvPolynomial.map (T.presheaf.map (j k).op).hom
      (liePSectionDeterminant p (baseScalars (b ≫ s)) B' i'.toRingHom e a V) =
        MvPolynomial.map (T.presheaf.map (j k).op).hom (Dat.sectionDeterminant (b ≫ s) V.left) := by
    calc
      _ = liePSectionDeterminant p (baseScalars (b ≫ s)) B' i'.toRingHom e a
          (Over.mk (j k ≫ V.hom)) :=
        liePSectionDeterminant_restrict p (baseScalars (b ≫ s)) B' i'.toRingHom e a w
      _ = liePSectionDeterminant p (baseScalars (b ≫ s)) B' i'.toRingHom e' a
          (Over.mk (l ≫ 𝟙 _)) := hchart
      _ = MvPolynomial.map (T.presheaf.map l.op).hom
          (liePSectionDeterminant p (baseScalars (b ≫ s)) B' i'.toRingHom e' a
            (Over.mk (𝟙 (b ⁻¹ᵁ q.X k)))) :=
        (liePSectionDeterminant_restrict p (baseScalars (b ≫ s)) B' i'.toRingHom e' a v).symm
      _ = _ := by rw [hk, hres _ _ l, hres _ _ (j k)]
  have hd := congrArg (fun f => f.coeff d) heq
  simp only [MvPolynomial.coeff_map] at hd
  exact hd

end HarrisKottwitzPrimeLocalDatum

namespace HarrisKottwitzPrimeLocalTuple

variable (X : HarrisKottwitzPrimeLocalTuple Dat P s) (b : T ⟶ S)
  {t : T ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p))}

/-- Pull back the abelian scheme, localized polarization and order action. The equation of
structure morphisms transports the determinant proposition. -/
abbrev pullbackOver [IsLocallyNoetherian T] (h : b ≫ s = t) :
    HarrisKottwitzPrimeLocalTuple Dat P t where
  abelian := (baseChange b).obj X.abelian
  projective := by
    obtain ⟨_, _, μ, _, hμ, _⟩ :=
      X.dualWitness.isPrimeToPPolarization_pullback P p b (X.dualWitness.pullback P b)
        X.polarization X.isPolarization
    exact (X.dualWitness.pullback P b).isLocallyHProjective P μ hμ
  dimension := HarrisTaylor.prescribedRelativeDimension_baseChange E X.abelian n X.dimension b
  dualWitness := X.dualWitness.pullback P b
  polarization := X.dualWitness.pullbackPMap P p b (X.dualWitness.pullback P b) X.polarization
  isPolarization := X.dualWitness.isPrimeToPPolarization_pullback P p b
    (X.dualWitness.pullback P b) X.polarization X.isPolarization
  action := (baseChangeEndP p b X.abelian).comp X.action
  rosati a := by
    let W := X.dualWitness
    let W' := W.pullback P b
    have hr : compP p _ _ _ (X.action (Dat.orderInvolution a)).asHom X.polarization =
        compP p _ _ _ X.polarization (W.dualP P p W (X.action a).asHom) := X.rosati a
    have hh := congrArg (W.pullbackPMap P p b W') hr
    change compP p _ _ _ (baseChangeHomP p b (X.action (Dat.orderInvolution a)).asHom)
        (W.pullbackPMap P p b W' X.polarization) =
      compP p _ _ _ (W.pullbackPMap P p b W' X.polarization)
        (W'.dualP P p W' (baseChangeHomP p b (X.action a).asHom))
    simp only [DualWitness.pullbackPMap, LinearMap.comp_apply, LinearMap.flip_apply,
      baseChangeHomP_compP, compP_assoc] at hh ⊢
    rw [baseChangeHomP_compP p b (X.action (Dat.orderInvolution a)).asHom X.polarization,
      compP_assoc] at hh
    rw [DualWitness.dualP_baseChange P p W W b W' W' (X.action a).asHom] at hh
    exact hh
  determinant := h ▸ Dat.determinantCondition_baseChange b X.abelian X.action X.determinant

/-- The rational extension of the pulled-back order action is the pullback of the rational action. -/
theorem rationalAction_pullbackOver [IsLocallyNoetherian T] (h : b ≫ s = t) :
    (X.pullbackOver b h).rationalAction =
      (rationalBaseChangeEnd b X.abelian).comp X.rationalAction := by
  symm
  apply (X.pullbackOver b h).rationalAction_unique
  intro a
  change rationalBaseChangeEnd b X.abelian (X.rationalAction (a : A)) =
    endPToEnd0 p ((baseChange b).obj X.abelian) (baseChangeEndP p b X.abelian (X.action a))
  rw [X.rationalAction_order]
  apply CategoryTheory.End.ext
  exact (homPToHom0_baseChangeHomP p b (X.action a).asHom).symm

/-- Pullback with the composite as the new structure morphism. -/
abbrev pullback [IsLocallyNoetherian T] : HarrisKottwitzPrimeLocalTuple Dat P (b ≫ s) :=
  X.pullbackOver b rfl

variable {X b} {Y : HarrisKottwitzPrimeLocalTuple Dat P s}

/-- Change base on an isomorphism in the prime-to-`p` category. -/
def PrimeToPIso.pullbackOver [IsLocallyNoetherian T] (e : PrimeToPIso X Y) (b : T ⟶ S)
    {t : T ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p))} (h : b ≫ s = t) :
    PrimeToPIso (X.pullbackOver b h) (Y.pullbackOver b h) where
  iso := (primeToPBaseChange p b).mapIso e.iso
  intertwines a := by
    change compP p _ _ _ (baseChangeHomP p b (X.action a).asHom) (baseChangeHomP p b e.iso.hom) =
      compP p _ _ _ (baseChangeHomP p b e.iso.hom) (baseChangeHomP p b (Y.action a).asHom)
    rw [← baseChangeHomP_compP, ← baseChangeHomP_compP]
    exact congrArg (baseChangeHomP p b) (e.intertwines a)
  scalar := e.scalar
  polarization_eq := by
    change (X.dualWitness.pullback P b).pullbackP P p (Y.dualWitness.pullback P b)
        (baseChangeHomP p b e.iso.hom)
        (Y.dualWitness.pullbackPMap P p b (Y.dualWitness.pullback P b) Y.polarization) =
      (e.scalar : PrimeLocalIntegers p) •
        X.dualWitness.pullbackPMap P p b (X.dualWitness.pullback P b) X.polarization
    rw [← DualWitness.pullbackPMap_pullbackP P p X.dualWitness Y.dualWitness,
      e.polarization_eq, map_smul]

/-- Identity base change agrees with the original tuple up to the canonical isomorphism. -/
def pullbackIdIso [IsLocallyNoetherian S] (X : HarrisKottwitzPrimeLocalTuple Dat P s) :
    PrimeToPIso (X.pullbackOver (𝟙 S) (Category.id_comp s)) X where
  iso := (CoefficientExtension.inclusion (PrimeLocalIntegers p)).mapIso
    (baseChangeIdIso X.abelian)
  intertwines a := baseChangeHomP_id p (X.action a).asHom
  scalar := 1
  polarization_eq := by
    let Wi := X.dualWitness.pullback P (𝟙 S)
    change Wi.pullbackP P p X.dualWitness (homToHomP p (baseChangeIdIso X.abelian).hom)
        X.polarization =
      (↑(1 : (PrimeLocalIntegers p)ˣ) : PrimeLocalIntegers p) •
        X.dualWitness.pullbackPMap P p (𝟙 S) Wi X.polarization
    rw [Units.val_one, one_smul]
    exact (X.dualWitness.pullbackPMap_id P p Wi X.polarization).symm

set_option maxHeartbeats 6000000 in
/-- Direct and successive base change are related by the canonical comparison isomorphism. -/
def pullbackCompIso [IsLocallyNoetherian T] [IsLocallyNoetherian U]
    (X : HarrisKottwitzPrimeLocalTuple Dat P s) (b : T ⟶ S) (c : U ⟶ T)
    {t : T ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p))}
    {u : U ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p))}
    (hb : b ≫ s = t) (hc : c ≫ t = u) :
    PrimeToPIso (X.pullbackOver (c ≫ b)
        ((Category.assoc c b s).trans ((congrArg (fun f => c ≫ f) hb).trans hc)))
      ((X.pullbackOver b hb).pullbackOver c hc) :=
  let Wb := X.dualWitness.pullback P b
  let Wd := X.dualWitness.pullback P (c ≫ b)
  let Wc := Wb.pullback P c
  let direct := X.dualWitness.pullbackPMap P p (c ≫ b) Wd X.polarization
  { iso := (CoefficientExtension.inclusion (PrimeLocalIntegers p)).mapIso
      (baseChangeCompIso b c X.abelian)
    intertwines := fun a => baseChangeHomP_base_comp p b c (X.action a).asHom
    scalar := 1
    polarization_eq := by
      dsimp only [pullbackOver, Functor.mapIso_hom]
      change Wd.pullbackP P p Wc (homToHomP p (baseChangeCompIso b c X.abelian).hom)
          (Wb.pullbackPMap P p c Wc (X.dualWitness.pullbackPMap P p b Wb X.polarization)) =
        (↑(1 : (PrimeLocalIntegers p)ˣ) : PrimeLocalIntegers p) • direct
      rw [Units.val_one, one_smul]
      exact (X.dualWitness.pullbackPMap_comp P p b c Wb Wd Wc X.polarization).symm }

end HarrisKottwitzPrimeLocalTuple

end Langlands.Shimura.CentralSimpleUnitaryData
