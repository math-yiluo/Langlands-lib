import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalBaseChange

/-! # Étale locality and transport of the prime-local determinant condition -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open Langlands.AbelianScheme Langlands.Scheme.Modules Langlands.Shimura.PEL
open Langlands.AlgebraicGeometry.SmoothProperConnectedGlobalFunctionsProof

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalDatum

private theorem app_injective_of_etale_surjective {B S : Scheme.{0}} (q : S ⟶ B) [Etale q]
    [Surjective q] (V : B.Opens) : Function.Injective (q.app V).hom := by
  let W := q ⁻¹ᵁ V
  let r := q.resLE V W le_rfl
  let : Etale r := inferInstanceAs (Etale (q.resLE V (q ⁻¹ᵁ V) le_rfl))
  let : Surjective r := ⟨fun y => by
    obtain ⟨x, hx⟩ := Surjective.surj (f := q) y.1
    have hxV : x ∈ W := by change q x ∈ V; rw [hx]; exact y.2
    exact ⟨⟨x, hxV⟩, Subtype.ext ((Scheme.Hom.coe_resLE_apply (f := q) le_rfl ⟨x, hxV⟩).trans hx)⟩⟩
  let : Epi r := inferInstance
  have hm : Mono r.appTop := inferInstanceAs (Mono (Scheme.Γ.map r.op))
  let : Mono (q.appLE V W le_rfl) :=
    ((MorphismProperty.monomorphisms CommRingCat).arrow_mk_iso_iff
      (arrowResLEAppIso q V W le_rfl)).mp hm
  simpa only [W, Scheme.Hom.appLE_eq_app] using
    (ConcreteCategory.injective_of_mono_of_preservesPullback (q.appLE V W le_rfl))

/-- Pullback of sections on an open along an étale surjection, as an embedding. -/
def etaleSectionEmbedding {B S : Scheme.{0}} (q : S ⟶ B) [Etale q] [Surjective q]
    (V : B.Opens) : Γ(B, V) ↪ Γ(S, q ⁻¹ᵁ V) :=
  ⟨(q.app V).hom, app_injective_of_etale_surjective q V⟩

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
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    {B S : Scheme.{0}} {s : B ⟶ Spec (.of (PrimeLocalRingOfIntegers K p))}

/-- The determinant condition can be transported by a prime-local isomorphism
intertwining the order actions. -/
theorem determinantCondition_of_intertwines {X Y : AbelianScheme B}
    {α : Dat.order →ₐ[PrimeLocalIntegers p] EndP p X}
    {β : Dat.order →ₐ[PrimeLocalIntegers p] EndP p Y}
    (k : (CoefficientExtension.of X : PrimeToPCategory p B) ≅ CoefficientExtension.of Y)
    (hk : ∀ b : Dat.order,
      compP p X X Y (α b).asHom k.hom = compP p X Y Y k.hom (β b).asHom)
    (hβ : Dat.DeterminantCondition s Y β) : Dat.DeterminantCondition s X α := by
  intro U I _ e V
  let F := SheafOfModules.overFunctor B.ringCatSheaf U
  let G := primeToPLieFunctor p (baseScalars s)
  let c := F.mapIso (G.mapIso k)
  have he : liePSectionDeterminant p (baseScalars s) X α.toRingHom e Dat.basis V =
      liePSectionDeterminant p (baseScalars s) Y β.toRingHom (e ≪≫ c) Dat.basis V := by
    apply localSectionDeterminant_iso_any_chart e c (e ≪≫ c)
    intro i
    let b := Dat.basis i
    change F.map (G.map (α b).asHom) ≫ F.map (G.map k.hom) =
      F.map (G.map k.hom) ≫ F.map (G.map (β b).asHom)
    rw [← F.map_comp, ← F.map_comp, ← G.map_comp, ← G.map_comp]
    exact congrArg (fun f : HomP p X Y => F.map (lieMapP p (baseScalars s) f)) (hk b)
  exact he.trans (hβ U I (e ≪≫ c) V)

/-- The determinant condition is detected by pullback along a surjective étale morphism. -/
theorem determinantCondition_of_etale_baseChange (q : S ⟶ B) [Etale q] [Surjective q]
    {X : AbelianScheme B} {α : Dat.order →ₐ[PrimeLocalIntegers p] EndP p X}
    (hα : Dat.DeterminantCondition (q ≫ s) ((baseChange q).obj X) ((baseChangeEndP p q X).comp α)) :
    Dat.DeterminantCondition s X α := by
  intro U I _ e V
  let X' := (baseChange q).obj X
  let α' := (baseChangeEndP p q X).comp α
  let f := lieBaseChangeChart q X e
  let V' := Over.mk ((TopologicalSpace.Opens.map q.base).map V.hom)
  have hn := localSectionDeterminant_pullback_transport q e
    ((SheafOfModules.overFunctor S.ringCatSheaf (q ⁻¹ᵁ U)).mapIso (lieBaseChangeIso q X))
    (fun l => liePLocalOrderAction p (baseScalars s) X α.toRingHom U (Dat.basis l))
    (fun l => liePLocalOrderAction p (baseScalars (q ≫ s)) X' α'.toRingHom (q ⁻¹ᵁ U) (Dat.basis l))
    (fun l => localHomPullback_over_intertwine q (lieBaseChangeIso q X)
      (liePOrderAction p (baseScalars s) X α.toRingHom (Dat.basis l))
      (liePOrderAction p (baseScalars (q ≫ s)) X' α'.toRingHom (Dat.basis l))
      (lieMapP_baseChange q (α (Dat.basis l)).asHom) U) V
  have hd : MvPolynomial.map (q.app V.left).hom
      (liePSectionDeterminant p (baseScalars s) X α.toRingHom e Dat.basis V) =
      liePSectionDeterminant p (baseScalars (q ≫ s)) X' α'.toRingHom f Dat.basis V' := hn
  apply MvPolynomial.map_injective _ (etaleSectionEmbedding q V.left).injective
  rw [hd, hα (q ⁻¹ᵁ U) I f V']
  change MvPolynomial.map (secHom (q ≫ s) (q ⁻¹ᵁ V.left)).hom Dat.determinant =
    MvPolynomial.map (q.app V.left).hom (MvPolynomial.map (secHom s V.left).hom Dat.determinant)
  rw [MvPolynomial.map_map, ← CommRingCat.hom_comp, secHom_comp_app]

#print axioms app_injective_of_etale_surjective
#print axioms determinantCondition_of_intertwines
#print axioms determinantCondition_of_etale_baseChange

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalDatum
