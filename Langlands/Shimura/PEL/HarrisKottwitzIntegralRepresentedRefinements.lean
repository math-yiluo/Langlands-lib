import Langlands.Shimura.PEL.HarrisKottwitzTameRelativeRepresentability

/-! # Represented tame refinements of integral Harris moduli -/

noncomputable section

open NumberField CategoryTheory AlgebraicGeometry
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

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
    {P : Prerequisites.{0}} {h : Global.RationalProfiniteIntegerAdeleComparison}
    {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {U W : TameLevel D p}

namespace IntegralRepresentation

/-- Relative finite étale representability over a represented small level
produces an integral representative at the refined level. -/
theorem exists_finiteEtale_refinement (r : IntegralRepresentation Dat P hAway compatibility W)
    (f : U ⟶ W) (hW : TameLevelSufficientlySmall D p W) :
    ∃ r' : IntegralRepresentation Dat P hAway compatibility U,
      IsFinite (r'.levelMap f r).hom.left ∧ Etale (r'.levelMap f r).hom.left := by
  have hr := integralLevelMapRelativelyFiniteEtale (Dat := Dat) (P := P)
    (hAway := hAway) (compatibility := compatibility) f hW
  let Z := hr.rep.pullback r.represents.hom
  let a := hr.rep.fst r.represents.hom
  let b := hr.rep.snd r.represents.hom
  have hpb := hr.rep.isPullback r.represents.hom
  let : IsIso a := hpb.isIso_fst_of_isIso
  let r' : IntegralRepresentation Dat P hAway compatibility U := ⟨Z, asIso a⟩
  have hb : r'.levelMap f r = b := by
    apply (uliftYoneda.{1} (C := PrimeLocalBases K p)).map_injective
    rw [r'.uliftYoneda_map_levelMap]
    change a ≫ (WithAwayLevel.classTowerPresheaf Dat P hAway compatibility).flip.map f ≫
      r.represents.inv = uliftYoneda.{1}.map b
    rw [← Category.assoc, hpb.w, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  refine ⟨r', ?_⟩
  rw [hb]
  exact hr.property_snd r.represents.hom

/-- The isomorphism over the prime-local base between two integral representatives
induced by their representing isomorphisms. -/
def schemeIso (r r' : IntegralRepresentation Dat P hAway compatibility U) :
    r.scheme ≅ r'.scheme :=
  (ULiftYoneda.fullyFaithful.{1} (PrimeLocalBases K p)).preimageIso
    (r.represents ≪≫ r'.represents.symm)

/-- Separatedness and finite type over the prime-local base are independent
of the choice of integral representative. -/
theorem structureMap_properties_of (r r' : IntegralRepresentation Dat P hAway compatibility U)
    (hr : IsSeparated r.structureMap ∧ LocallyOfFiniteType r.structureMap ∧
      QuasiCompact r.structureMap) :
    IsSeparated r'.structureMap ∧ LocallyOfFiniteType r'.structureMap ∧
      QuasiCompact r'.structureMap := by
  let e := r'.schemeIso r
  let F : PrimeLocalBases K p ⥤ Scheme.{0} := ObjectProperty.ι _ ⋙ Over.forget _
  have : IsIso e.hom.hom.left := inferInstanceAs (IsIso (F.map e.hom))
  have he : e.hom.hom.left ≫ r.structureMap = r'.structureMap := Over.w e.hom.hom
  have : IsSeparated r.structureMap := hr.1
  have : LocallyOfFiniteType r.structureMap := hr.2.1
  have : QuasiCompact r.structureMap := hr.2.2
  rw [← he]
  exact ⟨inferInstance, inferInstance, inferInstance⟩

#print axioms exists_finiteEtale_refinement
#print axioms structureMap_properties_of

end IntegralRepresentation

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
