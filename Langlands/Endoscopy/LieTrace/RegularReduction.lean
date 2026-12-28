import Langlands.Endoscopy.LieTrace.OrdinaryUnit
import Langlands.Endoscopy.LieKernel.RegularGeneric
import Langlands.Endoscopy.Weighted.HyperspecialCentralizer
import Langlands.GroupScheme.IntegralModel.MaximalTorusDimension

/-! # Ordinary Lie unit normalization at regular semisimple reductions -/

noncomputable section
universe u

namespace Langlands.Endoscopy.LieTrace

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieKernel
open scoped ValuativeRel GroupScheme.Lie.FieldLie

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 900000

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom]

theorem lieCentralizerDimension_eq_of_isRepresentedBy [LocallyOfFiniteType G.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom T.toGrp.X.hom]
    {i : T.toGrp ⟶ G} {x : Space G}
    (h : (Lie.elementCentralizer G x.toMul).IsRepresentedBy i) :
    lieCentralizerDimension F x = Lie.dimension T.toGrp := by
  have : Mono i.hom.hom := h.1
  unfold lieCentralizerDimension
  rw [← RegularGeneric.elementCentralizerLie_eq_ker x, Lie.elementCentralizerLie,
    SubgroupFunctor.lie_eq_range _ _ i h, LinearMap.finrank_range_of_inj
      (Lie.targetMapLinear_injective i F)]
  rfl

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (M : IntegralModel ↥𝒪[F] F G)

/-- The given integral vector reduces to a regular semisimple element of the
actual special fibre, in the same convention as on the generic fibre. -/
def RegularReduction (x : Space G) (hx : x ∈ hyperspecialLattice M) : Prop :=
  Regular M.specialFibre (hyperspecialReduction M x hx)

variable [LocallyOfFiniteType G.X.hom]

theorem lieCentralizerDimension_eq_of_regularReduction (hM : IsReductive M.group)
    {x : Space G} (hx : x ∈ hyperspecialLattice M) (hr : Regular G x)
    (hs : RegularReduction M x hx) :
    lieCentralizerDimension F x =
      lieCentralizerDimension (IsLocalRing.ResidueField ↥𝒪[F]) (hyperspecialReduction M x hx) := by
  have hG₀ : IsConnectedReductive M.specialFibre :=
    hM.isConnectedReductive_baseChange (IntegralModel.residueBaseMap ↥𝒪[F])
  have := hG₀.smooth
  obtain ⟨T, i, hi, ht⟩ := hr.2
  obtain ⟨U, j, hj, hu⟩ := hs.2
  have := hi.2.1.isAffineHom
  have := hj.2.1.isAffineHom
  exact (lieCentralizerDimension_eq_of_isRepresentedBy ht).trans
    ((M.maximalTorus_lieDimension_eq hM hi hj).trans
      (lieCentralizerDimension_eq_of_isRepresentedBy hu).symm)

theorem discriminantFactor_of_regularReduction (hM : IsReductive M.group)
    {x : Space G} (hx : x ∈ hyperspecialLattice M) (hr : Regular G x)
    (hs : RegularReduction M x hx) : lieDiscriminantFactor F x = 1 := by
  have := hM.smooth
  exact (hyperspecial_factor_eq_one_iff_dimension M x hx).mpr
    ⟨lieCentralizerDimension_eq_of_regularReduction M hM hx hr hs, hs.1⟩

variable {K : Type u} [Field K] [Algebra F K] [IsSepClosure F K]
  {S H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
  {C : OrdinaryContext K G S H} {D : OrdinaryData G H}

/-- The unit-discriminant normalization used for the ordinary Lie unit equation
implies the regular-reduction value at each matching pair. -/
theorem factor_of_regularReduction (hM : IsReductive M.group) (hD : OrdinaryGeometry C D)
    (hn : ∀ y x, D.image y x → x ∈ hyperspecialLattice M → lieDiscriminantFactor F x = 1 →
      D.Δ y x = 1)
    {y : Space H} {x : Space G} (hm : D.image y x) (hx : x ∈ hyperspecialLattice M)
    (hs : RegularReduction M x hx) : D.Δ y x = 1 := by
  obtain ⟨d⟩ := (hD.2.1 y x).mp hm
  exact hn y x hm hx (discriminantFactor_of_regularReduction M hM hx d.X.regular hs)

end Langlands.Endoscopy.LieTrace
