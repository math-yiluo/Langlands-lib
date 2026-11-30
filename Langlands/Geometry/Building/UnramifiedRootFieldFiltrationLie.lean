import Langlands.Geometry.Building.RootFieldFiltrationLie
import Langlands.Geometry.Building.MaximalUnramifiedBuildingExistence
import Langlands.BruhatTits.IntegralModels.RootDepthKernelNoHigher

/-! # Root-field Lie lattices of root filtration groups over the maximal unramified field -/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Geometry.Building Langlands.LocalGalois.Separable

namespace Langlands.BruhatTits.IntegralModels

attribute [local instance] rootsGaloisAction

/-- **Root filtration groups of a quasi-split group in root-field coordinates.** For a relative
root `b` without higher multiples of a quasi-split connected reductive group over a field with
a surjective discrete valuation with Henselian valuation ring, and an `ω`-compatible apartment
class, there are a finite separable extension `E/k`, a `k`-linear identification of `E` with
the root weight space and a constant `c` such that a point of `U_b(k)` lies in `U_{b,x,r}`
exactly when its intrinsic Lie vector corresponds to an element of the valuation-depth lattice
of `E` at depth `r - c`. -/
theorem quasiSplit_exists_rootPointLieEquiv_filtration_iff
    {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    [Smooth G.X.hom] (hG : IsConnectedReductive G) (hQS : IsQuasiSplit G)
    {S : CommGroupScheme (Spec (CommRingCat.of k))} (i : S.toGrp ⟶ G) [Mono i.hom.hom.left]
    (hi : IsMaximalSplitTorus i)
    (v : Valuation k (WithZero (Multiplicative ℤ))) (hv : Function.Surjective v)
    (hH : HenselianLocalRing v.valuationSubring)
    (D : KPApartmentData i (IntegerValuation.order v)) (C : CentralizerDatum i)
    (hD : IntegerValuation.IsOmegaCompatible v D C) (x : D.Apartment) (b : relativeRoots i)
    (hhigh : RelativeRoot.HasNoHigherRoots i b) :
    ∃ (E : Type u) (_ : Field E) (_ : Algebra k E) (_ : Algebra.IsSeparable k E)
      (_ : FiniteDimensional k E) (Lin : E ≃ₗ[k] weightSpace i b) (c : ℝ),
      ∀ (r : ℝ) (g : rootGroupPoints i b),
        (g : rationalPoints G) ∈ D.filtration x b r ↔
          Lin.symm (RelativeRoot.rootPointLieEquiv hi.1.1 i b.2.1 hhigh
              (Additive.ofMul g)) ∈
            FieldTheory.henselianSeparableDepthLattice v hH E (r - c) := by
  have : LocallyOfFiniteType G.X.hom := inferInstance
  obtain ⟨Z, j, hj, hjc⟩ := fieldCentralizerRepresentability k S G hi.1.1.isAffineHom i
  have hZ : IsTorus Z := isTorus_of_quasiSplit_torusCentralizer
    quasiSplitTorusCentralizerExistence maximalSplitTorusConjugacy hQS hi hj
  let T : CommGroupScheme (Spec (CommRingCat.of k)) :=
    { Z with comm := hZ.isCommMonObj }
  let jT : T.toGrp ⟶ G := j
  let t : S ⟶ T := Additive.ofMul (torusCentralizerFactor i hj)
  have : IsAffineHom T.toGrp.X.hom := hjc.isAffineHom
  have : LocallyOfFiniteType T.toGrp.X.hom := hjc.locallyOfFiniteType
  have : IsAffine T.toGrp.X.left := isAffine_of_isAffineHom T.toGrp.X.hom
  have : IsAffineHom S.toGrp.X.hom := hi.1.1.isAffineHom
  have : IsAffine S.toGrp.X.left := isAffine_of_isAffineHom S.toGrp.X.hom
  have hit : CommGroupScheme.groupHom t ≫ jT = i := torusCentralizerFactor_comp i hj
  have hself : torusCentralizer jT = SubgroupFunctor.range jT :=
    le_antisymm ((torusCentralizer_le_of_factor jT i (torusCentralizerFactor i hj)
      (torusCentralizerFactor_comp i hj)).trans hj.2.symm.le) (range_le_torusCentralizer jT)
  have hjm : IsMaximalTorus jT := isMaximalTorus_of_torusCentralizer_eq hZ hjc hself
  obtain ⟨L, _, _, _, _, hK⟩ := torusFiniteGaloisSplitting k Z hZ
  have hjK := isMaximalTorus_baseChange_of_torusCentralizer_eq L hZ hjc hself
  have : Algebra.IsAlgebraic k L := Algebra.IsAlgebraic.of_finite k L
  obtain ⟨J, _, P, hP, -⟩ := rootDatumExistence L
    ((GroupScheme.baseChange (algebraBaseMap k L)).obj G)
    (hG.baseChange_of_algebraicExtension (K := L))
    ((CommGroupScheme.baseChange (algebraBaseMap k L)).obj T) hK
    ((GroupScheme.baseChange (algebraBaseMap k L)).map jT) hjK
  have hmaxf : IsMaximalSplitTorus (CommGroupScheme.groupHom t ≫ jT) := hit ▸ hi
  have hcent' : (torusCentralizer (CommGroupScheme.groupHom t ≫ jT)).IsRepresentedBy jT :=
    hit ▸ hj
  have ha' : (b : characterLattice S) ∈ relativeRoots (CommGroupScheme.groupHom t ≫ jT) := by
    rw [hit]
    exact b.2
  have hne := rootRestrictionFiber_nonempty k L jT t hi.1.1 hK ⟨b, ha'⟩
  have horbit := rootOrbit_eq_restrictionFiber_of_torusCentralizer k L t jT
    hmaxf hjc hcent' hK hP b hne.some_mem
  exact exists_rootPointLieEquiv_filtration_iff' k L t jT v hv hH hG hjm hi.1.1 i hit hi hjc hj
    hK hjK b.2 hhigh hne.some hne.some_mem horbit D C hD x

end Langlands.BruhatTits.IntegralModels
