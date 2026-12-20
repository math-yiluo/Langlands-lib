import Langlands.Endoscopy.Weighted.RegularModelTower
import Langlands.Endoscopy.Weighted.ModelTowerProof
import Langlands.GroupScheme.AlgebraicFundamentalGroupConjugatorExistence
import Langlands.GroupScheme.Rational.SplitRankTransport

/-! # Geometric support and the volume test on regular model towers -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RationalLie

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Langlands.Endoscopy.Nonstandard Langlands.Ngo.Nonstandard GeometricLie StableOrbit
open scoped ValuativeRel CategoryTheory.MonObj

universe u v w r s t i j k l

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ]
  {A : BasedDatum.{w,r,l}} {ρ : Γ →* A.datum.Aut} {S : Set A.I}
  {π : UnramifiedQuotient F Γ} {b : RegularParameter π ρ S}
  {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine T.X.left]

local notation "K" => SeparableClosure F

section

variable {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [IsAffineHom M.X.hom] {X : ToralPoint A (SeparableClosure F)} {e : A.X ≃ₗ[ℤ] geometricCharacters T}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- A toral representative gives one for every rational class in the geometric
orbit after applying a closed embedding, in particular a Levi inclusion. -/
theorem HasToralRepresentative.of_levi [LocallyOfFiniteType M.X.hom] {y : Space M}
    (hy : HasToralRepresentative X e (G := M) y) {i : M ⟶ G} (hi : IsClosedSubgroup i)
    (P : LieClassPoints (Points K M) (extend K M y))
    (c : RationalClasses (Points K M) (extend K M y)) :
    HasToralRepresentative X e (point K M i y P c) := by
  let : IsAffineHom T.toGrp.X.hom := isAffineHom_of_isAffine _
  obtain ⟨j, ξ, m, hj, he, hm⟩ := hy
  obtain ⟨g, hg⟩ := conjugate_point K i y P c 1 m
  rw [one_smul, hm, ← LinearMap.comp_apply, ← Lie.targetMapLinear_comp] at hg
  refine ⟨j ≫ i, ξ, g, ?_, he, hg⟩
  rw [Functor.map_comp]
  exact hj.comp (hi.baseChange (b := algebraBaseMap F K))

/-- Undo the rational conjugation after extension to the separable closure,
then test every character of the toral representative. -/
theorem HasToralRepresentative.integral (h : ToralIntegralStatement.{u}) (hT : IsTorus T.toGrp)
    (hx : toralOrbit S X = b.val) {x : Space G} (ht : HasToralRepresentative X e (G := G) x)
    (B : IntegralModel ↥𝒪[F] F G) (g : rationalPoints G) (hg : g • x ∈ lattice B) : b.Integral := by
  let : IsAffineHom T.toGrp.X.hom := isAffineHom_of_isAffine _
  obtain ⟨j, ξ, m, hj, he, hm⟩ := ht
  let a : Points K G := Lie.affineMap G (Algebra.ofId F K) (AffineWeil.sectionsCoeffEquiv F G g)
  have hg' : (extend K G (g • x)).val = a • (extend K G x).val :=
    adjoint_naturality G (Algebra.ofId F K) (AffineWeil.sectionsCoeffEquiv F G g) x
  refine (b.integral_iff hx).mpr fun χ => ?_
  rw [he]
  refine h F G B T j (AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure T hT)
    hj _ hg ξ (m * a⁻¹) ?_ (e χ)
  change (m * a⁻¹) • (extend K G (g • x)).val = _
  rw [hg', mul_smul, inv_smul_smul]
  exact hm

end

/-- Toral representatives and toral integrality imply support. Independently,
reduction from the common torus is equivalent to the stabilizer volume tests. -/
theorem regularModelTowerStatement (X : ToralPoint A K) (hx : toralOrbit S X = b.val)
    (e : A.X ≃ₗ[ℤ] geometricCharacters T) (hT : IsTorus T.toGrp) (hc : ToralChart S ρ π.proj X e)
    {α : Type s} (H : StableTower.{s,t} α) (N : α → ModelNode.{u,i,j,k} T)
    (p : ∀ a, (N a).Realized) (root : α) :
    RegularModelTowerStatement X hx e hT hc H N p root := by
  constructor
  · intro h ht a c g hg
    exact HasToralRepresentative.integral h hT hx (ht a c) (N a).model g hg
  · intro m
    constructor
    · rintro ⟨dt, hd, hm⟩ a
      exact ((N a).induced_iff_normalized e hT (p a) dt hd (m a)).mp (hm a)
    · intro hm
      obtain ⟨dt, hd, _⟩ := (reductionHaar e hT).2.1
      exact ⟨dt, hd, fun a =>
        ((N a).induced_iff_normalized e hT (p a) dt hd (m a)).mpr (hm a)⟩

end Langlands.Endoscopy.Weighted.RationalLie
