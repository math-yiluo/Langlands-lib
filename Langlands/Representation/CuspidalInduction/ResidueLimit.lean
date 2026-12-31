import Langlands.Representation.CuspidalInduction.RationalLifts
import Langlands.GroupScheme.Rational.TorusPointsPSubgroups
import Langlands.GroupScheme.Rational.ParabolicFunctor
import Langlands.GroupScheme.Dynamic.SplitContractingSubgroup

/-! Defining characteristic in this file is the residue characteristic.
The group of rational points is finite by affine coordinates. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace CuspidalInduction.Residue
open Langlands Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
universe u
variable {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))}

theorem finite_points [Finite k] (hG : IsConnectedReductive G) : Finite (rationalPoints G) := by
  classical
  let _ := hG.isAffineHom
  let _ := hG.smooth
  let _ : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let A := AffineCoordinateRing k G.X
  obtain ⟨s,hs⟩ := (inferInstance : Algebra.FiniteType k A).out
  have inj : Function.Injective (fun f : A →ₐ[k] k => fun x : s => f x) :=
    fun f g eq => AlgHom.ext_of_adjoin_eq_top hs (fun x hx => congrFun eq ⟨x,hx⟩)
  have : Finite (A →ₐ[k] k) := Finite.of_injective _ inj
  let e := (rationalPointEquiv k G.X).trans
    ((affineSchemePointEquiv k G.X k).trans AlgPoint.algHomEquiv)
  exact Finite.of_equiv _ e.symm

variable [IsAffineHom G.X.hom] (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)
    (p : ℕ) [Fact p.Prime] [CharP k p]

theorem contracting_pGroup [LocallyOfFiniteType G.X.hom] :
    IsPGroup p (RationalPoint.unipotent χ) := by
  obtain ⟨n,h⟩ := Dynamic.exists_pow_eq_one_of_mem_unipotent (G := G) p
  exact fun x => ⟨n,Subtype.ext (h χ _ x.val x.property)⟩

theorem limit_trivial {C : GroupScheme (Spec (CommRingCat.of k))}
    {c : C ⟶ G} (hc : (Dynamic.centralizer χ).IsRepresentedBy c)
    (closed : IsClosedSubgroup c) (torus : IsTorus C)
    (H : Subgroup (rationalPoints G)) (le : H ≤ RationalPoint.parabolic χ)
    (hp : IsPGroup p H) : H ≤ RationalPoint.unipotent χ := by
  let _ := closed.isAffineHom
  let _ : IsAffine C.X.left := isAffine_of_isAffineHom C.X.hom
  let e : rationalPoints C ≃* RationalPoint.levi χ := hc.rationalPointsEquiv
  let f := e.symm.toMonoidHom.comp ((RationalPoint.limitHom χ).comp (Subgroup.inclusion le))
  intro x hx
  let a : H := ⟨x,hx⟩
  obtain ⟨n,hn⟩ := hp a
  have hf : f a = 1 := (pow_prime_pow_eq_one_iff_of_isTorus p torus n _).mp
    (by rw [← map_pow,hn,map_one])
  have ker : Subgroup.inclusion le a ∈ (RationalPoint.limitHom χ).ker := by
    rw [MonoidHom.mem_ker]
    apply e.symm.injective
    rw [map_one]
    exact hf
  rw [RationalPoint.ker_limitHom] at ker
  exact ker

end CuspidalInduction.Residue
