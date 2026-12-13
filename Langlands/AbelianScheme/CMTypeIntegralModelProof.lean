import Langlands.AbelianScheme.CMType.Complex
import Langlands.AbelianScheme.CMType.Descent
import Langlands.AbelianScheme.CMType.Padic
import Langlands.AbelianScheme.CMType.LiePolynomial
import Langlands.AbelianScheme.CMType.LieRanks
import Langlands.GroupScheme.Rational.FppfQuotientAction

/-! # Integral CM models with prescribed Lie ranks -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField IsLocalRing Polynomial
open Langlands.LocalGalois

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Langlands.AbelianScheme
namespace CM

private theorem descend_dimension {K k : Type} [Field K] [Field k] [Algebra K k]
    {A : AbelianScheme (Spec (.of k))} {B : AbelianScheme (Spec (.of K))}
    (e : A ≅ (baseChange (Spec.algebraMap K k)).obj B) {d : ℕ}
    (h : A.HasRelativeDimension d) : B.HasRelativeDimension d := by
  obtain ⟨m, hm⟩ := exists_hasRelativeDimension_of_field B
  let C := (baseChange (Spec.algebraMap K k)).obj B
  have hC : SmoothOfRelativeDimension m C.X.hom :=
    B.hasRelativeDimension_baseChange m hm (Spec.algebraMap K k)
  have : IsIso (hom e.hom) :=
    ⟨hom e.inv, congrArg hom e.hom_inv_id, congrArg hom e.inv_hom_id⟩
  have hA : SmoothOfRelativeDimension m A.X.hom := by
    have H : SmoothOfRelativeDimension (0 + m) (hom e.hom ≫ C.X.hom) := inferInstance
    rwa [zero_add, show hom e.hom ≫ C.X.hom = A.X.hom from Over.w (groupHom e.hom).hom.hom] at H
  have : Nonempty A.X.left := ⟨(A.X.hom.surjective (closedPoint k)).choose⟩
  rw [GroupScheme.RelativeRoot.relativeDimension_eq A.X.hom h hA]
  exact hm

variable {O : Type} [Ring O]

-- Compare Lie polynomials directly over the common extension field.
private theorem compare_polynomial {R S F : Type} [CommRing R] [CommRing S] [Field F]
    [IsLocalRing R] [IsLocalRing S] (f : R →+* F) (g : S →+* F)
    {A : AbelianScheme (Spec (.of R))} {B : AbelianScheme (Spec (.of S))}
    (a : O →+* End A) (b : O →+* End B)
    (e : (baseChange (Spec.map (CommRingCat.ofHom f))).obj A ≅
      (baseChange (Spec.map (CommRingCat.ofHom g))).obj B) (x : O)
    (h : (baseChange (Spec.map (CommRingCat.ofHom f))).map (a x).asHom ≫ e.hom =
      e.hom ≫ (baseChange (Spec.map (CommRingCat.ofHom g))).map (b x).asHom) :
    (localAction A a x).charpoly.map f = (localAction B b x).charpoly.map g := by
  exact (charpoly_baseChange f A a x).trans ((charpoly_iso
    (baseChangeOrderAction _ A a) (baseChangeOrderAction _ B b) e x h).trans
    (charpoly_baseChange g B b x).symm)

variable {L : Type} [Field L] [NumberField L] [IsCMField L]

private theorem finiteModel (p : ℕ) [Fact p.Prime] (θ : ℂ →+* PadicAlgCl p)
    (Φ : Global.CMType L) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ_[p] K) (_ : Module.Finite ℚ_[p] K)
      (i : K →ₐ[ℚ_[p]] PadicAlgCl p) (B : AbelianScheme (Spec (.of K))) (b : 𝓞 L →+* End B),
      B.HasRelativeDimension (degree Φ) ∧ ∀ x,
        (localAction B b x).charpoly.map i.toRingHom =
          ∏ σ : {σ : L →+* ℂ // σ ∈ Φ}, (X - C (θ (σ.val x))) := by
  obtain ⟨A, a, _, hd, ha⟩ := complexModel Φ
  let t := Spec.map (CommRingCat.ofHom θ)
  let A' := (baseChange t).obj A
  let a' := baseChangeOrderAction t A a
  obtain ⟨K, _, _, _, _, _, B, b, e, he⟩ := descendAction ℚ_[p] A' a'
  let i := IsScalarTower.toAlgHom ℚ_[p] K (PadicAlgCl p)
  refine ⟨K, inferInstance, inferInstance, inferInstance, i, B, b,
    descend_dimension e (A.hasRelativeDimension_baseChange _ hd t), fun x => ?_⟩
  have h := charpoly_iso a' (baseChangeOrderAction (Spec.algebraMap K (PadicAlgCl p)) B b)
    e x (he x)
  refine (charpoly_baseChange i.toRingHom B b x).trans (h.symm.trans
    ((charpoly_baseChange θ A a x).symm.trans ?_))
  have hx : (localAction A a x).charpoly =
      ∏ σ : {σ : L →+* ℂ // σ ∈ Φ}, (X - C (σ.val x)) := ha x
  rw [hx, Polynomial.map_prod]
  simp only [Polynomial.map_sub, map_X, map_C]

end CM

open CM
attribute [local instance] CM.padicDvr

/-- The diagonal CM type has an integral model with the specified special Lie ranks. -/
theorem cmTypeIntegralModel : CMTypeIntegralModelStatement := by
  intro L _ _ _ p _ θ Φ
  obtain ⟨K, _, _, _, i, B, b, hd, hb⟩ := finiteModel p θ.toRingHom Φ
  have hdeg : 2 * CM.degree Φ = Module.finrank ℚ L := Φ.two_mul_card
  have hlt : CM.degree Φ < Module.finrank ℚ L := by
    have := Module.finrank_pos (R := ℚ) (M := L)
    omega
  obtain ⟨E, G, a, e, hg, he⟩ := goodReduction (extensionIntegers ℚ_[p] K) B b hd hlt
  obtain ⟨j, hj, hjv, hc, hf, hp⟩ := extendTrait p i E
  refine ⟨E.ring, inferInstance, inferInstance, inferInstance, hc, hf, hp, CM.degree Φ,
    G, a, hdeg, hg, ?_⟩
  intro s A α x hx
  refine special_rank θ.toRingHom Φ (j.comp (algebraMap E.ring E.fractionField)) hjv
    A α x hx (localAction G a x).charpoly
    ?_ (charpoly_baseChange (residue E.ring) G a x)
  have h := compare_polynomial (algebraMap K E.fractionField)
    (algebraMap E.ring E.fractionField) b a e x (he x)
  rw [← Polynomial.map_map, ← h, Polynomial.map_map, hj]
  exact hb x

end Langlands.AbelianScheme
