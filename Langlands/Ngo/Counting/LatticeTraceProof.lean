import Langlands.Ngo.Counting.LatticeTrace
import Langlands.Ngo.Counting.SchemeTraceProof
import Langlands.Ngo.Counting.LatticeActionProof
import Langlands.Ngo.Counting.LatticeGroupProof
import Langlands.Ngo.Counting.GeometricStabilizerProof
import Langlands.Ngo.Counting.TwistedClassProof
import Langlands.GroupScheme.FiniteFieldTorsorPoint.NeutralPointsProof
import Langlands.CategoryTheory.GroupoidPresentationProof

/-! # Weighted Frobenius trace after passage to a lattice quotient -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint Langlands.GroupTheory Langlands.GroupoidCardinality
open Langlands.AlgebraicGeometry.PointTopology

universe u v

namespace LatticeTrace

/-- An element mapping to the neutral component differs from a lattice element
by a Lang coboundary. This gives the kernel inclusion for descent. -/
private theorem factor {P B D : Type u} [CommGroup P] [CommGroup B] [CommGroup D]
    (σ : P ≃* P) (c : P →* B) (L : Subgroup P) (r : B →* D)
    (hLang : ∀ x, c x = 1 → ∃ h, c h = 1 ∧ h * (σ h)⁻¹ = x)
    (hr : Function.Surjective r) (hker : r.ker = L.map c) (hc : Function.Surjective c)
    {A : Type v} [CommGroup A] (χ : TwistCoinvariants σ →* A)
    (hL : ∀ g ∈ L, χ (twistClass σ g) = 1) :
    ∃ ξ : D →* A, ∀ g, ξ (r (c g)) = χ (twistClass σ g) := by
  let j := r.comp c
  let ψ := χ.comp (twistClass σ)
  have hj : j.ker ≤ ψ.ker := by
    intro g hg
    have hg' : c g ∈ L.map c := hker ▸ (show c g ∈ r.ker from hg)
    obtain ⟨l, hl, he⟩ := hg'
    obtain ⟨h, -, hh⟩ := hLang (g * l⁻¹) (by rw [map_mul, map_inv, he, mul_inv_cancel])
    have hcl : twistClass σ (g * l⁻¹) = 1 :=
      (QuotientGroup.eq_one_iff (N := (twistChange σ).range) _).mpr ⟨h, hh⟩
    rw [map_mul, map_inv, mul_inv_eq_one] at hcl
    change χ (twistClass σ g) = 1
    rw [hcl, hL l hl]
  refine ⟨j.liftOfSurjective (hr.comp hc) ⟨ψ, hj⟩, fun g => ?_⟩
  exact MonoidHom.liftOfRightInverse_comp_apply j _ _ ⟨ψ, hj⟩ g

variable {k : Type u} [Field k] [Finite k]
  {G Q : CommGroupScheme (Spec (.of k))}
  [LocallyOfFiniteType Q.X.hom]

/-- Identify the rational neutral factor using the isomorphism over the base field. -/
private theorem neutral_card [LocallyOfFiniteType G.X.hom]
    (e : finiteTypeIdentityComponent G.toGrp ≅ finiteTypeIdentityComponent Q.toGrp) :
    Nat.card (FixedKernel (componentProjection k G) (geometricFrobeniusOnPoints k G.toGrp)) =
      Nat.card (affinePoints (finiteTypeIdentityComponent Q.toGrp) (CommAlgCat.of k k)) := by
  obtain ⟨i, -⟩ := (neutralPoint k G).2.2.2.2.2
  exact Nat.card_congr (i.symm.trans
    (Iso.homCongr (Iso.refl _) ((Grp.forget (Over (Spec (.of k)))).mapIso e)))

/-- Transport the factored character to the cohomological field and check invariance
by lifting each geometric point of the quotient. -/
private theorem descend (ℓ : ℕ) [Fact ℓ.Prime] (q : G.toGrp ⟶ Q.toGrp)
    (hf : Function.Surjective (geometricHom k G Q q))
    {K : Type v} [Field K] (eK : PadicAlgCl ℓ ≃+* K)
    (χ : TwistCoinvariants (geometricFrobeniusOnPoints k G.toGrp) →* Kˣ)
    (ρ : componentGroup k Q →* Kˣ)
    (hρ : ∀ g, ρ (componentProjection k Q (geometricHom k G Q q g)) =
      χ (twistClass (geometricFrobeniusOnPoints k G.toGrp) g))
    (hχ : let σ := geometricFrobeniusOnPoints k G.toGrp
          ∀ g, χ (twistClass σ (σ g)) = χ (twistClass σ g)) :
    ∃ ξ, IsDescendedCharacter ℓ k G Q q eK χ ξ := by
  let ξ := (Units.map eK.symm.toMonoidHom).comp ρ
  refine ⟨ξ, ?_, ?_⟩
  · intro y
    obtain ⟨g, rfl⟩ := hf y
    have hF : geometricFrobeniusOnPoints k Q.toGrp (geometricHom k G Q q g) =
        geometricHom k G Q q (geometricFrobeniusOnPoints k G.toGrp g) :=
      DFunLike.congr_fun (affinePointsTarget_naturality G.toGrp q
        (CommAlgCat.ofHom (FiniteField.geometricFrobenius k (AlgebraicClosure k)).toAlgHom)) g
    rw [hF]
    exact congrArg (Units.map eK.symm.toMonoidHom)
      ((hρ _).trans ((hχ g).trans (hρ g).symm))
  · intro g
    rw [← hρ g]
    exact eK.apply_symm_apply _

end LatticeTrace

/-- The trace formula for the action of a lattice quotient gives the weighted
trace for the original twisted points. -/
theorem latticeTrace : LatticeTraceStatement.{u, v} := by
  intro ℓ _ k _ _ _ _ _ _ G Q _ _ _ _ L q hq X Y _ _ _ _ a π ha hπ
  let := geometricAction k G a
  let σ := geometricFrobeniusOnPoints k G.toGrp
  let c := componentProjection k G
  let d := componentProjection k Q
  obtain ⟨-, -, hf, -, ⟨i, -⟩, ⟨r, hr, hker, hcomp⟩, -⟩ := latticeGroup k G L Q q hq
  obtain ⟨b, hb, -, e, he, -, hmass⟩ := latticeAction.{u, 0} k G Q L q hq X Y a π ha hπ
  let := geometricAction k Q b
  obtain ⟨hQ, hformula⟩ := schemeTrace ℓ k Q Y b
  obtain ⟨hG, hpull⟩ := hmass hQ
  obtain ⟨cl, hcl, hweight⟩ := twistedClass.{u, u, v} (geometricPoints k G)
    (RingPoint k X (AlgebraicClosure k)) σ (pointFrobenius k X) (geometricAction_frobenius k G a)
    (fun x => ((finiteFieldPoint k X).2.1 x).2) (fun x => (geometricStabilizer k G X a ha x).2.1)
  refine ⟨b, hG, cl, hb, hcl, ?_⟩
  intro K _ eK κ χ hext hL
  obtain ⟨hχ, hw⟩ := hweight K κ χ hext
  obtain ⟨ρ, hρ⟩ := LatticeTrace.factor σ c L.points r (neutralPoint k G).2.2.2.1
    hr hker (QuotientGroup.mk'_surjective _) χ hL
  obtain ⟨ξ, hξ⟩ := LatticeTrace.descend ℓ q hf eK χ ρ
    (fun g => by rw [← hcomp g, hρ]) hχ
  obtain ⟨F, hF, htr⟩ := hformula ξ hξ.1
  refine ⟨ξ, hξ, F, hF, ?_⟩
  let w := twistWeight (geometricFrobeniusOnPoints k Q.toGrp) (pointFrobenius k Y)
    (geometricAction_frobenius k Q b) (ξ.comp d) hξ.1
  have hw' : (w.pullback e.functor).map eK = classWeight cl κ := by
    rw [← hw]
    unfold Weight.map twistWeight
    congr 1
    funext z
    change eK (ξ (d (e.functor.obj z).back.twist) : PadicAlgCl ℓ) =
      (χ (twistClass σ z.back.twist) : K)
    rw [(he z).2]
    exact hξ.2 _
  have heq : eK (weightedCard hQ w) = weightedCard hG (classWeight cl κ) := by
    rw [← hpull (PadicAlgCl ℓ) w, ← hw']
    exact presentation.{u, u, 0, 0, v}.2 _ hG _ _ eK.toRingHom _
  rw [← htr, map_mul, map_natCast, LatticeTrace.neutral_card i, heq]

end Langlands.Ngo.Counting
