import Langlands.AbelianScheme.Tate.AwayLatticeReflection
import Langlands.AbelianScheme.ConnectedGeometricPointHomFaithfulnessProof

/-! # Faithfulness of the away Tate action over a connected base -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Langlands.AbelianScheme.Tate

open GroupScheme (kernelι)
open GroupScheme.Tate (Index)

variable {S : Scheme.{u}} {p : ℕ} [Fact p.Prime] {A B : AbelianScheme S}

/-- The additive action of prime-local homomorphisms on the rational away Tate modules. -/
def rationalAwayHomPMap (s : Over S) :
    HomP p A B →+ (RationalAway A s p →ₗ[ℚ] RationalAway B s p) :=
  (rationalHomMap s (fun n => n.Coprime p)).toAddMonoidHom.comp
    (homPToHom0 p A B).toAddMonoidHom

variable [IsLocallyNoetherian S] [ConnectedSpace S] {q : ℕ} [Fact q.Prime]

private theorem hom_eq_zero_of_awayTate
    (hq : q.Coprime p) (hu : IsUnit (q : Γ(S, ⊤)))
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S)
    (f : A ⟶ B) (hf : rationalMap (Over.mk s) (fun n => n.Coprime p) f = 0) : f = 0 := by
  let T := Over.mk s
  let i (k : ℕ) : Index (fun n => n.Coprime p) :=
    ⟨q ^ k, pow_pos (Fact.out : q.Prime).pos _, hq.pow_left k⟩
  have hker (k : ℕ) :
      kernelι (GroupScheme.multiplication A.toGrp ((q ^ k : ℕ) : ℤ)) ≫ groupHom f = 1 := by
    apply kernel_comp_eq_one_of_levelMap_eq_zero torsionFiniteEtale s f (q ^ k)
      (i k).property.1 (by simpa only [Nat.cast_pow] using hu.pow k)
    intro y
    obtain ⟨x, rfl⟩ := away_evaluation_surjective_at A s (i k) y
    have hmap : map T (fun n => n.Coprime p) f x = 0 := by
      apply GroupScheme.Tate.away_toRational_injective B.toGrp T p
      rw [map_zero]
      change rationalMap T (fun n => n.Coprime p) f
        (GroupScheme.Tate.toRational A.toGrp T (fun n => n.Coprime p) x) = 0
      rw [hf, LinearMap.zero_apply]
    change evaluation B T (fun n => n.Coprime p) (i k)
      (map T (fun n => n.Coprime p) f x) = 0
    rw [hmap, map_zero]
  have hpt (x : A.X.left) : hom f x = η[B.X].left (A.X.hom x) := by
    let κ := S.residueField (A.X.hom x)
    let K := AlgebraicClosure κ
    let t : Spec (.of K) ⟶ S :=
      Spec.map (CommRingCat.ofHom (algebraMap κ K)) ≫ S.fromSpecResidueField (A.X.hom x)
    have hqK : (q : K) ≠ 0 := by
      have h := hu.map ((t.appTop ≫ (Scheme.ΓSpecIso (.of K)).hom).hom)
      rwa [map_natCast, isUnit_iff_ne_zero] at h
    have ht : (baseChange t).map f = 0 := by
      apply PrimePowerTorsion.hom_eq_zero_of_dense_locus q
        (PrimePowerTorsion.dense_locus_of_ne_zero ((baseChange t).obj A) q hqK)
      intro k
      apply AddMonoidHom.ext
      intro y
      rw [AddMonoidHom.zero_apply]
      apply (GroupScheme.Tate.levelBaseChange t B.toGrp (Over.mk (𝟙 _)) (q ^ k)).injective
      rw [AddEquiv.map_zero]
      exact (GroupScheme.Tate.levelBaseChange_map t (Over.mk (𝟙 _)) (groupHom f) (q ^ k) y).trans
        (levelMap_eq_zero_of_kernel_comp_eq_one f _ (q ^ k) (hker k) _)
    exact hom_apply_eq_of_baseChange_eq_zero t f ht x default
      ((Scheme.Hom.comp_apply _ _ _).trans (Scheme.fromSpecResidueField_apply _ _)).symm
  have hfac := Langlands.AlgebraicGeometry.factorizationOfGlobalFunctions
    A.X.left S B.X.left A.X.hom η[A.X].left (hom f) (Over.w η[A.X])
    (Langlands.AlgebraicGeometry.smoothProperConnectedGlobalFunctions
      A.X.left S A.X.hom A.smooth A.proper A.geometricallyConnected)
    (fun x => by rw [unit_comp_hom f]; exact hpt x)
  rw [unit_comp_hom f] at hfac
  apply Additive.toMul.injective
  apply Grp.hom_ext
  exact Over.OverMorphism.ext hfac

/-- At an algebraically closed point of a connected locally Noetherian base,
the away Tate action detects prime-local homomorphisms if a prime away from
`p` is invertible on the base. -/
theorem rationalAwayHomPMap_injective
    (hq : q.Coprime p) (hu : IsUnit (q : Γ(S, ⊤)))
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S) :
    Function.Injective (rationalAwayHomPMap (p := p) (A := A) (B := B) (Over.mk s)) := by
  let F := rationalAwayHomPMap (p := p) (A := A) (B := B) (Over.mk s)
  apply (injective_iff_map_eq_zero F).mpr
  intro r hr
  obtain ⟨n, f, hf⟩ := exists_primeToP_multiple r
  have hmap := congrArg F hf
  rw [map_nsmul, hr, nsmul_zero] at hmap
  change rationalHomMap (Over.mk s) (fun n => n.Coprime p)
    (homPToHom0 p A B (homToHomP p f)) = 0 at hmap
  rw [homPToHom0_homToHomP, show homToHom0 f = Rationalization.ofHom f from rfl,
    rationalHomMap_ofHom] at hmap
  rw [hom_eq_zero_of_awayTate hq hu s f hmap, map_zero] at hf
  rw [← Nat.cast_smul_eq_nsmul (PrimeLocalIntegers p)] at hf
  exact (PrimeLocalIntegers.isUnit_natCast p n.property.2).smul_left_cancel.mp
    (hf.symm.trans (smul_zero _).symm)

#print axioms rationalAwayHomPMap_injective

end Langlands.AbelianScheme.Tate
