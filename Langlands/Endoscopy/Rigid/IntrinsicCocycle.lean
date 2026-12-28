import Langlands.Endoscopy.Rigid.DeltaIIIOneReduction
import Langlands.Endoscopy.Rigid.TransferFactor

/-! # Comparison of the rigid invariants of two intermediate elements -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Intrinsic

open TwistedConjugacy StableOrbit
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K]
  {W : UExtension F K} {G Z : GroupScheme (Spec (CommRingCat.of F))} {z : Z ⟶ G}
  {t : RigidInnerTwist W G z} {δ δ' : RationalPoint K G}

/-- Two conjugators into the same twisted point give an ordinary stable conjugacy. -/
theorem between (d : StableConjugate t δ) (d' : StableConjugate t δ') (he : d.point = d'.point) :
    ∃ d₀ : StableConjugate (RigidInnerTwist.trivial W G z) δ',
      d₀.point = δ.val ∧ d₀.conj = d.conj⁻¹ * d'.conj := by
  refine ⟨⟨δ.val, δ.property, d.conj⁻¹ * d'.conj, ?_, ?_⟩, rfl, rfl⟩
  · have h := (isoPoints t.iso).injective (d.conj_eq.trans (he.trans d'.conj_eq.symm))
    change d.conj⁻¹ * d'.conj * δ'.val * (d.conj⁻¹ * d'.conj)⁻¹ = δ.val
    rw [mul_inv_rev, inv_inv, mul_assoc d.conj⁻¹, ← mul_assoc _ _ d.conj,
      mul_assoc d.conj⁻¹, ← h, ← mul_assoc d.conj⁻¹, inv_mul_cancel_left, inv_mul_cancel_right]
  · simp only [smul_mul', smul_inv']
    exact d.smooth.inv.mul d'.smooth

/-- Pull back the actual invariant cocycle along the point identification. The band
square supplies the inverse inclusion on the distinguished subgroups. -/
theorem liftInvariant (hz : IsCentral z)
    (hsurj : ∀ i : Level F K, Function.Surjective (levelProj (F := F) (K := K) i))
    (d : StableConjugate t δ) {X : TorusObject F} {e : X.Z ≅ Z} {i : X.S.toGrp ⟶ G}
    (he : X.z ≫ i = e.hom ≫ z)
    {κ : affinePoints X.S.toGrp (CommAlgCat.of F K) →* ↥(pointCentralizer δ.val)}
    (hκ : Function.Bijective κ)
    (hσ : ∀ (σ : K ≃ₐ[F] K) x, κ (σ • x) = σ • κ x)
    (hZ : ∀ x ∈ pointSubgroup K X.z,
      κ x ∈ (pointSubgroup K z).subgroupOf (pointCentralizer δ.val))
    (hi : ∀ x, (κ x).val = affinePointsTarget _ i (CommAlgCat.of F K) x) :
    ∃ a : RigidCocycle W (affinePoints X.S.toGrp (CommAlgCat.of F K)) (pointSubgroup K X.z),
      RigidH1.map W κ hσ hZ (RigidH1.mk W a) = invariant hz hsurj d ∧
      ∀ w, affinePointsTarget _ i (CommAlgCat.of F K) (a.val.val w) =
        d.conj⁻¹ * t.cocycle.val.val w * W.proj w • d.conj := by
  let j := (MulEquiv.ofBijective κ hκ).symm.toMonoidHom
  have hj : ∀ x, κ (j x) = x := fun _ => MulEquiv.ofBijective_apply_symm_apply κ hκ
  have hjσ : ∀ (σ : K ≃ₐ[F] K) x, j (σ • x) = σ • j x := by
    intro σ x
    apply hκ.1
    rw [hj, hσ, hj]
  have hjZ : ∀ x ∈ (pointSubgroup K z).subgroupOf (pointCentralizer δ.val),
      j x ∈ pointSubgroup K X.z := by
    intro x hx
    obtain ⟨a, ha⟩ := (show x.val ∈ pointSubgroup K z from hx)
    refine ⟨affinePointsTarget _ e.inv (CommAlgCat.of F K) a, hκ.1 (Subtype.ext ?_)⟩
    rw [hi, hj, ← ha]
    change a ≫ (e.inv ≫ X.z ≫ i).hom.hom = a ≫ z.hom.hom
    rw [he, Iso.inv_hom_id_assoc]
  let a := mapRigidCocycle W j hjσ hjZ (invariantCocycle hz hsurj d)
  refine ⟨a, congrArg (RigidH1.mk W) (Subtype.ext (Subtype.ext (funext fun w => ?_))), ?_⟩
  · exact hj _
  · intro w
    rw [← hi]
    exact congrArg Subtype.val (hj ((invariantCocycle hz hsurj d).val.val w))

/-- The change in the rigid invariant is the invariant of the intervening ordinary
stable conjugacy. Here `i` and `i'` are the torus inclusions on points. -/
theorem product {S S' : Type*} [CommGroup S] [CommGroup S']
    [MulDistribMulAction (K ≃ₐ[F] K) S] [MulDistribMulAction (K ≃ₐ[F] K) S']
    {A : Subgroup S} {A' : Subgroup S'}
    {i : S →* affinePoints G (CommAlgCat.of F K)}
    {i' : S' →* affinePoints G (CommAlgCat.of F K)} (hi' : Function.Injective i')
    (d : StableConjugate t δ) (d' : StableConjugate t δ')
    (d₀ : StableConjugate (RigidInnerTwist.trivial W G z) δ') (he : d₀.conj = d.conj⁻¹ * d'.conj)
    {φ : S →* S'} (hσ : ∀ (σ : K ≃ₐ[F] K) x, φ (σ • x) = σ • φ x)
    (hZ : ∀ x ∈ A, φ x ∈ A') (hφ : ∀ x, i' (φ x) = d₀.conj⁻¹ * i x * (d₀.conj⁻¹)⁻¹)
    {a : RigidCocycle W S A} {a' a₀ : RigidCocycle W S' A'}
    (ha : ∀ w, i (a.val.val w) = d.conj⁻¹ * t.cocycle.val.val w * W.proj w • d.conj)
    (ha' : ∀ w, i' (a'.val.val w) = d'.conj⁻¹ * t.cocycle.val.val w * W.proj w • d'.conj)
    (ha₀ : ∀ w, i' (a₀.val.val w) = d₀.conj⁻¹ * 1 * W.proj w • d₀.conj) :
    RigidH1.map W φ hσ hZ (RigidH1.mk W a) * RigidH1.mk W a₀ = RigidH1.mk W a' := by
  refine congrArg (RigidH1.mk W) (Subtype.ext (Subtype.ext (funext fun w => hi' ?_)))
  change i' (φ (a.val.val w) * a₀.val.val w) = i' (a'.val.val w)
  rw [map_mul, hφ, ha, ha₀, ha', he, smul_mul', smul_inv']
  group

/-- The product identity on the chosen classes in the two torus objects. -/
theorem changeClass (hz : IsCentral z)
    (hsurj : ∀ i : Level F K, Function.Surjective (levelProj (F := F) (K := K) i))
    (d : StableConjugate t δ) (d' : StableConjugate t δ')
    (d₀ : StableConjugate (RigidInnerTwist.trivial W G z) δ') (he : d₀.conj = d.conj⁻¹ * d'.conj)
    {X Y : TorusObject F} {e : X.Z ≅ Z} {e' : Y.Z ≅ Z} {i : X.S.toGrp ⟶ G} {i' : Y.S.toGrp ⟶ G}
    (h : X.z ≫ i = e.hom ≫ z) (h' : Y.z ≫ i' = e'.hom ≫ z)
    {κ : affinePoints X.S.toGrp (CommAlgCat.of F K) →* ↥(pointCentralizer δ.val)}
    {κ' : affinePoints Y.S.toGrp (CommAlgCat.of F K) →* ↥(pointCentralizer δ'.val)}
    (hκ : Function.Bijective κ) (hκ' : Function.Bijective κ')
    (hi : ∀ x, (κ x).val = affinePointsTarget _ i (CommAlgCat.of F K) x)
    (hi' : ∀ x, (κ' x).val = affinePointsTarget _ i' (CommAlgCat.of F K) x)
    {hσ : ∀ (σ : K ≃ₐ[F] K) x, κ (σ • x) = σ • κ x}
    {hσ' : ∀ (σ : K ≃ₐ[F] K) x, κ' (σ • x) = σ • κ' x}
    {hZ : ∀ x ∈ pointSubgroup K X.z,
      κ x ∈ (pointSubgroup K z).subgroupOf (pointCentralizer δ.val)}
    {hZ' : ∀ x ∈ pointSubgroup K Y.z,
      κ' x ∈ (pointSubgroup K z).subgroupOf (pointCentralizer δ'.val)}
    {c : SchemeRigidH1 W X.z} {c' : SchemeRigidH1 W Y.z}
    (hc : RigidH1.map W κ hσ hZ c = invariant hz hsurj d)
    (hc' : RigidH1.map W κ' hσ' hZ' c' = invariant hz hsurj d')
    {φ : X.S ⟶ Y.S} {g : X.Z ⟶ Y.Z} (hg : X.z ≫ CommGroupScheme.groupHom φ = g ≫ Y.z)
    (hφ : ∀ x, affinePointsTarget _ i' (CommAlgCat.of F K)
      (affinePointsTarget _ (CommGroupScheme.groupHom φ) (CommAlgCat.of F K) x) =
        d₀.conj⁻¹ * affinePointsTarget _ i (CommAlgCat.of F K) x * (d₀.conj⁻¹)⁻¹) :
    ∃ c₀ : SchemeRigidH1 W Y.z, RigidH1.map W κ' hσ' hZ' c₀ = invariant hz hsurj d₀ ∧
      c' = schemeMap W X.z Y.z (CommGroupScheme.groupHom φ) g hg c * c₀ := by
  obtain ⟨a, ha, va⟩ := liftInvariant hz hsurj d h hκ hσ hZ hi
  obtain ⟨a', ha', va'⟩ := liftInvariant hz hsurj d' h' hκ' hσ' hZ' hi'
  obtain ⟨a₀, ha₀, va₀⟩ := liftInvariant hz hsurj d₀ h' hκ' hσ' hZ' hi'
  have inj : Function.Injective (affinePointsTarget _ i' (CommAlgCat.of F K)) := by
    intro x y hxy
    exact hκ'.1 (Subtype.ext ((hi' x).trans (hxy.trans (hi' y).symm)))
  refine ⟨_, ha₀, ?_⟩
  rw [RigidH1.map_injective W κ hσ hZ hκ (hc.trans ha.symm),
    RigidH1.map_injective W κ' hσ' hZ' hκ' (hc'.trans ha'.symm)]
  unfold schemeMap
  exact (product inj d d' d₀ he _ _ hφ va va' va₀).symm

end Langlands.Endoscopy.Rigid.Intrinsic
