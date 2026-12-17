import Langlands.Ngo.Local.AffineSpringer
import Langlands.Ngo.ToralScalarExtensionProof
import Langlands.Ngo.GoodCharacteristicProof

/-! # Algebra coordinates of a characteristic parameter on a geometric disc -/

noncomputable section
set_option autoImplicit false
universe u v z

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped TensorProduct

namespace Langlands.Ngo.Local

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section

variable {ι : Type v} [Finite ι] {X : Type u} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}

theorem goodCharacteristic_extension {b : P.Base} (h : GoodCharacteristic k b) :
    GoodCharacteristic K b := by
  unfold GoodCharacteristic at *
  rwa [← Algebra.ringChar_eq k K]

private theorem invariant_extension (P : RootDatum ι X Y) :
    ∃ e : K ⊗[k] (toralInvariants k P) ≃ₐ[K] toralInvariants K P,
      ∀ f, e (1 ⊗ₜ[k] f) = invariantScalarMap k K P f := by
  have := finite_weylGroup P
  exact (toralScalarExtension k K X ι Y P (.inl inferInstance)).2

/-- Extend an invariant polynomial evaluation to the residue field of the disc. -/
def extendArc (a : toralInvariants k P →ₐ[k] PowerSeries K) :
    toralInvariants K P →ₐ[K] PowerSeries K :=
  (AlgHom.liftEquiv k K _ _ a).comp
    (invariant_extension (k := k) (K := K) P).choose.symm.toAlgHom

@[simp] theorem extendArc_apply (a : toralInvariants k P →ₐ[k] PowerSeries K)
    (f : toralInvariants k P) :
    extendArc a (invariantScalarMap k K P f) = a f := by
  rw [← (invariant_extension (k := k) (K := K) P).choose_spec f]
  simp only [extendArc, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    AlgEquiv.symm_apply_apply, AlgHom.liftEquiv_tmul, one_smul]

end

variable {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  (p : SplitPinning G) (a : DiscParameter K p)

/-- The homomorphism of coordinate rings determined by the parameter. -/
def discCoordinates : toralInvariants k p.rootDatum →ₐ[k] PowerSeries K where
  toRingHom := (Spec.preimage a.left).hom
  commutes' r := by
    have h : CommRingCat.ofHom (algebraMap k (toralInvariants k p.rootDatum)) ≫
        Spec.preimage a.left =
        CommRingCat.ofHom ((PowerSeries.C (R := K)).comp (algebraMap k K)) := by
      apply Spec.map_injective
      rw [Spec.map_comp]
      erw [Spec.map_preimage]
      exact Over.w a
    exact (congrArg (fun f => f.hom r) h).trans PowerSeries.algebraMap_apply.symm

theorem discCoordinates_spec :
    Spec.map (CommRingCat.ofHom (discCoordinates p a).toRingHom) = a.left :=
  Spec.map_preimage _

/-- The geometric arc associated to a parameter defined over the ground field. -/
def discArc : toralInvariants K p.rootDatum →ₐ[K] PowerSeries K :=
  extendArc (discCoordinates p a)

theorem discArc_discriminant :
    discArc p a (rootDiscriminant K p.rootDatum) =
      discCoordinates p a (rootDiscriminant k p.rootDatum) := by
  rw [← invariantScalarMap_discriminant k K p.rootDatum]
  exact extendArc_apply _ _

theorem discArc_regular (ha : GenericRegular p a) :
    discArc p a (rootDiscriminant K p.rootDatum) ≠ 0 := by
  rw [discArc_discriminant]
  unfold GenericRegular at ha
  rw [← discCoordinates_spec p a] at ha
  let x : PrimeSpectrum (LaurentSeries K) := ⟨⊥, Ideal.isPrime_bot⟩
  have hx := ha (Set.mem_range_self x)
  change algebraMap (PowerSeries K) (LaurentSeries K)
    (discCoordinates p a (rootDiscriminant k p.rootDatum)) ∉ (⊥ : Ideal (LaurentSeries K)) at hx
  intro h
  exact hx (by rw [h, map_zero]; exact Ideal.zero_mem _)

end Langlands.Ngo.Local
