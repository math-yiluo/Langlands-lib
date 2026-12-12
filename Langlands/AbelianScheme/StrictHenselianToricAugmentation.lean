import Langlands.AbelianScheme.StrictHenselianToricKernelAugmentationProof
import Langlands.AbelianScheme.SplitSemiabelianTateRankProof
import Langlands.AbelianScheme.Tate.InvariantRationalPairingProof
import Langlands.AbelianScheme.Tate.GeometricPrimeAdicRankProof
import Langlands.AbelianScheme.StructureCohomologyVanishing
import Langlands.AbelianScheme.NeronTorusRank
import Langlands.CommutativeAlgebra.StrictlyHenselianKummerUnits
import Langlands.GroupScheme.KernelPresentation
import Langlands.LinearAlgebra.AugmentationSubmoduleRank

/-! # The toric Tate module as the monodromy augmentation -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing
open Langlands.AlgebraicGeometry.FiniteEtale

namespace Langlands.AbelianScheme

section

variable {W L : Type u} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
  [HenselianLocalRing W] [IsSepClosed (ResidueField W)]
  [Field L] [Algebra W L] [IsFractionRing W L]
  {A : AbelianScheme (Spec (.of L))}
  (N : NeronModel W L A)
  {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of L))
  (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : W))
  (hu : ∀ m : ℕ, IsUnit ((ℓ ^ m : ℕ) : Γ(Spec (.of L), ⊤)))
  {J : CommGroupScheme (Spec (.of (AlgebraicClosure (ResidueField W))))}
  (i : J ⟶ N.geometricSpecialFibre)
  (hi : GroupScheme.IsRelativeIdentityComponent N.geometricSpecialFibre.toGrp
    (CommGroupScheme.groupHom i))
  (P : SplitSemiabelianPresentation J)

/-- The rational Tate map of the torus of the special identity component, transported to
the generic Tate module through inverse specialization of the fixed part. -/
def NeronModel.toricTateInclusion :
    GroupScheme.Tate.PrimeAdic.Rational
        (GroupScheme.splitTorus.commGroupScheme
          (Spec (.of (AlgebraicClosure (ResidueField W)))) (ULift.{u} (Fin P.torusRank))).toGrp
        (Over.mk (𝟙 _)) ℓ →ₗ[ℚ_[ℓ]] Tate.PrimeAdic.Rational A (Over.mk s) ℓ :=
  (Tate.PrimeAdic.rationalFixed s (geometricFiberFinite s) torsionFiniteEtale A ℓ hu).subtype ∘ₗ
    (N.inertiaInvariantTateEquiv s ℓ hℓ hu i hi).symm.toLinearMap ∘ₗ
    GroupScheme.Tate.PrimeAdic.rationalMap (Over.mk (𝟙 _)) ℓ
      (CommGroupScheme.groupHom (P.torusIso.hom ≫ CommGroupScheme.kernelι P.quotientMap))

end

/-- For a semistable abelian variety over a strictly Henselian discrete valuation ring, the
image of the toric rational Tate module under inverse specialization is the augmentation
submodule of the geometric generic monodromy representation. -/
def StrictHenselianToricAugmentationStatement : Prop :=
  ∀ (W L : Type u) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [HenselianLocalRing W] [IsSepClosed (ResidueField W)]
    [Field L] [Algebra W L] [IsFractionRing W L]
    (A : AbelianScheme (Spec (.of L))) (N : NeronModel W L A)
    (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of L))
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : W))
    (hu : ∀ m : ℕ, IsUnit ((ℓ ^ m : ℕ) : Γ(Spec (.of L), ⊤)))
    (J : CommGroupScheme (Spec (.of (AlgebraicClosure (ResidueField W)))))
    (i : J ⟶ N.geometricSpecialFibre)
    (hi : GroupScheme.IsRelativeIdentityComponent N.geometricSpecialFibre.toGrp
      (CommGroupScheme.groupHom i)) (P : SplitSemiabelianPresentation J),
      LinearMap.range (N.toricTateInclusion s ℓ hℓ hu i hi P) =
        LinearAlgebra.actionAugmentationSubmodule
          (Tate.PrimeAdic.rationalMonodromyRepresentation s
            (geometricFiberFinite s) torsionFiniteEtale A ℓ hu)

/-- The toric inclusion and the augmentation have the same dimension, computed from the
rank of the split torus and the dimension of the monodromy fixed subspace. -/
theorem strictHenselianToricAugmentation : StrictHenselianToricAugmentationStatement.{u} := by
  intro W L _ _ _ _ _ _ _ _ A N Ω _ _ s ℓ _ hℓ hu J i hi P
  let k := AlgebraicClosure (ResidueField W)
  let I := ULift.{u} (Fin P.torusRank)
  let t : GroupScheme.splitTorus.commGroupScheme (Spec (.of k)) I ⟶ J :=
    P.torusIso.hom ≫ CommGroupScheme.kernelι P.quotientMap
  have ht : Mono (CommGroupScheme.hom t) := by
    have : IsIso (CommGroupScheme.hom P.torusIso.hom) :=
      ((Grp.forget (Over (Spec (.of k)))) ⋙ Over.forget _).map_isIso
        (CommGroupScheme.groupIso P.torusIso).hom
    have : IsImmersion (CommGroupScheme.hom (CommGroupScheme.kernelι P.quotientMap)) :=
      GroupScheme.kernelι_isImmersion (CommGroupScheme.groupHom P.quotientMap)
    change Mono (CommGroupScheme.hom P.torusIso.hom ≫
      CommGroupScheme.hom (CommGroupScheme.kernelι P.quotientMap))
    infer_instance
  let φ := N.toricTateInclusion s ℓ hℓ hu i hi P
  let ρ := Tate.PrimeAdic.rationalMonodromyRepresentation s
    (geometricFiberFinite s) torsionFiniteEtale A ℓ hu
  have hφle : LinearMap.range φ ≤ LinearAlgebra.actionAugmentationSubmodule ρ := by
    rintro _ ⟨x, rfl⟩
    exact strictHenselianToricKernelAugmentation.identityComponent
      W L A N ℓ hℓ J i hi P.torusRank t ht Ω s hu x
  obtain ⟨g, hg⟩ := exists_hasRelativeDimension_of_field A
  have hℓL : IsUnit (ℓ : Γ(Spec (.of L), ⊤)) := by simpa using hu 1
  obtain ⟨-, hfin, hrank⟩ := Tate.PrimeAdic.geometricPrimeAdicRank _ A g hg ℓ hℓL Ω s
  let := hfin
  have hG : SmoothOfRelativeDimension g N.geometricSpecialFibre.X.hom := by
    have := N.smoothOfRelativeDimension hg
    exact (inferInstance : SmoothOfRelativeDimension g
      (Limits.pullback.snd N.group.X.hom (geometricSpecialPoint W)))
  have : IsOpenImmersion (CommGroupScheme.groupHom i).hom.hom.left := hi.isOpenImmersion
  have hJ : SmoothOfRelativeDimension g J.X.hom := by
    rw [← Over.w (CommGroupScheme.groupHom i).hom.hom]
    simpa only [zero_add] using
      (inferInstance : SmoothOfRelativeDimension (0 + g)
        ((CommGroupScheme.groupHom i).hom.hom.left ≫ N.geometricSpecialFibre.X.hom))
  have hℓk : (ℓ : k) ≠ 0 := by
    simpa using (hℓ.map ((algebraMap (ResidueField W) k).comp (residue W))).ne_zero
  have hJrank := (splitSemiabelianTateRank k ℓ hℓk J g hJ P).2
  have hroots (m : ℕ) : ∃ ζ : L, IsPrimitiveRoot ζ (ℓ ^ m) := by
    have hm : IsUnit ((ℓ ^ m : ℕ) : W) := by simpa using hℓ.pow m
    obtain ⟨ζ, hζ⟩ := CommutativeAlgebra.StrictlyHenselianKummerUnits.exists_isPrimitiveRoot
      hm (pow_ne_zero m (Fact.out : ℓ.Prime).ne_zero)
    exact ⟨algebraMap W L ζ, hζ.map_of_injective (IsFractionRing.injective W L)⟩
  obtain ⟨β, hβnd, hβ⟩ := Tate.PrimeAdic.invariantRationalPairing L A ℓ hroots Ω s hu
  have haug : Module.finrank ℚ_[ℓ] (LinearAlgebra.actionAugmentationSubmodule ρ) +
      Module.finrank ℚ_[ℓ] (LinearAlgebra.actionFixedSubmodule ρ) =
        Module.finrank ℚ_[ℓ] (Tate.PrimeAdic.Rational A (Over.mk s) ℓ) :=
    LinearAlgebra.finrank_augmentation_add_finrank_fixed ρ β hβ hβnd.2
  have hsp : Module.finrank ℚ_[ℓ] (LinearAlgebra.actionFixedSubmodule ρ) =
      Module.finrank ℚ_[ℓ] (GroupScheme.Tate.PrimeAdic.Rational J.toGrp (Over.mk (𝟙 _)) ℓ) :=
    (N.inertiaInvariantTateEquiv s ℓ hℓ hu i hi).finrank_eq
  have haugRank : Module.finrank ℚ_[ℓ] (LinearAlgebra.actionAugmentationSubmodule ρ) =
      P.torusRank := by
    rw [hsp, hrank] at haug
    rw [Nat.add_comm] at hJrank
    exact Nat.add_right_cancel (haug.trans hJrank.symm)
  have : Mono (CommGroupScheme.groupHom t).hom.hom.left := ht
  have hφinj : Function.Injective φ :=
    Subtype.val_injective.comp ((N.inertiaInvariantTateEquiv s ℓ hℓ hu i hi).symm.injective.comp
      (GroupScheme.Tate.PrimeAdic.rationalMap_injective_of_mono _ ℓ (CommGroupScheme.groupHom t)))
  obtain ⟨x, hx⟩ := GroupScheme.Tate.PrimeAdic.exists_linearIndependent_rational_splitTorus
    ℓ k hℓk I
  have hμ : P.torusRank ≤ Module.finrank ℚ_[ℓ] (LinearMap.range φ) := by
    have h := (hx.map' (LinearEquiv.ofInjective φ hφinj).toLinearMap
      (LinearEquiv.ofInjective φ hφinj).ker).fintype_card_le_finrank
    simpa [I] using h
  apply Submodule.eq_of_le_of_finrank_le hφle
  rwa [haugRank]

end Langlands.AbelianScheme
