import Langlands.AbelianScheme.AugmentationBound
import Langlands.AbelianScheme.FiniteFieldFrobeniusBaseChange
import Langlands.AbelianScheme.Kernel
import Langlands.GroupScheme.IdentityJetSheaf
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank

/-! # A degree bound for a divisor of a power of Frobenius -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme.FrobeniusLieRank

open GroupScheme GroupScheme.IdentityJet

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 150000

variable {k : Type} [Field k]
local notation "S" => Spec (CommRingCat.of k)
attribute [local instance] sectionAlgebra

/-- The rank of a finite group scheme over a field is bounded by the size of
its truncated cotangent polynomial algebra if Frobenius acts trivially. -/
theorem group_bound [Finite k] (G : GroupScheme S) [IsFinite G.X.hom]
    (n : ℕ) (h : G.X.hom.absoluteFrobenius n = G.X.hom ≫ G.identitySection) (s : S) :
    G.X.hom.finrank s ≤ (Nat.card k ^ n) ^
      Module.finrank Γ(S, ⊤) (RingHom.ker (augmentation G ⊤)).Cotangent := by
  let R := Γ(S, ⊤)
  let B := Γ(G.X.left, ⊤)
  let : Field R := ((Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.isField
    (Field.toIsField k)).toField
  let : Algebra R B := sectionAlgebra G ⊤
  let : Module.Finite R B := G.X.hom.finite_appTop
  have hr : G.X.hom.finrank s = Module.finrank R B := by
    have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    let f := CommRingCat.ofHom (algebraMap R B)
    have : IsFinite (Spec.map f) := (IsFinite.SpecMap_iff _).mpr G.X.hom.finite_appTop
    have : Flat (Spec.map f) := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
    have hp : IsPullback G.X.left.isoSpec.hom G.X.hom (Spec.map f) (S).isoSpec.hom :=
      .of_horiz_isIso ⟨Scheme.isoSpec_hom_naturality G.X.hom⟩
    rw [Scheme.Hom.finrank_of_isPullback _ _ _ _ hp, Scheme.Hom.finrank_SpecMap_algebraMap,
      Module.rankAtStalk_eq_finrank_of_free]
    rfl
  rw [hr]
  apply augmentation_bound (K := R) (B := B) (augmentation G ⊤) (pow_pos Nat.card_pos n)
  intro b hb
  change (G.identitySection.appLE ⊤ _ le_rfl) b = 0 at hb
  rw [Scheme.Hom.appLE_eq_app] at hb
  rw [← G.X.hom.absoluteFrobenius_app_apply n ⊤ b, h, Scheme.Hom.comp_app]
  change G.X.hom.app ⊤ (G.identitySection.app ⊤ b) = 0
  rw [hb, map_zero]

variable {A : AbelianScheme (Spec (.of k))}

/-- A multiple of an endomorphism vanishes on its kernel. -/
theorem kernel_mul {f t : CategoryTheory.End A} (ht : ∃ z, t = z * f) :
    kernelι (groupHom f.asHom) ≫ groupHom t.asHom = 1 := by
  obtain ⟨z, rfl⟩ := ht
  rw [End.mul_asHom]
  apply Grp.hom_ext
  change (kernelι (groupHom f.asHom)).hom.hom ≫ (groupHom f.asHom).hom.hom ≫
    (groupHom z.asHom).hom.hom = 1
  have h : (kernelι (groupHom f.asHom)).hom.hom ≫ (groupHom f.asHom).hom.hom = 1 :=
    (kernel_isPullback (groupHom f.asHom)).w
  rw [← Category.assoc, h]
  exact MonObj.one_comp _

/-- Divisibility of Frobenius forces trivial Frobenius on the kernel. -/
theorem kernel_frobenius [Finite k] (f z : CategoryTheory.End A) (n : ℕ)
    (hz : z * f = fieldFrobenius A ^ n) :
    let G : GroupScheme (Spec (.of k)) := GroupScheme.kernel (groupHom f.asHom)
    G.X.hom.absoluteFrobenius n = G.X.hom ≫ G.identitySection := by
  dsimp only
  let i := kernelι (groupHom f.asHom)
  have he : i ≫ groupHom ((fieldFrobenius A) ^ n).asHom = 1 := kernel_mul (f := f) ⟨z,hz.symm⟩
  apply (cancel_mono i.hom.hom.left).mp
  have hn := Scheme.Hom.absoluteFrobenius_naturality i.hom.hom.left A.X.hom n
  rw [Over.w i.hom.hom] at hn
  rw [hn, Category.assoc, identitySection_naturality, ← hom_fieldFrobenius_pow]
  exact congrArg (fun u => u.hom.hom.left) he

end Langlands.AbelianScheme.FrobeniusLieRank
