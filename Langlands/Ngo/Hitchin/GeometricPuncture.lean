import Langlands.Ngo.Hitchin.GerbeDiscOrbit
import Langlands.Ngo.Hitchin.PunctureTorsor
import Langlands.Ngo.Hitchin.RegularTorusGeometry
import Langlands.GroupScheme.Torus.MaximalTransport
import Langlands.GroupScheme.Descent.Data

/-! # Centralizer torsors at geometric punctures -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme
open scoped TensorProduct

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace RegularTorusChart

variable {B : Scheme.{u}} {X : Over B} {T C : Over X.left}
  {rs : C.left.Opens} {π : T ⟶ C} {P : Over X.left} {J : CommGroupScheme C.left}
  {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  [Surjective (π.left ∣_ rs)] [Surjective P.hom] (H : RegularTorusChart rs π P J M)

include H in
/-- At a regular field point, take the residue field of a common lift to
both covers as a splitting extension. -/
theorem isTorusAt {K : Type u} [Field K] (g : Spec (CommRingCat.of K) ⟶ C.left)
    (hg : Set.range g ⊆ rs) : IsTorus ((baseChange g).obj J.toGrp) := by
  let i := (π.left ⁻¹ᵁ rs).ι
  let v := pullback.snd P.hom (i ≫ T.hom)
  let w := v ≫ (π.left ∣_ rs)
  have hw : (v ≫ i) ≫ π.left = w ≫ rs.ι := by
    rw [Category.assoc, (isPullback_morphismRestrict π.left rs).w.symm]
    exact (Category.assoc _ _ _).symm
  let t := IsOpenImmersion.lift rs.ι g (by rw [Scheme.Opens.range_ι]; exact hg)
  have ht : t ≫ rs.ι = g := IsOpenImmersion.lift_fac _ _ _
  let Z := pullback w t
  obtain ⟨z, _⟩ := (show Surjective (pullback.snd w t) by infer_instance).surj
    (Classical.choice inferInstance)
  let u := Z.fromSpecResidueField z
  let a := u ≫ pullback.fst w t
  let b := u ≫ pullback.snd w t
  have h : (a ≫ v ≫ i) ≫ π.left = b ≫ g := by
    rw [Category.assoc, hw, ← ht]
    simp only [a, b, Category.assoc, pullback.condition_assoc]
  let E : RegularTorusFrame rs π P (Over.mk (b ≫ g)) :=
    ⟨a ≫ v ≫ i, a ≫ pullback.fst _ _, h, by
      rintro _ ⟨x, rfl⟩
      exact hg ⟨b x, rfl⟩, by
      change (a ≫ pullback.fst P.hom (i ≫ T.hom)) ≫ P.hom = (b ≫ g) ≫ C.hom
      rw [Category.assoc, pullback.condition, ← h]
      simp only [Category.assoc, v, Over.w]⟩
  let _ : Algebra K (Z.residueField z) := (Spec.preimage b).hom.toAlgebra
  refine ⟨Z.residueField z, inferInstance, inferInstance, ?_⟩
  have hb : Spec.map (CommRingCat.ofHom (algebraMap K (Z.residueField z))) = b := by
    rw [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom, Spec.map_preimage]
  rw [hb]
  exact IsSplitTorus.of_iso (Descent.pullbackComparison g b _ rfl J.toGrp) (H.isSplitTorus E)

end RegularTorusChart

namespace DiscProduct
open FamilyDisc

variable {k : Type u} [Field k] [IsAlgClosed k] (X : Over (Spec (CommRingCat.of k)))
  [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]

local notation "R₀" => CommAlgCat.of k Ω

/-- Over an algebraically closed ground field, extending the residue of a
closed mark by the test field gives back that field. -/
def atPointEquiv (x : X.left) (hx : IsClosed ({x} : Set X.left)) : atPoint X x R₀ ≃+* Ω := by
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 _
  have : IsClosedImmersion (X.left.fromSpecResidueField x) :=
    isClosed_singleton_iff_isClosedImmersion.mp hx
  have ht : LocallyOfFiniteType (X.left.fromSpecResidueField x ≫ X.hom) := by infer_instance
  rw [residueMap_eq] at ht
  let _ := scalars X x
  have : Algebra.FiniteType k (X.left.residueField x) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp ht
  have : Module.Finite k (X.left.residueField x) := finite_of_finite_type_of_isJacobsonRing _ _
  let e : k ≃ₐ[k] X.left.residueField x := AlgEquiv.ofBijective (Algebra.ofId _ _)
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := X.left.residueField x))
  exact ((Algebra.TensorProduct.congr e.symm (AlgEquiv.refl : Ω ≃ₐ[k] Ω)).trans
    (Algebra.TensorProduct.lid k Ω)).toRingEquiv

variable (s : Finset X.left) (δ : ∀ x : s, Coordinate X x)
  (hs : ∀ x : s, IsClosed ({x.val} : Set X.left)) {T C : Over X.left}
  (a : Parameter X C (test (CommAlgCat.of k Ω))) {J : CommGroupScheme C.left}
  {rs : C.left.Opens} {π : T ⟶ C} {P : Over X.left}
  {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  [Surjective (π.left ∣_ rs)] [Surjective P.hom] (H : RegularTorusChart rs π P J M)
  (hi : Set.range ((away X (CommAlgCat.of k Ω) s hs).hom ≫ a.left) ⊆ rs)

include H hi in
/-- The actual centralizer torsors on all punctures have sections at a
geometric parameter regular on the complement. -/
theorem geometricPunctureSections : PunctureSections X R₀ s δ a J := by
  intro i L
  let F := atPoint X i R₀
  let e : F ≃+* Ω := atPointEquiv X Ω i (hs i)
  let _ : Field F := (MulEquiv.isField (Field.toIsField Ω) e.toMulEquiv).toField
  have : IsAlgClosed F := IsAlgClosed.of_ringEquiv Ω _ e.symm
  let b : Spec (CommRingCat.of (LaurentSeries F)) ⟶ curve X R₀ := (punctureAt X R₀ s δ i).hom
  have hb : Set.range (b ≫ a.left) ⊆ rs := by
    change Set.range ((punctureAt X R₀ s δ i).hom ≫ a.left) ⊆ rs
    rw [← Over.w (punctureOpen X R₀ s δ hs i), Category.assoc]
    rintro _ ⟨x, rfl⟩
    exact hi ⟨_, rfl⟩
  have ht : IsTorus ((baseChange b).obj (centralizer X J a).toGrp) :=
    IsTorus.of_iso (Descent.pullbackComparison a.left b _ rfl J.toGrp) (H.isTorusAt _ hb)
  exact ⟨punctureSection F ht L⟩

end DiscProduct
end Langlands.Ngo.Hitchin
